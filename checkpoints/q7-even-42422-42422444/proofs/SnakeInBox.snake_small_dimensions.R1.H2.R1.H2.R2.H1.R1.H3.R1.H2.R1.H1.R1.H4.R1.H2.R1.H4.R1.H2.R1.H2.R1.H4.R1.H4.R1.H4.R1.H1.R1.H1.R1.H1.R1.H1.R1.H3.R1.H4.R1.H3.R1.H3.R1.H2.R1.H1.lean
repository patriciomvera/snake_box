import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s39425 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391835) (lf 6272613645666841002010) (lf 57349)) (node (lf 819750800901554310) (lf 109963377180726) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 113263053914246) (lf 1053952271081848904) (lf 113263053914246) (lf 113263053914246)) (node (lf 61029942616103) (lf 765696601867108360) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1400971) (lf 12214255627) (lf 7969885240535582031904) (lf 1400971)) (node (lf 11745452199) (lf 7084369473998944649260) (lf 11745452199) (lf 11745452199)) (node (lf 6375989323) (lf 134701180551176) (lf 6375989323) (lf 6375989323)) (node (lf 679987) (lf 972881979022753800) (lf 679987) (lf 679987))) (node (node (lf 1220629) (lf 981884783653765174) (lf 909820588586516522) (lf 1220629)) (node (lf 136902151184567) (lf 8633941017687197483062) (lf 136902151184567) (lf 136902151184567)) (node (lf 103367511432038939215151174) (lf 1103469879971020826) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326211) (lf 7453223273088327909388) (lf 3326211) (lf 3326211))) (node (node (lf 6375596059) (lf 1008922874092453972) (lf 999917870841004112) (lf 6375596059)) (node (lf 106115691323553) (lf 9150566947541339553850) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690001951) (lf 134702925742142) (lf 53332690001951) (lf 53332690001951)) (node (lf 3244337) (lf 828753600833699860) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597573) (lf 3506533) (lf 828753601236353050) (lf 1597573)) (node (lf 129205167055019) (lf 128655343566906) (lf 129205167055019) (lf 129205167055019)) (node (lf 48933166948361) (lf 9150593983432754987092) (lf 48933166948361) (lf 48933166948361)) (node (lf 136355080077512) (lf 909815090625380360) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 647215) (lf 14630469643) (lf 828759099465662500) (lf 647215)) (node (lf 11879686289) (lf 864785692227010604) (lf 11879686289) (lf 11879686289)) (node (lf 1513262256791076880) (lf 666609718919331852) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2023543) (lf 118753162035208) (lf 2023543) (lf 2023543))) (node (node (lf 12282224791) (lf 900822189384204346) (lf 909831590682116158) (lf 12282224791)) (node (lf 105015911276699) (lf 1008906378532274230) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101272277) (lf 1103503965234642976) (lf 15101272277) (lf 15101272277)) (node (lf 3326221) (lf 7969786150348663422988) (lf 3326221) (lf 3326221))) (node (node (lf 6510092321) (lf 125353654517846) (lf 6510092321) (lf 6510092321)) (node (lf 6644359235) (lf 8265096213702441074752) (lf 6644359235) (lf 6644359235)) (node (lf 12986944728738600517712) (lf 134705073340496) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3506491) (lf 8560172037099036901396) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409392645) (lf 3391859) (lf 7453376403172240179226) (lf 1409392645)) (node (lf 11068532857727317475340) (lf 13422608456) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 127557845983430) (lf 125351171489878) (lf 127557845983430) (lf 127557845983430)) (node (lf 129207784521898) (lf 882796790993436680) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 7600842271574581133446) (lf 16644137080) (lf 8560181053094384680996) (lf 7600842271574581133446)) (node (lf 3422855189) (lf 8265096202707324796972) (lf 3422855189) (lf 3422855189)) (node (lf 14698569875) (lf 1103469879568367636) (lf 14698569875) (lf 14698569875)) (node (lf 1121531563521933528) (lf 828743704692031500) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 118759605141654) (lf 954868683179196480) (lf 122058139484240) (lf 118759605141654)) (node (lf 34638576148527) (lf 9150639002936354357302) (lf 34638576148527) (lf 34638576148527)) (node (lf 104576584825608357357961242) (lf 134702523793446) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326235) (lf 999876089399083020) (lf 3326235) (lf 3326235))) (node (node (lf 11208532131) (lf 1117012563684425818) (lf 11208532131) (lf 11208532131)) (node (lf 11953868501719538221060) (lf 9150593972437638709312) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7181475939) (lf 972854491231649800) (lf 7181475939) (lf 7181475939)) (node (lf 3162439) (lf 828747003898052630) (lf 3162439) (lf 3162439)))) (node (node (node (lf 581639) (lf 3391869) (lf 7305703374689027883040) (lf 581639)) (node (lf 846773498580074636) (lf 123159932829786) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8634058124478159274122) (lf 9150612004428334268512) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943823) (lf 891809487940616200) (lf 16040943823) (lf 16040943823))) (node (node (lf 1204243) (lf 1116987273641295883) (lf 882796791798988838) (lf 1204243)) (node (lf 105015777091751) (lf 8634085127377715462188) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311307415701) (lf 1103472078725873686) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577847487) (lf 6493947545257412608012) (lf 16577847487) (lf 16577847487))) (node (node (lf 1812111373) (lf 1008916276754251848) (lf 8560181070686570725444) (lf 1812111373)) (node (lf 12819325111) (lf 954865381355978810) (lf 12819325111) (lf 12819325111)) (node (lf 1810525) (lf 134702523875376) (lf 1810525) (lf 1810525)) (node (lf 3227943) (lf 693635711844433940) (lf 3227943) (lf 3227943))) (node (node (lf 125905692565637) (lf 1117018059967332363) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377182341) (lf 1026930672914841672) (lf 125908377182341) (lf 125908377182341)) (node (lf 59930162274341) (lf 999880487445102600) (lf 59930162274341) (lf 59930162274341)) (node (lf 3342673) (lf 7305703369191469744150) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548869) (lf 3162463) (lf 7305631313796454940698) (lf 548869)) (node (lf 819750800901554310) (lf 123157516910646) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259987013) (lf 1008922871206690900) (lf 57729259987013) (lf 57729259987013)) (node (lf 108203214782563847118798918) (lf 909811792090447880) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9887652990688889487364) (lf 12483387450) (lf 972865486348484640) (lf 9887652990688889487364)) (node (lf 16040452263) (lf 8043600165833586163756) (lf 16040452263) (lf 16040452263)) (node (lf 7449862223) (lf 16443179016) (lf 7449862223) (lf 7449862223)) (node (lf 2007251) (lf 972885277557686280) (lf 2007251) (lf 2007251))) (node (node (lf 14295408787) (lf 1026920779659116598) (lf 909828291610361904) (lf 14295408787)) (node (lf 1531963) (lf 8265042165009354391606) (lf 1531963) (lf 1531963)) (node (lf 48934106603593) (lf 1103490770692259866) (lf 48934106603593) (lf 48934106603593)) (node (lf 3547567) (lf 8781388846397831544844) (lf 3547567) (lf 3547567))) (node (node (lf 10805829787) (lf 116557293076564) (lf 8560289168072744091736) (lf 10805829787)) (node (lf 106115288670369) (lf 8634103149472806371386) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025195679) (lf 1103500669115629636) (lf 123710025195679) (lf 123710025195679)) (node (lf 3391797) (lf 7305676346494193844244) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1204363) (lf 3424615) (lf 7010528444612839030810) (lf 1204363)) (node (lf 8633913991695816810634) (lf 12885606464) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 57729796874249) (lf 1053958868151615572) (lf 57729796874249) (lf 57729796874249)) (node (lf 61030076604459) (lf 1044923081459761160) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302673) (lf 15033524320) (lf 8560081973902582349860) (lf 1302673)) (node (lf 450611) (lf 8633941012189639344172) (lf 450611) (lf 450611)) (node (lf 5839167571) (lf 1103472078054785036) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 999917870841004040) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416376981) (lf 102263641784378) (lf 107764488208452) (lf 12416376981)) (node (lf 855787295844221082) (lf 1116992771199778870) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 136904298930377) (lf 1103478676735262756) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260687) (lf 101164465651724) (lf 3260687) (lf 3260687))) (node (node (lf 123708011454623) (lf 136347495612427) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235326147) (lf 9150539929242110165056) (lf 15235326147) (lf 15235326147)) (node (lf 12986944727638820388896) (lf 675616911396012040) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3309887) (lf 8191246162823429537812) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630683653) (lf 3539315) (lf 972862187813601306) (lf 4630683653)) (node (lf 97318390292621) (lf 119860995244116) (lf 97318390292621) (lf 97318390292621)) (node (lf 12175256455500754599946) (lf 136347495743574) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1957999) (lf 972868784883023880) (lf 1957999) (lf 1957999))) (node (node (lf 3288473613) (lf 837764092583575563) (lf 828759099599880230) (lf 3288473613)) (node (lf 20669825044) (lf 9150539918246993887276) (lf 20669825044) (lf 20669825044)) (node (lf 46734814781461) (lf 134702523645972) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007723) (lf 7453151215494289850380) (lf 1007723) (lf 1007723))) (node (node (lf 85232590957989897410068490) (lf 981890277923356683) (lf 1044953873154637912) (lf 85232590957989897410068490)) (node (lf 11732412989545260630046) (lf 8412580091001303466042) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122610379350219) (lf 134701315129382) (lf 122610379350219) (lf 122610379350219)) (node (lf 3473693) (lf 5682272796012252938260) (lf 3473693) (lf 3473693))) (node (node (lf 11476983971) (lf 123154362843232) (lf 11476983971) (lf 11476983971)) (node (lf 125907571876035) (lf 1053947873035337792) (lf 125907571876035) (lf 125907571876035)) (node (lf 15772459235) (lf 675621309442588680) (lf 15772459235) (lf 15772459235)) (node (lf 3293511) (lf 7305631311597431685142) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1188959098322862084) (lf 3506557) (lf 891813892027105312) (lf 1188959098322862084)) (node (lf 4228259887) (lf 136354072559706) (lf 4228259887) (lf 4228259887)) (node (lf 14832672909) (lf 1117018059967348836) (lf 14832672909) (lf 14832672909)) (node (lf 1949872) (lf 104465953177608) (lf 1949872) (lf 1949872))) (node (node (lf 1812127763) (lf 864791193073483830) (lf 7969903258232626429990) (lf 1812127763)) (node (lf 135802102669479) (lf 9150611975841031946284) (lf 135802102669479) (lf 135802102669479)) (node (lf 9002984002601856041108) (lf 134702523662358) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16510730430) (lf 7305604284502109274124) (lf 16510730430) (lf 16510730430))) (node (node (lf 1279039888104259596) (lf 1026930675532202056) (lf 8191327254005001420868) (lf 1279039888104259596)) (node (lf 12819292319) (lf 954865382429720634) (lf 12819292319) (lf 12819292319)) (node (lf 6510321749) (lf 1103503966308384816) (lf 6510321749) (lf 6510321749)) (node (lf 3162411) (lf 7010483405318030360596) (lf 3162411) (lf 3162411))) (node (node (lf 125355399856260) (lf 102266124582956) (lf 125355399856260) (lf 125355399856260)) (node (lf 56629748359235) (lf 8265123239698251857992) (lf 56629748359235) (lf 56629748359235)) (node (lf 13134568224772871192612) (lf 720658405899026440) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3424597) (lf 101165136740374) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 286739) (lf 3440993) (lf 6272631660065350516762) (lf 286739)) (node (lf 90067113590792198824411146) (lf 136351656640566) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535120453641) (lf 1117009263874195540) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500755045) (lf 738678302235164680) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 774698310208405636) (lf 13422878792) (lf 6272640672762163413028) (lf 774698310208405636)) (node (lf 1369121227842879504) (lf 8633895976193365557292) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14966972615) (lf 108859906113544) (lf 14966972615) (lf 14966972615)) (node (lf 2023603) (lf 909835981346619400) (lf 2023603) (lf 2023603))) (node (node (lf 47832447049751) (lf 1053942377423388726) (lf 7969849220534656024624) (lf 47832447049751)) (node (lf 11585104751532957909018) (lf 9150485880549023481910) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 66526426882121) (lf 1103475377931894816) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227913) (lf 828755799320117260) (lf 3227913) (lf 3227913))) (node (node (lf 10671579287) (lf 1117009264881107028) (lf 10671579287) (lf 10671579287)) (node (lf 869299194036617376) (lf 9150639005135377612858) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 14967070879) (lf 1103500669249847366) (lf 14967070879) (lf 14967070879)) (node (lf 3522869) (lf 7305703368091958116372) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597587) (lf 3441003) (lf 855785094605422618) (lf 1597587)) (node (lf 26941055131661) (lf 12885737536) (lf 26941055131661) (lf 26941055131661)) (node (lf 99135754527527676485877768) (lf 1026940568519524438) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 109412288176132714901618730) (lf 101166075904008) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1433739) (lf 1106022) (lf 909828290805055524) (lf 1433739)) (node (lf 3959873587) (lf 8043681230626878980140) (lf 3959873587) (lf 3959873587)) (node (lf 5839151171) (lf 1103489670241091596) (lf 5839151171) (lf 5839151171)) (node (lf 16712130743) (lf 1071978764487606280) (lf 16712130743) (lf 16712130743))) (node (node (lf 14564139159) (lf 1026922976333217803) (lf 108863999836230) (lf 14564139159)) (node (lf 12953559227) (lf 8412724203990356328502) (lf 12953559227) (lf 12953559227)) (node (lf 1117015867454554312) (lf 1103490771363348516) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3211543) (lf 8191210129628363997196) (lf 3211543) (lf 3211543))) (node (node (lf 123708011454609) (lf 1008926172627337306) (lf 123708011454609) (lf 123708011454609)) (node (lf 14161633475) (lf 1053947873035206720) (lf 14161633475) (lf 14161633475)) (node (lf 123709890961569) (lf 747674506507681800) (lf 123709890961569) (lf 123709890961569)) (node (lf 3408193) (lf 972858889278717972) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221601413) (lf 3424633) (lf 738678305187987488) (lf 13221601413)) (node (lf 103915728511141) (lf 128657088397396) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893198019) (lf 8634085152666482901082) (lf 13893198019) (lf 13893198019)) (node (lf 1648378493627121710) (lf 792726996127137800) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 5435957257) (lf 900814492802809900) (lf 891813892429758502) (lf 5435957257)) (node (lf 30239992635415) (lf 1053936877918928940) (lf 30239992635415) (lf 30239992635415)) (node (lf 12544200349672429731860) (lf 1103492969312894996) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1007709) (lf 8559955859918876213260) (lf 1007709) (lf 1007709))) (node (node (lf 120409073868947) (lf 1026926277485690944) (lf 891817185193279550) (lf 120409073868947)) (node (lf 12953575611) (lf 7822320309438543102010) (lf 12953575611) (lf 12953575611)) (node (lf 122610245066955) (lf 134702523826218) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244321) (lf 6051225691885624573972) (lf 3244321) (lf 3244321))) (node (node (lf 15235113123) (lf 1053965467436007520) (lf 15235113123) (lf 15235113123)) (node (lf 14295834821) (lf 8043735289215570313288) (lf 14295834821) (lf 14295834821)) (node (lf 15772442787) (lf 792714901499052040) (lf 15772442787) (lf 15772442787)) (node (lf 3162443) (lf 7305649325995941199894) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1188989885118226438) (lf 100064618266635) (lf 1044936279357980704) (lf 1188989885118226438)) (node (lf 7449468971) (lf 136354475212896) (lf 7449468971) (lf 7449468971)) (node (lf 120959836651660) (lf 134704670924888) (lf 120959836651660) (lf 120959836651660)) (node (lf 974947) (lf 12348686344) (lf 974947) (lf 974947))) (node (node (lf 12013707411) (lf 954863185621057590) (lf 7305703380186586021930) (lf 12013707411)) (node (lf 135802505322663) (lf 7822257256844736544822) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232775721031) (lf 1103490770423824406) (lf 52232775721031) (lf 52232775721031)) (node (lf 3187075) (lf 828750301761896460) (lf 3187075) (lf 3187075))) (node (node (lf 1279072873855746060) (lf 1117002668079775816) (lf 972886377069412422) (lf 1279072873855746060)) (node (lf 175926223028272) (lf 1008908577555529786) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832853205) (lf 134703731900490) (lf 14832853205) (lf 14832853205)) (node (lf 3326251) (lf 8191075026037589147668) (lf 3326251) (lf 3326251))) (node (node (lf 30239724199971) (lf 11543429164) (lf 30239724199971) (lf 30239724199971)) (node (lf 56630687948871) (lf 9150566955237920948296) (lf 56630687948871) (lf 56630687948871)) (node (lf 125909316706469) (lf 882787994900283400) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359063) (lf 891795194960723990) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1106053) (lf 3375461) (lf 7305649328194964455450) (lf 1106053)) (node (lf 102815948431523) (lf 119859250413626) (lf 102815948431523) (lf 102815948431523)) (node (lf 48933703852101) (lf 9150566961834990714964) (lf 48933703852101) (lf 48933703852101)) (node (lf 16712016101) (lf 101165807435784) (lf 16712016101) (lf 16712016101))) (node (node (lf 253963) (lf 14228217940) (lf 7305676355290286866468) (lf 253963)) (node (lf 11879702701) (lf 8043618180232095678508) (lf 11879702701) (lf 11879702701)) (node (lf 53331750363153) (lf 134705073340424) (lf 53331750363153) (lf 53331750363153)) (node (lf 1108019663920054450) (lf 1044943972181000200) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10256777044239291965446) (lf 864793392096739386) (lf 909823887121399856) (lf 10256777044239291965446)) (node (lf 105016045559963) (lf 8412670160794827784246) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526963769417) (lf 1103489671583268896) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178765) (lf 765688907835981836) (lf 3178765) (lf 3178765))) (node (node (lf 14966579351) (lf 119856096297046) (lf 14966579351) (lf 14966579351)) (node (lf 5033730115) (lf 8412616123096857378880) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018337) (lf 1103512763877933126) (lf 53332690018337) (lf 53332690018337)) (node (lf 3359035) (lf 972878684514615316) (lf 3359035) (lf 3359035)))) (node (node (node (lf 872488965) (lf 3309935) (lf 1071957876719599642) (lf 872488965)) (node (lf 26941055082509) (lf 13422477384) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107668906181) (lf 1026943867054456918) (lf 128107668906181) (lf 128107668906181)) (node (lf 129207851638955) (lf 765703198936973320) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1695879) (lf 15704342539) (lf 7305766427282834440228) (lf 1695879)) (node (lf 12282388627) (lf 8633977040986658373676) (lf 12282388627) (lf 12282388627)) (node (lf 14698586323) (lf 1103503963892465676) (lf 14698586323) (lf 14698586323)) (node (lf 206716307161192) (lf 6051198665889813790732) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14564139169) (lf 1116994971229945914) (lf 1071965575314260038) (lf 14564139169)) (node (lf 1564735) (lf 1026920777444524086) (lf 1564735) (lf 1564735)) (node (lf 51133398212635) (lf 1103503965503078436) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326231) (lf 7969885229540465754124) (lf 3326231) (lf 3326231))) (node (node (lf 2885984291) (lf 119855827959898) (lf 2885984291) (lf 2885984291)) (node (lf 55530236715075) (lf 9150566950839874437184) (lf 55530236715075) (lf 55530236715075)) (node (lf 123709958062240) (lf 855760899175186440) (lf 123709958062240) (lf 123709958062240)) (node (lf 3547567) (lf 8560262109091584475156) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3539321) (lf 747685504442744864) (lf 1105927)) (node (lf 846773498580123812) (lf 15301640278) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 15772246211) (lf 9150612001129799385178) (lf 15772246211) (lf 15772246211)) (node (lf 16040943823) (lf 93463857414152) (lf 16040943823) (lf 16040943823))) (node (node (lf 10805715085) (lf 1008900880973791239) (lf 999900283486847014) (lf 10805715085)) (node (lf 11437512784544503578646) (lf 8634058105779951190060) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 119311307530437) (lf 1103509461987557396) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007229) (lf 675616915288408076) (lf 2007229) (lf 2007229))) (node (node (lf 8043618172539877081226) (lf 954873081225707592) (lf 1044939574134571070) (lf 8043618172539877081226)) (node (lf 12953575599) (lf 8412616119798322495546) (lf 12953575599) (lf 12953575599)) (node (lf 999920078253867162) (lf 134701583564842) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195173) (lf 7010456383720266088468) (lf 3195173) (lf 3195173))) (node (node (lf 6778363941) (lf 125353386098788) (lf 6778363941) (lf 6778363941)) (node (lf 125907571875973) (lf 8634031099575349706824) (lf 125907571875973) (lf 125907571875973)) (node (lf 59930162520101) (lf 891794094777597960) (lf 59930162520101) (lf 59930162520101)) (node (lf 3178833) (lf 8191102048734865047574) (lf 3178833) (lf 3178833)))) (node (node (node (lf 352267) (lf 9060532235) (lf 7969876233336327274528) (lf 352267)) (node (lf 11879702699) (lf 15704342630) (lf 11879702699) (lf 11879702699)) (node (lf 5436465223) (lf 134700240912392) (lf 5436465223) (lf 5436465223)) (node (lf 1007699) (lf 130854232637448) (lf 1007699) (lf 1007699))) (node (node (lf 14161207443) (lf 100061329932299) (lf 909828291207708714) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 9150422830154240180278) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 47834326425623) (lf 1103503964563554326) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260675) (lf 720652911562194956) (lf 3260675) (lf 3260675))) (node (node (lf 4228128799) (lf 981901276059746388) (lf 8560262136579375169606) (lf 4228128799)) (node (lf 106115691421881) (lf 1116994970223034426) (lf 106115691421881) (lf 106115691421881)) (node (lf 1810645) (lf 134705745166440) (lf 1810645) (lf 1810645)) (node (lf 3457325) (lf 7305649324896429572116) (lf 3457325) (lf 3457325))) (node (node (lf 10847144907794593103878) (lf 11543560236) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217821735768159698950) (lf 9150593976835685220424) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1099004218327990436) (lf 999881586956746760) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3178841) (lf 1044917583902015510) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 90117) (lf 3440987) (lf 828750302701420570) (lf 90117)) (node (lf 95668720124038) (lf 116560447045686) (lf 95668720124038) (lf 95668720124038)) (node (lf 1646665) (lf 1117002666804559944) (lf 1646665) (lf 1646665)) (node (lf 57731273252903) (lf 101165404733448) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1663115) (lf 12214951990) (lf 8191246169420499304480) (lf 1663115)) (node (lf 12819226795) (lf 7379517379178834346028) (lf 12819226795) (lf 12819226795)) (node (lf 7449731147) (lf 134701314785288) (lf 7449731147) (lf 7449731147)) (node (lf 13651140118577370775602) (lf 1044939574134423560) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 172051) (lf 1008906381149601846) (lf 7969903260431649685546) (lf 172051)) (node (lf 16711622839) (lf 9150449851752004452406) (lf 16711622839) (lf 16711622839)) (node (lf 103367511405016791359471638) (lf 1103472078994309146) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3350935) (lf 738667310071709708) (lf 3350935) (lf 3350935))) (node (node (lf 4228112407) (lf 1026937272333533268) (lf 1044953867785797712) (lf 4228112407)) (node (lf 106115557171377) (lf 8412724206189379584058) (lf 106115557171377) (lf 106115557171377)) (node (lf 105784551419033653416149022) (lf 1103500668712976446) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309873) (lf 7305658332095684329492) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1204359) (lf 3539301) (lf 7305658335394219212826) (lf 1204359)) (node (lf 129205167022243) (lf 136351925076026) (lf 129205167022243) (lf 129205167022243)) (node (lf 57729259970569) (lf 1026937270118940756) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 87966299193352) (lf 1925227) (lf 1925227))) (node (node (lf 81605370723245044590002182) (lf 14630871130) (lf 7010555471708161441828) (lf 81605370723245044590002182)) (node (lf 12953460881) (lf 8043645201829859950636) (lf 12953460881) (lf 12953460881)) (node (lf 12396644407632502259728) (lf 1103464381473275916) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147495) (lf 122052099571720) (lf 8121147495) (lf 8121147495))) (node (node (lf 100615985488019) (lf 954865381221548039) (lf 972881985465417790) (lf 100615985488019)) (node (lf 105015911211163) (lf 1026920777310191670) (lf 105015911211163) (lf 105015911211163)) (node (lf 136903762026697) (lf 1103512761327796256) (lf 136903762026697) (lf 136903762026697)) (node (lf 3162383) (lf 8560081960708442816524) (lf 3162383) (lf 3162383))) (node (node (lf 10625756967207516225552) (lf 9060532310) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13356277955) (lf 8412670166292385923136) (lf 13356277955) (lf 13356277955)) (node (lf 12986944728738600517664) (lf 134705744511056) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3522875) (lf 7453376399873705295892) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483134469) (lf 3424627) (lf 891797393983979546) (lf 2483134469)) (node (lf 11068532859376786243596) (lf 128656283091016) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 127557845983428) (lf 1053967664244621398) (lf 127557845983428) (lf 127557845983428)) (node (lf 7315742821) (lf 891803990382395400) (lf 7315742821) (lf 7315742821))) (node (node (lf 1187857) (lf 819749699241558060) (lf 972867685371740196) (lf 1187857)) (node (lf 20669939748) (lf 8412670155297269645356) (lf 20669939748) (lf 20669939748)) (node (lf 981901281160872082) (lf 1103472078591655956) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1121531563521933496) (lf 7010429357724455305228) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 118759605141652) (lf 954868679756480523) (lf 127555697705040) (lf 118759605141652)) (node (lf 34638576148511) (lf 7822284280641524072506) (lf 34638576148511) (lf 34638576148511)) (node (lf 104576584825608357357895706) (lf 101166210834470) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3375389) (lf 1044912086343876620) (lf 3375389) (lf 3375389))) (node (node (lf 11476967587) (lf 1026943869403299936) (lf 11476967587) (lf 11476967587)) (node (lf 11953940559313576148996) (lf 1026926275002662976) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6778806339) (lf 999876089398525960) (lf 6778806339) (lf 6778806339)) (node (lf 3211591) (lf 7305604289999667413014) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1237127) (lf 3416479) (lf 792721500716531744) (lf 1237127)) (node (lf 1433647) (lf 125358956118106) (lf 1433647) (lf 1433647)) (node (lf 14832722117) (lf 1053965465221382240) (lf 14832722117) (lf 14832722117)) (node (lf 16040927409) (lf 909823886718533640) (lf 16040927409) (lf 16040927409))) (node (node (lf 1543675923) (lf 1116987274916986924) (lf 891803991053746214) (lf 1543675923)) (node (lf 105015777091735) (lf 9150593961442522431532) (lf 105015777091735) (lf 105015777091735)) (node (lf 121510330671253) (lf 1103473178237517846) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577716415) (lf 828747003226963980) (lf 16577716415) (lf 16577716415))) (node (node (lf 6241345557) (lf 1008916277022687304) (lf 972885277557784644) (lf 6241345557)) (node (lf 12819325103) (lf 8043735281518988918842) (lf 12819325103) (lf 12819325103)) (node (lf 6510321755) (lf 1103490772168654896) (lf 6510321755) (lf 6510321755)) (node (lf 3260711) (lf 6051252713483388846100) (lf 3260711) (lf 3260711))) (node (node (lf 94569074278532) (lf 136348502524006) (lf 94569074278532) (lf 94569074278532)) (node (lf 8412670170696942895236) (lf 109958008586312) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13134568226422340206660) (lf 1044916484389896200) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3277139) (lf 792716003158392854) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 155659) (lf 3318163) (lf 7453205266386399789082) (lf 155659)) (node (lf 1400875) (lf 125356540198966) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 1026937269984608340) (lf 40136939708425) (lf 40136939708425)) (node (lf 108203214782563847118798886) (lf 84667764260872) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9731940485) (lf 12886007872) (lf 1044923081460154400) (lf 9731940485)) (node (lf 16040583343) (lf 8264961094718503436332) (lf 16040583343) (lf 16040583343)) (node (lf 13893198023) (lf 134702925594632) (lf 13893198023) (lf 13893198023)) (node (lf 2007219) (lf 999906875724562440) (lf 2007219) (lf 2007219))) (node (node (lf 14295408773) (lf 1026920777309929483) (lf 101166881570864) (lf 14295408773)) (node (lf 34638576115755) (lf 8412616117599299239990) (lf 34638576115755) (lf 34638576115755)) (node (lf 66526426882133) (lf 1103500666297057306) (lf 66526426882133) (lf 66526426882133)) (node (lf 3383707) (lf 828753600296828940) (lf 3383707) (lf 3383707))) (node (node (lf 10805829783) (lf 1053958870097805396) (lf 10805829783) (lf 10805829783)) (node (lf 869299194305118384) (lf 9150611983537613340730) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101321423) (lf 1103509465208782916) (lf 15101321423) (lf 15101321423)) (node (lf 3424565) (lf 7453250299084138692628) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335435) (lf 3457383) (lf 7305676349792728727578) (lf 1335435)) (node (lf 8633913991695749628042) (lf 119859653066816) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 57730333745161) (lf 1117009263874326612) (lf 57730333745161) (lf 57730333745161)) (node (lf 109412288176133265261609034) (lf 1071944679626637320) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1433745) (lf 15301927012) (lf 855785095276511268) (lf 1433745)) (node (lf 483379) (lf 9150449846254446313516) (lf 483379) (lf 483379)) (node (lf 6107603027) (lf 1103473177566429196) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 1044953867785797640) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563860629) (lf 102260353220619) (lf 972885284000301124) (lf 14563860629)) (node (lf 855787295844155546) (lf 8265123229802647207990) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15101272265) (lf 134702523777060) (lf 15101272265) (lf 15101272265)) (node (lf 3293455) (lf 972878683977744396) (lf 3293455) (lf 3293455))) (node (node (lf 12953329809) (lf 136348770959446) (lf 12953329809) (lf 12953329809)) (node (lf 13624729795) (lf 1008911876090413120) (lf 13624729795) (lf 13624729795)) (node (lf 123710025212121) (lf 693631310173929480) (lf 123710025212121) (lf 123710025212121)) (node (lf 3326271) (lf 8560181044298291658772) (lf 3326271) (lf 3326271)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 8560262112390119358490) (lf 4630814725)) (node (lf 103915460059301) (lf 123159530176596) (lf 103915460059301) (lf 103915460059301)) (node (lf 12175328513094792527882) (lf 1117021358502264918) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 61030076833871) (lf 999890383049900040) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 5435957261) (lf 837764098019508268) (lf 7969786164642314584102) (lf 5435957261)) (node (lf 1499191) (lf 981879282807259180) (lf 1499191) (lf 1499191)) (node (lf 48933972254741) (lf 1103486372243030036) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007707) (lf 666609716033650700) (lf 1007707) (lf 1007707))) (node (node (lf 102815008776339) (lf 1008911876090232843) (lf 1071975470918910040) (lf 102815008776339)) (node (lf 106115691405495) (lf 864793389882146874) (lf 106115691405495) (lf 106115691405495)) (node (lf 122610379350171) (lf 1103500667102363686) (lf 122610379350171) (lf 122610379350171)) (node (lf 3490077) (lf 6051207677487115059220) (lf 3490077) (lf 3490077))) (node (node (lf 12013854883) (lf 123154631278688) (lf 12013854883) (lf 12013854883)) (node (lf 14295802051) (lf 1116998268758048832) (lf 14295802051) (lf 14295802051)) (node (lf 15369789635) (lf 693635708220506120) (lf 15369789635) (lf 15369789635)) (node (lf 3342663) (lf 720658409120333846) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9740205138888510980100) (lf 3539325) (lf 909828290536620064) (lf 9740205138888510980100)) (node (lf 7449485359) (lf 125359358771296) (lf 7449485359) (lf 7449485359)) (node (lf 14765605060) (lf 9150639028225121796196) (lf 14765605060) (lf 14765605060)) (node (lf 15973810352) (lf 107764488110088) (lf 15973810352) (lf 15973810352))) (node (node (lf 5570224147) (lf 864791188308672523) (lf 972868784883367974) (lf 5570224147)) (node (lf 135802102669463) (lf 1053936877919060012) (lf 135802102669463) (lf 135802102669463)) (node (lf 9003002017000365523092) (lf 1103486372377247766) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16510599358) (lf 693631313797922828) (lf 16510599358) (lf 16510599358))) (node (node (lf 1279072873855795220) (lf 109960491745352) (lf 8560262135479863541828) (lf 1279072873855795220)) (node (lf 7084410014100092207262) (lf 8634031091878768312378) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 794717) (lf 134702926594110) (lf 794717) (lf 794717)) (node (lf 3195179) (lf 7231844334202947633172) (lf 3195179) (lf 3195179))) (node (node (lf 1026915284114751620) (lf 105564659515436) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 47834058006599) (lf 8412697192288196706376) (lf 47834058006599) (lf 47834058006599)) (node (lf 13134568226422339960868) (lf 765694402843820040) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3473749) (lf 1044936278686892054) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548883) (lf 3490145) (lf 6493992588950267789338) (lf 548883)) (node (lf 90068884478223274941366282) (lf 105565599039546) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57730333745223) (lf 8265123246295321624660) (lf 57730333745223) (lf 57730333745223)) (node (lf 57731273498697) (lf 747685501624123400) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 139275) (lf 13422911560) (lf 828753601907441700) (lf 139275)) (node (lf 11215908654132681342992) (lf 9150404810258172526636) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040714439) (lf 134703730999304) (lf 16040714439) (lf 16040714439)) (node (lf 1859795) (lf 108857020432392) (lf 1859795) (lf 1859795))) (node (node (lf 10256632915856606773254) (lf 1053942377691824182) (lf 882802289357127728) (lf 10256632915856606773254)) (node (lf 11585104749883086422042) (lf 954863182332723254) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332287332425) (lf 134702523744288) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260681) (lf 7010528436916257636364) (lf 3260681) (lf 3260681))) (node (node (lf 12819095707) (lf 1117009263874179083) (lf 12819095707) (lf 12819095707)) (node (lf 869298094524989600) (lf 7822320312737077985344) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1008928926708908190) (lf 972886379418288198) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3359031) (lf 792714903646765076) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597603) (lf 3457387) (lf 891813891624452122) (lf 1597603)) (node (lf 24741897609229) (lf 128655746220096) (lf 24741897609229) (lf 24741897609229)) (node (lf 119310502125765) (lf 119853613269078) (lf 119310502125765) (lf 119310502125765)) (node (lf 131407411962059) (lf 891802890870751240) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1695883) (lf 835595) (lf 101166076264484) (lf 1695883)) (node (lf 3691405347) (lf 8265042159511796252716) (lf 3691405347) (lf 3691405347)) (node (lf 6107586627) (lf 1103490769752735756) (lf 6107586627) (lf 6107586627)) (node (lf 2023607) (lf 5534689831825006821388) (lf 2023607) (lf 2023607))) (node (node (lf 12416458901) (lf 102263641915450) (lf 972886383511928902) (lf 12416458901)) (node (lf 12685107373) (lf 1008906378935009334) (lf 12685107373) (lf 12685107373)) (node (lf 1794139) (lf 1103492970386636836) (lf 1794139) (lf 1794139)) (node (lf 3227927) (lf 8560145011103226118156) (lf 3227927) (lf 3227927))) (node (node (lf 1008911880453079184) (lf 1026940570868416602) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15235375299) (lf 8265123235300205346880) (lf 15235375299) (lf 15235375299)) (node (lf 123709958095064) (lf 765688905285599240) (lf 123709958095064) (lf 123709958095064)) (node (lf 3440961) (lf 999880487445594132) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074183301) (lf 3449251) (lf 7969732118148251156512) (lf 11074183301)) (node (lf 97318390243469) (lf 136353669906516) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698537163) (lf 9150593986731289870426) (lf 14698537163) (lf 14698537163)) (node (lf 1648378493358686254) (lf 882798990016725000) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 3288604689) (lf 954857688331354156) (lf 909828290939273254) (lf 3288604689)) (node (lf 34638307581975) (lf 1116987273641639980) (lf 34638307581975) (lf 34638307581975)) (node (lf 12544182333624451366932) (lf 134700107169812) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 893021) (lf 8781316788803793485836) (lf 893021) (lf 893021))) (node (node (lf 837756402512576650) (lf 1053947874981527616) (lf 7969885257028256448574) (lf 837756402512576650)) (node (lf 106115691372719) (lf 900822185827434554) (lf 106115691372719) (lf 106115691372719)) (node (lf 122610245066907) (lf 1103489672254357546) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277089) (lf 6125012668180596998164) (lf 3277089) (lf 3277089))) (node (node (lf 8338730055520019054755) (lf 1117015861950873696) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15369576645) (lf 8265096218100487585864) (lf 15369576645) (lf 15369576645)) (node (lf 1053967672365564066) (lf 101165002031112) (lf 1053967672365564066) (lf 1053967672365564066)) (node (lf 3195211) (lf 738672807629848598) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1138699) (lf 105562176487435) (lf 7305766425083811184672) (lf 1138699)) (node (lf 4228243495) (lf 15301656676) (lf 4228243495) (lf 4228243495)) (node (lf 14765555852) (lf 134699569741832) (lf 14765555852) (lf 14765555852)) (node (lf 974931) (lf 118759604551688) (lf 974931) (lf 974931))) (node (node (lf 14161191059) (lf 954863182198259723) (lf 7969786166841337839658) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 8264979114614571089974) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232775720983) (lf 1103492969447112726) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195139) (lf 7010483400919983849484) (lf 3195139) (lf 3195139))) (node (node (lf 1302559) (lf 116557292945492) (lf 999907975236288582) (lf 1302559)) (node (lf 175926223028256) (lf 1026922976333447226) (lf 175926223028256) (lf 175926223028256)) (node (lf 1810651) (lf 16443179088) (lf 1810651) (lf 1810651)) (node (lf 3375405) (lf 8560009907512451268628) (lf 3375405) (lf 3375405))) (node (node (lf 56628540137507) (lf 119858310889516) (lf 56628540137507) (lf 56628540137507)) (node (lf 98530627489893313900199942) (lf 8412724213885960978504) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108474179749) (lf 891795194289242120) (lf 128108474179749) (lf 128108474179749)) (node (lf 3408215) (lf 7969885235038023893014) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1138821) (lf 3391845) (lf 7453223280784909303834) (lf 1138821)) (node (lf 129204227498147) (lf 123157785346106) (lf 129204227498147) (lf 129204227498147)) (node (lf 57729796874309) (lf 8412724220483030745172) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241481) (lf 855771894291628040) (lf 15638241481) (lf 15638241481))) (node (node (lf 385035) (lf 1106006) (lf 7453250307880231714852) (lf 385035)) (node (lf 12953460911) (lf 8264979109117012951084) (lf 12953460911) (lf 12953460911)) (node (lf 1513262256791076936) (lf 134705744510984) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2040053) (lf 1071965570347876360) (lf 2040053) (lf 2040053))) (node (node (lf 84023517546408279781031942) (lf 864793387331960843) (lf 972874282441506864) (lf 84023517546408279781031942)) (node (lf 103916399648939) (lf 954863183406465078) (lf 103916399648939) (lf 103916399648939)) (node (lf 12691792317210438565960) (lf 1103490771094913056) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3195149) (lf 7969759128750899150860) (lf 3195149) (lf 3195149))) (node (node (lf 14966841503) (lf 123154362794070) (lf 14966841503) (lf 14966841503)) (node (lf 5570601027) (lf 8633977051981774651456) (lf 5570601027) (lf 5570601027)) (node (lf 53332689952801) (lf 134703731048522) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391803) (lf 855765298430066708) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409359877) (lf 3342703) (lf 8191210137324945391642) (lf 1409359877)) (node (lf 59926672416805) (lf 119860189937736) (lf 59926672416805) (lf 59926672416805)) (node (lf 1044953874296258756) (lf 123152148201558) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 130857656139978) (lf 792724797103849480) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1433759) (lf 15704612970) (lf 8560145024297365651492) (lf 1433759)) (node (lf 12550824099) (lf 9150485875051465343020) (lf 12550824099) (lf 12550824099)) (node (lf 14295916739) (lf 1103512759985618956) (lf 14295916739) (lf 14295916739)) (node (lf 206716307161176) (lf 6124985642184786214924) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 101165808402580) (lf 1116994970222805003) (lf 111063023091786) (lf 101165808402580)) (node (lf 35738356244535) (lf 8634103147273783115830) (lf 35738356244535) (lf 35738356244535)) (node (lf 52232909840411) (lf 1103509463061299236) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195163) (lf 8191246158425383026700) (lf 3195163) (lf 3195163))) (node (node (lf 2886000675) (lf 1053962166686400523) (lf 2886000675) (lf 2886000675)) (node (lf 55531042021443) (lf 8412724209487914467392) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709823844512) (lf 882782497342062600) (lf 123709823844512) (lf 123709823844512)) (node (lf 3178821) (lf 5903651740395191353366) (lf 3178821) (lf 3178821)))) (node (node (node (lf 73735) (lf 3187075) (lf 7969741125347505913888) (lf 73735)) (node (lf 792728653582860428) (lf 835670) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15772377291) (lf 9150639022727563657306) (lf 15772377291) (lf 15772377291)) (node (lf 16040943791) (lf 972870983906312200) (lf 16040943791) (lf 16040943791))) (node (node (lf 11879456909) (lf 1008900880973791243) (lf 1044936279760633894) (lf 11879456909)) (node (lf 11437512780695877238806) (lf 9150566939844758159404) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 119311307530389) (lf 1103512760522489876) (lf 119311307530389) (lf 119311307530389)) (node (lf 1810621) (lf 6051225687487578062860) (lf 1810621) (lf 1810621))) (node (node (lf 2214813717) (lf 109960223178824) (lf 891820483728162884) (lf 2214813717)) (node (lf 12953575583) (lf 900822186901176378) (lf 12953575583) (lf 12953575583)) (node (lf 999920078253801626) (lf 1103500667370799146) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227941) (lf 7231817312605183361044) (lf 3227941) (lf 3227941))) (node (node (lf 6778298373) (lf 1053967664244621323) (lf 6778298373) (lf 6778298373)) (node (lf 15369674949) (lf 9150539933640156676168) (lf 15369674949) (lf 15369674949)) (node (lf 55531981545509) (lf 909808493555515400) (lf 55531981545509) (lf 55531981545509)) (node (lf 3211601) (lf 8560036930209727168534) (lf 3211601) (lf 3211601)))) (node (node (node (lf 614411) (lf 11543085067) (lf 8191237162221244547104) (lf 614411)) (node (lf 11879702695) (lf 16643981414) (lf 11879702695) (lf 11879702695)) (node (lf 6376005711) (lf 82471626653704) (lf 6376005711) (lf 6376005711)) (node (lf 1007667) (lf 882809985133166600) (lf 1007667) (lf 1007667))) (node (node (lf 12013756563) (lf 100064886964278) (lf 101166478917674) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 7822284278442500816950) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232641372183) (lf 1103509462121775126) (lf 52232641372183) (lf 52232641372183)) (node (lf 3285391) (lf 6272631652368769122316) (lf 3285391) (lf 3285391))) (node (node (lf 6375612447) (lf 981901273039798283) (lf 8560289158177139441734) (lf 6375612447)) (node (lf 106115691421873) (lf 8265123232001670463546) (lf 106115691421873) (lf 106115691421873)) (node (lf 1826911) (lf 134706147819630) (lf 1826911) (lf 1826911)) (node (lf 3522861) (lf 738671708118220820) (lf 3522861) (lf 3522861))) (node (node (lf 10847144912192639614982) (lf 128654404042796) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 927851487757353094) (lf 1026930673049174088) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1099005867796758692) (lf 1044917583901540360) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3277145) (lf 8560289131788860375062) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 155653) (lf 3490139) (lf 7010483408616565243930) (lf 155653)) (node (lf 100066766635142) (lf 12214517814) (lf 100066766635142) (lf 100066766635142)) (node (lf 44535120453701) (lf 9150639012831959007304) (lf 44535120453701) (lf 44535120453701)) (node (lf 56631493189671) (lf 882790193923571720) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1155085) (lf 12483354682) (lf 8560181050895361425440) (lf 1155085)) (node (lf 16040452267) (lf 7822239236948668891180) (lf 16040452267) (lf 16040452267)) (node (lf 6375989319) (lf 134701583253512) (lf 6375989319) (lf 6375989319)) (node (lf 2023669) (lf 891820483057057800) (lf 2023669) (lf 2023669))) (node (node (lf 5704425477) (lf 1008906378532012043) (lf 8560262121186212380714) (lf 5704425477)) (node (lf 16711688377) (lf 900819986804178998) (lf 16711688377) (lf 16711688377)) (node (lf 1777753) (lf 134702523695130) (lf 1777753) (lf 1777753)) (node (lf 3449251) (lf 7969732107153134878732) (lf 3449251) (lf 3449251))) (node (node (lf 6375596055) (lf 1026937269984591883) (lf 1071975465952673872) (lf 6375596055)) (node (lf 106115557171361) (lf 1008908577958264890) (lf 106115557171361) (lf 106115557171361)) (node (lf 123710025195727) (lf 1103490773510832196) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326257) (lf 747678907372978196) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1335431) (lf 3359079) (lf 6494019610548032061466) (lf 1335431)) (node (lf 6862972516324592599178) (lf 109964048269376) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 57730333810761) (lf 8634103163766457532500) (lf 57730333810761) (lf 57730333810761)) (node (lf 61030211084363) (lf 972865486348091400) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1187979) (lf 15033491552) (lf 792723699739787300) (lf 1187979)) (node (lf 864788446912544912) (lf 8412580083304722071596) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1513262256791027728) (lf 1103466580496564236) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 8121147479) (lf 127550328799240) (lf 8121147479) (lf 8121147479))) (node (node (lf 819742003734659206) (lf 954865381221548043) (lf 1044939579503476798) (lf 819742003734659206)) (node (lf 102816351084699) (lf 100062403936310) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564368585) (lf 1103473179177041956) (lf 14564368585) (lf 14564368585)) (node (lf 3211535) (lf 855785093665898508) (lf 3211535) (lf 3211535))) (node (node (lf 12953329823) (lf 128652189450326) (lf 12953329823) (lf 12953329823)) (node (lf 13624713411) (lf 954868680964603968) (lf 13624713411) (lf 13624713411)) (node (lf 12986944728738600452128) (lf 1103503968992739416) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3244351) (lf 891794095449096212) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630618117) (lf 3473779) (lf 8191246166121964421146) (lf 4630618117)) (node (lf 97318390292645) (lf 136352864600136) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663051) (lf 1117018059967332438) (lf 1663051) (lf 1663051)) (node (lf 7315742765) (lf 909818389160312840) (lf 7315742765) (lf 7315742765))) (node (node (lf 1140957193) (lf 819749693805658123) (lf 8781695104366632828964) (lf 1140957193)) (node (lf 20669939732) (lf 954857685848326188) (lf 20669939732) (lf 20669939732)) (node (lf 1744981) (lf 1103473178103300116) (lf 1744981) (lf 1744981)) (node (lf 1121531563521802424) (lf 7231790286609372577804) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1269787) (lf 105562176667712) (lf 130854232637520) (lf 1269787)) (node (lf 11732417495893935570974) (lf 8043645209526441345082) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 104576584816600607743361050) (lf 1103490771497566246) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3391773) (lf 1071933684510752780) (lf 3391773) (lf 3391773))) (node (node (lf 12013838499) (lf 1026943867054456843) (lf 12013838499) (lf 12013838499)) (node (lf 11953940565910645915652) (lf 8634103152771341254720) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7181492323) (lf 1044912086343319560) (lf 7181492323) (lf 7181492323)) (node (lf 3227975) (lf 693636811356061718) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1368199) (lf 3441021) (lf 855785095008075808) (lf 1368199)) (node (lf 3288719403) (lf 14630568026) (lf 3288719403) (lf 3288719403)) (node (lf 13624713357) (lf 1117015860944093280) (lf 13624713357) (lf 13624713357)) (node (lf 1949928) (lf 96762392346632) (lf 1949928) (lf 1949928))) (node (node (lf 1812111379) (lf 837769595309211702) (lf 7969885243834116915238) (lf 1812111379)) (node (lf 135802505339063) (lf 1026915279886385196) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003002018649834406084) (lf 747680009770287126) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16040845503) (lf 7010456379322219577356) (lf 16040845503) (lf 16040845503))) (node (node (lf 2214764557) (lf 1026930672914726919) (lf 999906875724660804) (lf 2214764557)) (node (lf 12819325087) (lf 8265096210403906191418) (lf 12819325087) (lf 12819325087)) (node (lf 6241869909) (lf 1103492971191943216) (lf 6241869909) (lf 6241869909)) (node (lf 3309863) (lf 6272613642368306118676) (lf 3309863) (lf 3309863))) (node (node (lf 125355869642914) (lf 1117021359777448042) (lf 125355869642914) (lf 125355869642914)) (node (lf 1630279) (lf 1053952271081717832) (lf 1630279) (lf 1630279)) (node (lf 13134568226422340206628) (lf 1071938082556772360) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3375445) (lf 7969786155846221561878) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 286731) (lf 3375457) (lf 720660608143589402) (lf 286731)) (node (lf 58827831877675) (lf 12214648886) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933703852103) (lf 116555078352980) (lf 48933703852103) (lf 48933703852103)) (node (lf 108203214755541699262988326) (lf 972862187813158920) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 11611021453) (lf 12885426187) (lf 8560262115688654241824) (lf 11611021453)) (node (lf 1450033) (lf 8412535047308448284716) (lf 1450033) (lf 1450033)) (node (lf 14966972619) (lf 134703328296968) (lf 14966972619) (lf 14966972619)) (node (lf 2023651) (lf 1044942872669356040) (lf 2023651) (lf 2023651))) (node (node (lf 116558232961156) (lf 1026920779927552054) (lf 972878686393663536) (lf 116558232961156)) (node (lf 34638576050203) (lf 900819987877920822) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287348809) (lf 1103472079396962336) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178761) (lf 747674509326467084) (lf 3178761) (lf 3178761))) (node (node (lf 12819112095) (lf 1053958868151468043) (lf 12819112095) (lf 12819112095)) (node (lf 869299194305118368) (lf 1053944574500454458) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15101321375) (lf 1103492972668338246) (lf 15101321375) (lf 15101321375)) (node (lf 3473717) (lf 765693305882492948) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597579) (lf 3359083) (lf 7453250302382673575962) (lf 1597579)) (node (lf 1417261) (lf 123158187999296) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485877828) (lf 9150639019429028773972) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 109412288176133265261609002) (lf 765702099425329160) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1695889) (lf 15301640203) (lf 882806693040783396) (lf 1695889)) (node (lf 417827) (lf 7822320301741961707564) (lf 417827) (lf 417827)) (node (lf 5704933395) (lf 134702523580428) (lf 5704933395) (lf 5704933395)) (node (lf 7986667575) (lf 1071975465952673800) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416458903) (lf 981886982408585274) (lf 1044942878038360132) (lf 12416458903)) (node (lf 846779546229620890) (lf 8412697182392592056374) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 16711950553) (lf 1103486373316771876) (lf 16711950553) (lf 16711950553)) (node (lf 3326223) (lf 1044936278015803404) (lf 3326223) (lf 3326223))) (node (node (lf 15100813457) (lf 1008926172358901850) (lf 15100813457) (lf 15100813457)) (node (lf 14161600707) (lf 1026926274868330560) (lf 14161600707) (lf 14161600707)) (node (lf 123710025212065) (lf 720652908340805640) (lf 123710025212065) (lf 123710025212065)) (node (lf 3350935) (lf 8781541973183208931348) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3375481) (lf 6272631663363885400096) (lf 10000375941)) (node (lf 95119232770189) (lf 125358553464916) (lf 95119232770189) (lf 95119232770189)) (node (lf 12175328519692063694858) (lf 8412724223781565628506) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1648378493627318318) (lf 1044926379994693640) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 2214731785) (lf 864785695515344940) (lf 855785095410728998) (lf 2214731785)) (node (lf 34638307680295) (lf 1008900880974135340) (lf 34638307680295) (lf 34638307680295)) (node (lf 51132995510293) (lf 1103489670777962516) (lf 51132995510293) (lf 51132995510293)) (node (lf 1007675) (lf 7969660049559096819724) (lf 1007675) (lf 1007675))) (node (node (lf 120407194820755) (lf 1026926277217255488) (lf 1044957171689521246) (lf 120407194820755)) (node (lf 106115691405487) (lf 8633941019886220738618) (lf 106115691405487) (lf 106115691405487)) (node (lf 121510733439131) (lf 1103503965637296166) (lf 121510733439131) (lf 121510733439131)) (node (lf 3522845) (lf 7305586274501646270484) (lf 3522845) (lf 3522845))) (node (node (lf 15235080355) (lf 1053965467167572064) (lf 15235080355) (lf 15235080355)) (node (lf 15369543875) (lf 9150639008433912496192) (lf 15369543875) (lf 15369543875)) (node (lf 15369789603) (lf 720657306387382280) (lf 15369789603) (lf 15369789603)) (node (lf 3457353) (lf 6272631657866327261206) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9740205138888510980100) (lf 3383707) (lf 101165807829024) (lf 9740205138888510980100)) (node (lf 3154468903) (lf 15033221216) (lf 3154468903) (lf 3154468903)) (node (lf 13557596300) (lf 1117021358502264934) (lf 13557596300) (lf 13557596300)) (node (lf 1900720) (lf 108863999754248) (lf 1900720) (lf 1900720))) (node (node (lf 10134659219) (lf 900819990092513334) (lf 999890383050244134) (lf 10134659219)) (node (lf 105015642841239) (lf 9150638997438796218412) (lf 105015642841239) (lf 105015642841239)) (node (lf 9003002018649834291348) (lf 855766400827375638) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 15973728446) (lf 6051252709085342334988) (lf 15973728446) (lf 15973728446))) (node (node (lf 1279072873855795212) (lf 1053952273028038728) (lf 909835981749305414) (lf 1279072873855795212)) (node (lf 1581121) (lf 9150539925943575281722) (lf 1581121) (lf 1581121)) (node (lf 761941) (lf 134703329247300) (lf 761941) (lf 761941)) (node (lf 3244331) (lf 7305631310497920057364) (lf 3244331) (lf 3244331))) (node (node (lf 125355869642884) (lf 109962706092076) (lf 125355869642884) (lf 125355869642884)) (node (lf 56630151028807) (lf 981894676775387208) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108474425541) (lf 792716001010696200) (lf 128108474425541) (lf 128108474425541)) (node (lf 3490133) (lf 1071957876451164182) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548899) (lf 3514795) (lf 828752501724708890) (lf 548899)) (node (lf 90068884532267569981440010) (lf 109963645616186) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48933166964745) (lf 8412697198885266473044) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500755017) (lf 765699900402040840) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 253969) (lf 14228185172) (lf 8560036937906308562980) (lf 253969)) (node (lf 1369129474381430800) (lf 7379535393577343860780) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 16040845519) (lf 16442327048) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 972886377069330440) (lf 1859763) (lf 1859763))) (node (node (lf 10256777031044682629126) (lf 1116992772206690358) (lf 891809488611885104) (lf 10256777031044682629126)) (node (lf 105016045559987) (lf 8043735279319965663286) (lf 105016045559987) (lf 105016045559987)) (node (lf 66526963769429) (lf 101165808181280) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293449) (lf 7305676342096147333132) (lf 3293449) (lf 3293449))) (node (node (lf 14966579355) (lf 1117009265149542484) (lf 14966579355) (lf 14966579355)) (node (lf 1597507) (lf 900825484362317888) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 1103503967784779846) (lf 1843297) (lf 1843297)) (node (lf 3408183) (lf 891813891221798932) (lf 3408183) (lf 3408183)))) (node (node (node (lf 7158066364012550996100) (lf 3244399) (lf 909828290133966874) (lf 7158066364012550996100)) (node (lf 59926403964965) (lf 136352327729216) (lf 59926403964965) (lf 59926403964965)) (node (lf 128106595147973) (lf 1053962166686400598) (lf 128106595147973) (lf 128106595147973)) (node (lf 131407411962027) (lf 90165322481672) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1302663) (lf 1138790) (lf 972878685588357156) (lf 1302663)) (node (lf 12550856883) (lf 8412616112101741101100) (lf 12550856883) (lf 12550856883)) (node (lf 6107586579) (lf 134699570298892) (lf 6107586579) (lf 6107586579)) (node (lf 2039929) (lf 5682263784414951669772) (lf 2039929) (lf 2039929))) (node (node (lf 14563942549) (lf 1053944576446644282) (lf 999907981276201030) (lf 14563942549)) (node (lf 12953559213) (lf 8634085132875273601078) (lf 12953559213) (lf 12953559213)) (node (lf 51133398278219) (lf 134701180911652) (lf 51133398278219) (lf 51133398278219)) (node (lf 3277079) (lf 882782498147827724) (lf 3277079) (lf 3277079))) (node (node (lf 1335331) (lf 1026940568519524363) (lf 1335331) (lf 1335331)) (node (lf 8338874188302428700867) (lf 8412697187890150195264) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1013431976714764448) (lf 792710503452475400) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3506497) (lf 1044916484390387732) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221666949) (lf 3473785) (lf 828753601639006240) (lf 13221666949)) (node (lf 103915728511117) (lf 14630469718) (lf 103915728511117) (lf 103915728511117)) (node (lf 15772278987) (lf 1026940568653824090) (lf 15772278987) (lf 15772278987)) (node (lf 13503516619794991923246) (lf 891806189405683720) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5436088337) (lf 94567328825388) (lf 101166210482214) (lf 5436088337)) (node (lf 65425170161703) (lf 8265123224305089069100) (lf 65425170161703) (lf 65425170161703)) (node (lf 12544200348022960848916) (lf 1103500665894404116) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 208915397443676) (lf 5682272791614206427148) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 981871590588432522) (lf 1116998269764829248) (lf 8560181067388035842110) (lf 981871590588432522)) (node (lf 106115691372703) (lf 8043681238323460374586) (lf 106115691372703) (lf 106115691372703)) (node (lf 122610245001371) (lf 1103490771766001706) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293473) (lf 6272586620770541846548) (lf 3293473) (lf 3293473))) (node (node (lf 1351717) (lf 1117015860944044043) (lf 1351717) (lf 1351717)) (node (lf 13490495621) (lf 8412670170690432434248) (lf 13490495621) (lf 13490495621)) (node (lf 1876069) (lf 855765297221763080) (lf 1876069) (lf 1876069)) (node (lf 3244363) (lf 828753600967917590) (lf 3244363) (lf 3244363)))) (node (node (node (lf 106507) (lf 9060401163) (lf 7305793446681575456800) (lf 106507)) (node (lf 7449468967) (lf 128658162139236) (lf 7449468967) (lf 7449468967)) (node (lf 1695823) (lf 134700106678280) (lf 1695823) (lf 1695823)) (node (lf 974899) (lf 122058139484168) (lf 974899) (lf 974899))) (node (node (lf 10403111059) (lf 954863185889493046) (lf 8560081977201117233194) (lf 10403111059)) (node (lf 9076653869361651925158) (lf 8412553067204515938358) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106488855) (lf 134700241387542) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227907) (lf 7231844329804901122060) (lf 3227907) (lf 3227907))) (node (node (lf 2214846491) (lf 116554004594699) (lf 1044943972181082182) (lf 2214846491)) (node (lf 1441187619047604256) (lf 102261427191866) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101305045) (lf 134704671424600) (lf 15101305045) (lf 15101305045)) (node (lf 3391789) (lf 828752501322055700) (lf 3391789) (lf 3391789))) (node (node (lf 56628540203047) (lf 123156845821996) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217785703672605851654) (lf 1008916274539659336) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1099005867797004484) (lf 82468740972552) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3424599) (lf 8191246163922941165590) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204357) (lf 3424613) (lf 7969732114849716273178) (lf 1204357)) (node (lf 129205167038635) (lf 125356808634426) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535120437257) (lf 1008922871609426004) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835899593) (lf 882793492458504200) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 385031) (lf 1138774) (lf 7969759141945038684196) (lf 385031)) (node (lf 106114751766673) (lf 9150422824656682041388) (lf 106114751766673) (lf 106114751766673)) (node (lf 12396644407632502259728) (lf 134706147213320) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007269) (lf 111056043720712) (lf 2007269) (lf 2007269))) (node (node (lf 10671546515) (lf 900822189115768890) (lf 1044931877553176624) (lf 10671546515)) (node (lf 103916399583387) (lf 8634031089679745056822) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709622493385) (lf 134700912476192) (lf 123709622493385) (lf 123709622493385)) (node (lf 3244301) (lf 8191120057635816423436) (lf 3244301) (lf 3244301))) (node (node (lf 8191210140627843104918) (lf 123151745466379) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 6644342851) (lf 9150485886046581620800) (lf 6644342851) (lf 6644342851)) (node (lf 53332555735073) (lf 1103500669518282826) (lf 53332555735073) (lf 53332555735073)) (node (lf 3440955) (lf 7305793440084505690132) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 7305793443383040573466) (lf 2483101701)) (node (lf 59926403915789) (lf 123158724870216) (lf 59926403915789) (lf 59926403915789)) (node (lf 118760746303684) (lf 1053965465221333078) (lf 118760746303684) (lf 118760746303684)) (node (lf 130857656139946) (lf 101166210138120) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1695903) (lf 16644104312) (lf 891802891542118436) (lf 1695903)) (node (lf 12550824083) (lf 954857684774584364) (lf 12550824083) (lf 12550824083)) (node (lf 14295916691) (lf 1103464382010146836) (lf 14295916691) (lf 14295916691)) (node (lf 206716307046488) (lf 6272559594774731063308) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 118757994446996) (lf 1116994971498381370) (lf 1071967774337515594) (lf 118757994446996)) (node (lf 35738356211759) (lf 9150611981338590085174) (lf 35738356211759) (lf 35738356211759)) (node (lf 50033349713947) (lf 1103512761596231716) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244315) (lf 7969903243938975268876) (lf 3244315) (lf 3244315))) (node (node (lf 3422871587) (lf 1053962168901124186) (lf 3422871587) (lf 3422871587)) (node (lf 55531042054213) (lf 1008911876493148224) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859683) (lf 891789696731021320) (lf 1859683) (lf 1859683)) (node (lf 3195205) (lf 6051225692985136201750) (lf 3195205) (lf 3195205)))) (node (node (node (lf 188423) (lf 3219847) (lf 7305676353091263610912) (lf 188423)) (node (lf 846773498580123788) (lf 15704342614) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 129207314800843) (lf 1026943867188707424) (lf 129207314800843) (lf 129207314800843)) (node (lf 1958095) (lf 101166881308680) (lf 1958095) (lf 1958095))) (node (node (lf 11879587985) (lf 1053936877918584843) (lf 1071957877524906022) (lf 11879587985)) (node (lf 101717107957927) (lf 8412724198492798189612) (lf 101717107957927) (lf 101717107957927)) (node (lf 117112149942421) (lf 1103466581167652886) (lf 117112149942421) (lf 117112149942421)) (node (lf 16376365244) (lf 6125012663782550487052) (lf 16376365244) (lf 16376365244))) (node (node (lf 2214813709) (lf 981894678989979720) (lf 7969885260326791331908) (lf 2214813709)) (node (lf 105015911309487) (lf 8633977048683239768122) (lf 105015911309487) (lf 105015911309487)) (node (lf 990912328639266970) (lf 1103509463463952426) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3309861) (lf 7305604288900155785236) (lf 3309861) (lf 3309861))) (node (node (lf 10773348923200854310916) (lf 1053967666459263076) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14295801989) (lf 981894675970048072) (lf 14295801989) (lf 14295801989)) (node (lf 59930430971973) (lf 81369229328392) (lf 59930430971973) (lf 59930430971973)) (node (lf 3244369) (lf 828755799991205910) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1155211) (lf 11543863340) (lf 8560172043696106668064) (lf 1155211)) (node (lf 12819243183) (lf 136355146301546) (lf 12819243183) (lf 12819243183)) (node (lf 7449747535) (lf 134700509380616) (lf 7449747535) (lf 7449747535)) (node (lf 811091) (lf 891817184522125320) (lf 811091) (lf 811091))) (node (node (lf 14161240211) (lf 981884783385329718) (lf 7453376411968333201450) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 8265006136212335362102) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65427317907479) (lf 1103512760656707606) (lf 65427317907479) (lf 65427317907479)) (node (lf 3293443) (lf 828752500785184780) (lf 3293443) (lf 3293443))) (node (node (lf 2080595991) (lf 981901276328181844) (lf 999910174259544138) (lf 2080595991)) (node (lf 106115691389105) (lf 8412697184591615311930) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332690034775) (lf 1103490773108179006) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178801) (lf 7969732111551181389844) (lf 3178801) (lf 3178801))) (node (node (lf 10847144912193109417990) (lf 136350985551916) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 109964519030918) (lf 8634103157169387765832) (lf 109964519030918) (lf 109964519030918)) (node (lf 57731273482311) (lf 720660604922314760) (lf 57731273482311) (lf 57731273482311)) (node (lf 3342681) (lf 6051252716781923729434) (lf 3342681) (lf 3342681)))))) (node (node (node (node (node (lf 286725) (lf 3539291) (lf 7231844337501482516506) (lf 286725)) (node (lf 100067236438150) (lf 119858981978166) (lf 100067236438150) (lf 100067236438150)) (node (lf 48933166964805) (lf 981901273039814740) (lf 48933166964805) (lf 48933166964805)) (node (lf 61029808136231) (lf 891797393312530440) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 3020038157) (lf 12482723851) (lf 909815091028377632) (lf 3020038157)) (node (lf 12819226791) (lf 819749695953223724) (lf 12819226791) (lf 12819226791)) (node (lf 7449731143) (lf 134701985955848) (lf 7449731143) (lf 7449731143)) (node (lf 2007267) (lf 107757508788232) (lf 2007267) (lf 2007267))) (node (node (lf 696341) (lf 1008906381418037302) (lf 891813893100847152) (lf 696341)) (node (lf 136352328261814) (lf 8043681236124437119030) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332287348821) (lf 1103489671180615706) (lf 53332287348821) (lf 53332287348821)) (node (lf 3514795) (lf 8560027917512914272268) (lf 3514795) (lf 3514795))) (node (node (lf 6375858207) (lf 1026937272601968724) (lf 1044957166320730192) (lf 6375858207)) (node (lf 106115557105825) (lf 8634085135074296856634) (lf 106115557105825) (lf 106115557105825)) (node (lf 15101321435) (lf 134703328395332) (lf 15101321435) (lf 15101321435)) (node (lf 3375413) (lf 7010528441314304147476) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597575) (lf 3408231) (lf 828755800259641370) (lf 1597575)) (node (lf 8633859947400709554314) (lf 116561118134336) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933703852041) (lf 9150611997831264501844) (lf 48933703852041) (lf 48933703852041)) (node (lf 59930565173323) (lf 999887084514967560) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 1187975) (lf 15033171979) (lf 7969786163542802956324) (lf 1187975)) (node (lf 1466419) (lf 864785693300752428) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 1103469879031496716) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 130849266335752) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805764245) (lf 102260353220615) (lf 891820490707484740) (lf 10805764245)) (node (lf 855787295844221098) (lf 1053942375477067830) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 16711885013) (lf 1103475378200330276) (lf 16711885013) (lf 16711885013)) (node (lf 3244303) (lf 891813890684928012) (lf 3244303) (lf 3244303))) (node (node (lf 15100813471) (lf 136348502523990) (lf 15100813471) (lf 15100813471)) (node (lf 14161584323) (lf 8634031095177303195712) (lf 14161584323) (lf 14161584323)) (node (lf 12986944728738332016672) (lf 666609712007053320) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3277119) (lf 7969885233938512265236) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2483200005) (lf 3506547) (lf 909811792493494298) (lf 2483200005)) (node (lf 103915728511147) (lf 14227783764) (lf 103915728511147) (lf 103915728511147)) (node (lf 58829979639883) (lf 128649974825046) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315693613) (lf 91264834125832) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214731789) (lf 819749699509993516) (lf 828755801064947750) (lf 2214731789)) (node (lf 169328146415636) (lf 8634031084182186917932) (lf 169328146415636) (lf 169328146415636)) (node (lf 51132995625029) (lf 1103475377126588436) (lf 51132995625029) (lf 51132995625029)) (node (lf 1121530463204868280) (lf 7305577262904345001996) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 6107389979) (lf 981890280943468608) (lf 999917876880851032) (lf 6107389979)) (node (lf 11732417495893935505438) (lf 8265006138411358617658) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 104576584825607806998102042) (lf 1103492970520854566) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3440925) (lf 8560262104693537964044) (lf 3440925) (lf 3440925))) (node (node (lf 15235063971) (lf 1026943869671735392) (lf 15235063971) (lf 15235063971)) (node (lf 13490495683) (lf 9150611986836148224064) (lf 13490495683) (lf 13490495683)) (node (lf 6913024035) (lf 1071933684510195720) (lf 6913024035) (lf 6913024035)) (node (lf 3260743) (lf 7969687076654419230742) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1630343) (lf 3473789) (lf 882806692772347936) (lf 1630343)) (node (lf 3288719399) (lf 128657491050586) (lf 3288719399) (lf 3288719399)) (node (lf 14832722061) (lf 9150639026026098540640) (lf 14832722061) (lf 14832722061)) (node (lf 15973810352) (lf 972874282441244680) (lf 15973810352) (lf 15973810352))) (node (node (lf 5570207763) (lf 837769590141796363) (lf 909818389563260966) (lf 5570207763)) (node (lf 101717107859607) (lf 8634103141776224976940) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002018649834406036) (lf 1103475377260806166) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16510730462) (lf 7231817308207136849932) (lf 16510730462) (lf 16510730462))) (node (node (lf 6241394709) (lf 1026930672914726923) (lf 1044942872669454404) (lf 6241394709)) (node (lf 12819292335) (lf 8412670162993851039802) (lf 12819292335) (lf 12819292335)) (node (lf 761947) (lf 134701986218032) (lf 761947) (lf 761947)) (node (lf 3326247) (lf 828750302298767380) (lf 3326247) (lf 3326247))) (node (node (lf 1026915284114751620) (lf 100067101294636) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 47833655337027) (lf 1117002666804428872) (lf 47833655337027) (lf 47833655337027)) (node (lf 13134550210374361710628) (lf 693636807732150280) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3391829) (lf 891813891356016662) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548875) (lf 3408225) (lf 6125057707475405668378) (lf 548875)) (node (lf 58827831861283) (lf 128655075131446) (lf 58827831861283) (lf 58827831861283)) (node (lf 57729796874311) (lf 1053958868151484500) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 999883785980035080) (lf 1908841) (lf 1908841))) (node (node (lf 11610988677) (lf 12886040640) (lf 8560289137286418513952) (lf 11610988677)) (node (lf 11215908654132681342992) (lf 819749697026965548) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040714443) (lf 134703462531080) (lf 16040714443) (lf 16040714443)) (node (lf 2023635) (lf 1071964470836232200) (lf 2023635) (lf 2023635))) (node (node (lf 1237015) (lf 100064618659894) (lf 7305766433879904206896) (lf 1237015)) (node (lf 11585104751532957909034) (lf 8633977046484216512566) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 66526963769431) (lf 1103473178908606496) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211529) (lf 6494019602851450667020) (lf 3211529) (lf 3211529))) (node (node (lf 14966595743) (lf 1053958870366240852) (lf 14966595743) (lf 14966595743)) (node (lf 869299194305052832) (lf 1116994970223165498) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 14967070927) (lf 134703462613062) (lf 14967070927) (lf 14967070927)) (node (lf 3506485) (lf 7969759133148945661972) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335443) (lf 3391851) (lf 7305703371390492999706) (lf 1335443)) (node (lf 26941055131685) (lf 125357211287616) (lf 26941055131685) (lf 26941055131685)) (node (lf 99135754527523827993837576) (lf 1008926169741606998) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 109412288167125515646877738) (lf 792723697592205320) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1302667) (lf 15301959780) (lf 891813892295540772) (lf 1302667)) (node (lf 417811) (lf 900814489246040108) (lf 417811) (lf 417811)) (node (lf 6107619411) (lf 1103486371706159116) (lf 6107619411) (lf 6107619411)) (node (lf 2040055) (lf 1044957166320730120) (lf 2040055) (lf 2040055))) (node (node (lf 14563942551) (lf 981886979388424203) (lf 909835988728627270) (lf 14563942551)) (node (lf 855786745484361882) (lf 9150566945342316298294) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16711885001) (lf 1103489671851704356) (lf 16711885001) (lf 16711885001)) (node (lf 3162391) (lf 855760900383555596) (lf 3162391) (lf 3162391))) (node (node (lf 15101075617) (lf 1008926169741606923) (lf 15101075617) (lf 15101075617)) (node (lf 15235342531) (lf 105559962075200) (lf 15235342531) (lf 15235342531)) (node (lf 123710025179297) (lf 738667307118723080) (lf 123710025179297) (lf 123710025179297)) (node (lf 3375425) (lf 909808493958610964) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074117765) (lf 3408249) (lf 828752502127362080) (lf 11074117765)) (node (lf 103915460059277) (lf 14227914836) (lf 103915460059277) (lf 103915460059277)) (node (lf 99740291233317385788735498) (lf 1008926170144309338) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13503516619794991923246) (lf 1071947978161569800) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3288473609) (lf 900814488306286599) (lf 882806693175001126) (lf 3288473609)) (node (lf 34638307680279) (lf 1026915279752052780) (lf 34638307680279) (lf 34638307680279)) (node (lf 12544200349672429731908) (lf 1103490770289606676) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1007725) (lf 8191020978444014092300) (lf 1007725) (lf 1007725))) (node (node (lf 120409073901723) (lf 1026926274868150283) (lf 1071984267011932264) (lf 120409073901723)) (node (lf 106115691405471) (lf 9150449853951027707962) (lf 106115691405471) (lf 106115691405471)) (node (lf 121510733373595) (lf 1103512761730449446) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178785) (lf 675621313334919188) (lf 3178785) (lf 3178785))) (node (node (lf 12013887651) (lf 1053965465221333003) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182403) (lf 954873077937373256) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772442819) (lf 747678904554258440) (lf 15772442819) (lf 15772442819)) (node (lf 3490121) (lf 828752501456273430) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1188989884648439812) (lf 1105931) (lf 972878685319921696) (lf 1188989884648439812)) (node (lf 4228243499) (lf 128657893703776) (lf 4228243499) (lf 4228243499)) (node (lf 14765605004) (lf 134700107522068) (lf 14765605004) (lf 14765605004)) (node (lf 1007735) (lf 111063023042568) (lf 1007735) (lf 1007735))) (node (node (lf 10403094675) (lf 954863182198259719) (lf 8560262118987189125158) (lf 10403094675)) (node (lf 105015642742935) (lf 7379535399074901999670) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106587207) (lf 1103489670912180246) (lf 48934106587207) (lf 48934106587207)) (node (lf 3162371) (lf 6272613637970259607564) (lf 3162371) (lf 3162371))) (node (node (lf 1279072873453092876) (lf 1117002667811340360) (lf 8191264204709729747014) (lf 1279072873453092876)) (node (lf 35738356162593) (lf 981886979388653626) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101305051) (lf 134703463465030) (lf 15101305051) (lf 15101305051)) (node (lf 3309867) (lf 720657309608706068) (lf 3309867) (lf 3309867))) (node (node (lf 1368103) (lf 116559775957036) (lf 1368103) (lf 1368103)) (node (lf 56630687899719) (lf 8634058121173113978952) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108474425509) (lf 101165136265224) (lf 128108474425509) (lf 128108474425509)) (node (lf 3539285) (lf 882787995705966614) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539297) (lf 7010501423015074758682) (lf 77978150488493595035746308)) (node (lf 102816082665643) (lf 116560715481146) (lf 102816082665643) (lf 102816082665643)) (node (lf 57729259986953) (lf 8634058127770183745620) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500738633) (lf 792721498568917000) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 385041) (lf 14227767307) (lf 7010528450110397169700) (lf 385041)) (node (lf 106114751783085) (lf 7822257251347178405932) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750412361) (lf 134704670638088) (lf 53331750412361) (lf 53331750412361)) (node (lf 1728691) (lf 999907975236206600) (lf 1728691) (lf 1728691))) (node (node (lf 10256777044238822162438) (lf 1116992772475125814) (lf 7969885249331675054128) (lf 10256777044238822162438)) (node (lf 105016045559979) (lf 8265096208204882935862) (lf 105016045559979) (lf 105016045559979)) (node (lf 66526426865737) (lf 1103486373048336416) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326217) (lf 7453250294686092181516) (lf 3326217) (lf 3326217))) (node (node (lf 12819095703) (lf 119855827861590) (lf 12819095703) (lf 12819095703)) (node (lf 4765294659) (lf 8265042170506912530496) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018385) (lf 1103509465343000646) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522871) (lf 101165002522644) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1089541) (lf 3285391) (lf 101165405175834) (lf 1089541)) (node (lf 59926403964941) (lf 116561655005256) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107668906183) (lf 1117012562409111638) (lf 128107668906183) (lf 128107668906183)) (node (lf 131407411765419) (lf 972867685371379720) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1433735) (lf 15704580202) (lf 1071957877390688292) (lf 1433735)) (node (lf 12282388643) (lf 900814490319781932) (lf 12282388643) (lf 12282388643)) (node (lf 102157552558725185994768402) (lf 1103500665357533196) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1693419988264484952) (lf 5903624713299868942348) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 14564139157) (lf 1053944574500093963) (lf 1044943977549987910) (lf 14564139157)) (node (lf 105565801365676) (lf 9150593966940080570422) (lf 105565801365676) (lf 105565801365676)) (node (lf 51133398278171) (lf 1103500666968145956) (lf 51133398278171) (lf 51133398278171)) (node (lf 3293463) (lf 891789697402585100) (lf 3293463) (lf 3293463))) (node (node (lf 2617548835) (lf 1026940571136852058) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 8634058116775067467840) (lf 1613893) (lf 1613893)) (node (lf 123709958095008) (lf 101164465094664) (lf 123709958095008) (lf 123709958095008)) (node (lf 3522881) (lf 1071938082557263892) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221798021) (lf 3506553) (lf 7305658338692754096160) (lf 13221798021)) (node (lf 103915460010125) (lf 15033172054) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698504387) (lf 8634103167064992415834) (lf 14698504387) (lf 14698504387)) (node (lf 1958123) (lf 909820588183601160) (lf 1958123) (lf 1958123))) (node (node (lf 5436219409) (lf 981879282806915083) (lf 972878685722574886) (lf 5436219409)) (node (lf 11437512784544503578662) (lf 8412697176895033917484) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12544200349672429617172) (lf 1103503964429336596) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 2007261) (lf 6272568601973985820684) (lf 2007261) (lf 2007261))) (node (node (lf 981886983952621706) (lf 1116998270033264704) (lf 972881979022901310) (lf 981886983952621706)) (node (lf 12953575607) (lf 8265042167208377647162) (lf 12953575607) (lf 12953575607)) (node (lf 999920078253867210) (lf 909820591472197674) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3178789) (lf 828747003763834900) (lf 3178789) (lf 3178789))) (node (node (lf 6778298403) (lf 1117015862219309152) (lf 6778298403) (lf 6778298403)) (node (lf 125908377215173) (lf 954873079011115080) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731139264549) (lf 882786895388639240) (lf 57731139264549) (lf 57731139264549)) (node (lf 3342667) (lf 747680006884605974) (lf 3342667) (lf 3342667)))) (node (node (node (lf 221195) (lf 123154362793995) (lf 882793493264105504) (lf 221195)) (node (lf 7449600047) (lf 136354743648356) (lf 7449600047) (lf 7449600047)) (node (lf 5436465227) (lf 81372115009544) (lf 5436465227) (lf 5436465227)) (node (lf 1007715) (lf 127555697704968) (lf 1007715) (lf 1007715))) (node (node (lf 12013723795) (lf 100064618528822) (lf 891813892698193962) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 837769593094619190) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232641470487) (lf 1103500666028621846) (lf 52232641470487) (lf 52232641470487)) (node (lf 3252619) (lf 7305631306099873546252) (lf 3252619) (lf 3252619))) (node (node (lf 2214846487) (lf 116557561380948) (lf 8191327255104513048646) (lf 2214846487)) (node (lf 175926222913568) (lf 1053944574500323386) (lf 175926222913568) (lf 175926222913568)) (node (lf 1843421) (lf 134705074077790) (lf 1843421) (lf 1843421)) (node (lf 3440941) (lf 7231862348601457147924) (lf 3440941) (lf 3440941))) (node (node (lf 10846928735012479320070) (lf 125355869110316) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217821735768226848774) (lf 8634085142770878251080) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1099005867797004452) (lf 972859988789870600) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3490135) (lf 972859988790345750) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335429) (lf 3457381) (lf 6272640667264605274138) (lf 1335429)) (node (lf 102816082649251) (lf 12483084346) (lf 102816082649251) (lf 102816082649251)) (node (lf 57730333745221) (lf 8634085149367948017748) (lf 57730333745221) (lf 57730333745221)) (node (lf 16712016073) (lf 891800691847462920) (lf 16712016073) (lf 16712016073))) (node (node (lf 385055) (lf 14630838362) (lf 8560054952304818077732) (lf 385055)) (node (lf 12953460909) (lf 7822284272944942678060) (lf 12953460909) (lf 12953460909)) (node (lf 1513254010252492816) (lf 1103463281961631756) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2007253) (lf 972888576092618760) (lf 2007253) (lf 2007253))) (node (node (lf 12282159251) (lf 900822184887795723) (lf 891817192172601406) (lf 12282159251)) (node (lf 105015911276715) (lf 9150539923744552026166) (lf 105015911276715) (lf 105015911276715)) (node (lf 136904298930389) (lf 1103500666699710496) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293453) (lf 8560054939110678544396) (lf 3293453) (lf 3293453))) (node (node (lf 1318945) (lf 125353386082390) (lf 1318945) (lf 1318945)) (node (lf 5033746499) (lf 954868679890862144) (lf 5033746499) (lf 5033746499)) (node (lf 53332287299617) (lf 134704670638160) (lf 53332287299617) (lf 53332287299617)) (node (lf 3473723) (lf 882786896194338836) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630585349) (lf 3359091) (lf 8560172040397571784730) (lf 4630585349)) (node (lf 11068532859376786292772) (lf 125357748158536) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 127556839325892) (lf 1117015860944044118) (lf 127556839325892) (lf 127556839325892)) (node (lf 130857655943338) (lf 855775192826560520) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1695919) (lf 16643981323) (lf 7969885242734605287460) (lf 1695919)) (node (lf 837769598262853778) (lf 8043735273822407524396) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14698569923) (lf 1103466581033435156) (lf 14698569923) (lf 14698569923)) (node (lf 136904835801273) (lf 6493920523659648335884) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 118759605059732) (lf 900825487650652224) (lf 118759604551760) (lf 118759605059732)) (node (lf 35738356211743) (lf 1116992771199909942) (lf 35738356211743) (lf 35738356211743)) (node (lf 104576584825608357357961290) (lf 1103475378334548006) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3277083) (lf 972854491232206860) (lf 3277083) (lf 3277083))) (node (node (lf 6644097059) (lf 1117012563415990362) (lf 6644097059) (lf 6644097059)) (node (lf 55531042021381) (lf 8634085138372831739968) (lf 55531042021381) (lf 55531042021381)) (node (lf 6913040483) (lf 76971182751752) (lf 6913040483) (lf 6913040483)) (node (lf 3342661) (lf 6272586621870053474326) (lf 3342661) (lf 3342661)))) (node (node (node (lf 319495) (lf 3375485) (lf 7453250305681208459296) (lf 319495)) (node (lf 846771849111306380) (lf 16643981398) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 129207314768067) (lf 8634103170363527299168) (lf 129207314768067) (lf 129207314768067)) (node (lf 1958063) (lf 882802288551657480) (lf 1958063) (lf 1958063))) (node (node (lf 96767761850508) (lf 1116987274648551468) (lf 7969849215037097885734) (lf 96767761850508)) (node (lf 101717107957911) (lf 1008900881376870444) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510599237829) (lf 1103469879702585366) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577847519) (lf 6272586616372495335436) (lf 16577847519) (lf 16577847519))) (node (node (lf 6241394715) (lf 981894679258415176) (lf 8191246189211708604484) (lf 6241394715)) (node (lf 105015911309471) (lf 9150485882748046737466) (lf 105015911309471) (lf 105015911309471)) (node (lf 999919527894007962) (lf 1103512761998884906) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162407) (lf 7453178241490100633620) (lf 3162407) (lf 3162407))) (node (node (lf 125905692565667) (lf 1117018060974129252) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369543813) (lf 1008916274136924232) (lf 15369543813) (lf 15369543813)) (node (lf 57731139018789) (lf 972858889278226440) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293521) (lf 7453250300183650320406) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1269899) (lf 12214919222) (lf 891800692518862880) (lf 1269899)) (node (lf 16040468655) (lf 6863008545114027376684) (lf 16040468655) (lf 16040468655)) (node (lf 5302214727) (lf 134700912082952) (lf 5302214727) (lf 5302214727)) (node (lf 811059) (lf 104458973855752) (lf 811059) (lf 811059))) (node (node (lf 7748434236364146507923) (lf 981884780365135883) (lf 891806190077001770) (lf 7748434236364146507923)) (node (lf 12953526455) (lf 8412580088802280210486) (lf 12953526455) (lf 12953526455)) (node (lf 65426780905495) (lf 1071939182941552662) (lf 65426780905495) (lf 65426780905495)) (node (lf 3318163) (lf 7010501415318493364236) (lf 3318163) (lf 3318163))) (node (node (lf 4228112411) (lf 1008922873824018516) (lf 8560262138778398425162) (lf 4228112411)) (node (lf 106115691389089) (lf 8634058113476532584506) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332690001999) (lf 1103492972131467326) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211569) (lf 8191093040436098662420) (lf 3211569) (lf 3211569))) (node (node (lf 88859811120685952352403462) (lf 105565330604086) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 113263121064070) (lf 9150611991234194735176) (lf 113263121064070) (lf 113263121064070)) (node (lf 61029942616135) (lf 747682203089190920) (lf 61029942616135) (lf 61029942616135)) (node (lf 3359067) (lf 6125039693076896153626) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p39425 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28c94181148f8b028c391872710b6212c38687c5261f01ac00483f288c3020c230530d80ca09ec060530b883a1272951d2a303454c1e0bf8077260d4bc602d92f0a6130b4c934530781d20b4c94f530580720222981c6070ca54c0617e812d05e91cae051872b25ff202c41c8652a5fb09ec33452fb84f219a297cd2a10ed94bd623b805b073e4bd297bc05b25eb10441fa5237814648dc39152f3a5e6028a930d26101454bce39392a100d94bc6004806a8e5b1cb405152ef80b60452976c629089d08061658200a35b166c8d647c1a46e1f02975d2a10fb91bde02d86f6a5d31c8c051525da4ba07e2420c86310821a0a973c59509454b9602d803d00d14b8e14f838ea5c34a843c052df8e7e01c296ec0cd04ce49a2945c36f052949fe2cd84a2a4d3016c93f880b0eca07dc008800724d149fe02d87150e6e4a2a0fed27f03f91e9e41b87a6a5b708b4152526f802e028c93786f28edf202c3b75273810249ca3e5c7ad0f951c6638c80a2a5b3013c12692d78386078a96ac725014546b605184a3235a1c8a969c27f0cc94b4695e8376a59f036c15252cd853e0972965d2a10e394b26074811284230c3410852c78ac612bc2be8540a4a7019492952c580f20842961c1010a0a04f23cdc8630f351c863f087ad0e414b0606d825305494a3e03e80db04a64a3a95fc1af0b754af642887b2a577202c37e52b98d724ade36a884f10c62182383c7070fd9494e13d9252a56b47a42d1480190c620023ccc6490ccd1c2e385879890a3214c42852b38e56028a3f3c8630fcd4ac615582c4a55f0aac16152ad8b7e4aae30891a2a553036493d5255815202bc92a529d85564a72953c0a324de1daa3b4c85b0ed14a964258760a5471d44950c84b0e214a5602f9294a53f0174051928302354a76161921f06214a6e4368798a5330b0c94bd23d0d714a5601d80688e37217438d5259a4b20a428d3c6830daa469c41f52638d06498c40c528f809e0242940c85d0ed549fe94087608ebf017c94747198e46216c38c4703819208e414846ff8f96028c381872c8de31d7c3b286f10dfe1c343e4927ea5271c9c05146f781461c8c39386f10dee1c343e2927fa4fe01b2948c84b0f894a3e0dd81f8a51b03a437d528b80d2001408952898e361dfe42e877ea50f4a0c05146fb8df6028a942c84b0e654a0e399928190961c9a37dc6fb0e511e0e37f8782a4ff00241fa527d809e078a93dc07d24a91cbe42d872ea4f3017401e80cd24af01a439fc0a324ae1c3239ac8370e7d1bee37d873502254996932875ea4ef05f4089527590b61d7a39dc85d0e7549ce0e1822aa4e3216c3e0526f90ba1c92930d2610e55055e03f8156a4db02a4152526b8e6a20dc3b15269822601a4933c72f24cb216c386526390da20fa0f6c08103d9471604191c4a4c307dc92fc6ff0ec920be431882ea4bb1d9405186ff0e5507b6141822883cb079400f81eca4b706ec0fb525981461df492bc85b0e4549560268090a4a70704100525180ce0e8c1fe524f804200cc0f1485f90be1b520acc07f02b11e5e34f83d10af21392384c7090f2d487e90f8798a49b072c0e68698a4971abc924c527248f1a6c18286c48e0f1c1c42b52458d3e1b72921c6a30c2a1ada920c14702d548fe080813ca41f483c3cc523d909e1e2643187888e0b214438287b306e148ee3349239851a0dc291bc6f10fb2127a91ac6a907de1402919c6b124631a6c18186c4a45f1ac434d83010d8948b63da8372a457472401a52298fd21342385c70b0f5e0dca3c9c86d0f25489e297920aa44b187c33252238fce218c407522183420dca3c5c78b06e61c143d9521f90da1e1a90ec2c523971b548e5878aa43715cc36e484390861a0a90cc7470fd3214c3f447ff8ffe21b43a152178d5e1ba290ac805102a1e82909c7e5242321b43ff520f90da2132906c0dd0549482e34d861f0d8148262a092078d06200c4298842a40b14043f287f190da1fc2901c32906560aec1135201a3ee1a628ffc74723fb214c3c551fb871e47e6151829b018147de01780310ba547d60e88285044d47ce1418224a3e30a0411351ef8af20f6c23544b5895612d48f6c3c1002e1eec42d86eea3d715cc22d846aa3d3214442988108beb1a742fa51e78a12479625484cea3c707140e1832ca3c312448de51df86a20ca28eec08309160eac230441388263a842078e948827474c75284131d25476e199832ca3b302a40568592a3af12440cc8592a3ab0cd436e51d3884a103474c43fb80ce0fea000c009000a000423c840d09ea0fcc08a87c723a320dc39a51cf8bd6473636a881d2397214c43251c9838a071c34c51c780ce122c1fd51c5891a11828e1c6650cda09fc8e0c495018146fe2bb846ea37b063c2c951bb88ee1282404c85b101146e62bb8472a36f029c05a81b2a36b2aac1998b4e8d8f1a6c36351b38d361abc36251b1817606ca8d7c49d0f8246b642d87d8a3571b541b8886110c61ec28d4c6d50ffe469e436885ea34b0a1411451a38d7217948d0c84f1037218c40d519f8aee1b728cec5630a81466e07e8154a3331a9c35d5197897612f401a51958d76464e33a82c2a3231b34158833b061d463e0e48281041146362b186cb0afa12bc29f4b97a31a143c2888b96a31b2e5428c8baaa317462c58285191641462e28785111611) (ReplayFast.packedGroup 6 0x214435d53c18b8218ba9dfc4ab0a894ef602f87c92522497c9ddd293001a07e29dcc07d01b203029dbc01d03c54ed636d846aa76715cc2ae53b1874610cc1fd47e38c1620ac3f153af861a0d229d6c461074a46e29d5c05303d14ea634e81e8a74f00fc20593a587ea4e8e988806aa74301fc2c5858701824e7e0118154a73b064407a8152a737154c8cd53998a5616e29cbc699239200d42e581eaa72b060c1698112a72703bc9c8c18902a50116065804501114e3e0a9815701fa155a9c6c70d00d51d963b281f8a71701dc02f827302fe49828bec03d00d51e062e88780a2df14cc2c9516da2de11ec242916ca2df45f423c916ea71300c420043af8d661b9a1d6c3af075a1a62399c07904de0c3439953878aee11aa9c2d26503f14b2616992c924d607da9c1d339061d0e1e1c386dca7031974373537f84fa03741c082a4a6fb06dc972937ba4ca07da9bcc47b0fa14dde031819701814dd61c186dca6e7109c9b8c06b0e2e1f84251536f8b9217d29b6c19704fa0df4171836aa6d7195c31f53698ac621129b3c27f05494c860319320a6cb1dbc38f8842a6c711f43e8536183360daa9afc2550db90d3e1a780c0a383066c8e047638372084c3b181dca6bb1964060535b81da04929acc3a707c54d5e2488400a3830a2c8e0535589220ffa9a9c5c90c814d461d1934f89220fea9a6c2ab061d4d2e2bc84e6a69300cc0f4534785861e243d88370a68b10d41fd534384ae1b729a0d29b10bd4cfe2138070a67b1a6c36e533b89f6046a99cc7a30d054c16982836aa66f0e8c2005335804a078a999c5790db94cc6950806aa65f124c992c3a307f54c2e067842710d94c1e3808786a60b0a2c37352f7892603020e3c1e3038e1902977c3a3086a0f8a976c04f01b2095c04852e98be60f8a96ec5010fef1fdc41f529d884e4a2e2cf84a4a4ff0e8c1f152798daa1edc1b943a98aee06ca1d3c3a9074e1a6292ec22d0121474e034919da4ce49da436c47d093d1d8e3ad876c85f7496c3b191d124ed0bce179869105f5080603282008e3301d438c44b580be49720fec05f03f912ce25984b48dff11fc37f46f180c21bc2435c17724f1084603c821090d30344985486788f649fa432c2692515218e03d92ec90bb09cc98344138c1e104a42dc1772649214e0bb92ee909705dc96e484988f24bda421c075260920f6366929c9077109c8e9406980b601a2037c05b00dd01ae02d806a80e3016c03846318d9218c2317c6c90c5d18b6364862c8c571b2431545478d96151a2a1c6cb0a8514fe365853e83ef017c0fb408980ea0222109c0790425052603b814887eb01841fa444b80f6112a1f9c06107e50fe603083f887ef01841fb41fb80be07ea0ffc05f03fd07e602f81f88237017408d411580ba045208bc05d022d046602e811882270174089444980f61122226c07b0899085603c8214889f01ec227430f8d9a0c3a2a2c6cb0a891506365854090731b2c8ce43138d9a0c4a188c6cd062120de42988429053214c41447f590a61fd240ec8531039205643188488eeb218c3ba474590c61d1237ac84b0de91d6e425875a8fa3216c97446ef90b61bba3dcc85b0fa11ede3dc87b68f471ee43d147918f721e423bdc7b90ef51d363dc874c902720544094805902a20123fbc8150fed1fb640a87ec8f9f20543e7474b902a1d2a419c83d106520ae41e882a8f9b20f43e6481f907a207a380c86d0e0120b6436882c904b21b441247ad8f5a20ea3fec7ad0ff91f863d687e08f7f1eb43df480b901620e23aec80b0eb912de41b84b68ff720dc3fd4753906e1d4a379c85d0de51ef642e87bc8eb321743ac46d590d61b52430c8690da9212643086d4908f219c36a484590ca1b52341c8490d0520fe42386828fc721143414701907e1a0a25bc7e3096d005e38080168dfb1bf400b46f98df2005a37ac6f5002d1bce37980168ddf1bbc00b532d8506195c1a8822aa4b7017c92d527781d2017493b52c78d964b1a8fac08123e947c604091f0a3e702048f945f78d3a17da104c06504110816032820484070194101420780ca081a115c081045508960408224844f02041134229810208a2360c69b0d81139e34f84e6824b018c092409180fa02422fdc69d0bf517e634e85f889db1a7c27644e98d3e13a2272c69f09c913ae34f84ea8d871a6c36146c58d361b128cdc07f2335055603f815482a701fc0a943fd80ce0ff21ffc06707fd471e1d591c6a31f01948c747818b9e00d23bcc83d0ef11c46388884b0f024a2a94ac0cf25294cae19a82588eff09a4069836f051d1dae3bf876aa59305fc02f82d325914ca63ec84a08803019c20053278cae1bb23d4c80b0f514aee36d838a8ec31d8442587a48faf1eb43eb4765802e4aec3b2532581c6044a991c59f09394c860c580c0a34b047c07f4733a54e085229ec081234914e629e8539234d1ca62ca81a281471ca405147278a5616ea38cc7190111080602d80a300b61c9c42587330402044a98fc079253d4c7616986faa62349c438646ff80b601ec37f92f48e4b028c1cf93110e494c6e03e808308dd4bb61cf92ec83fb07f4051525b84da496a98cc7d909454c5e3e187d390ba1f4a391c08104f20302036c05b01461c8c42d870d00da001c92e531585420302989d28f08dd4c4642e87d308914c3e02d930ea507)) (q (ReplayFast.packedGroup 6 0x9727a4c51d09c93cce2f28ef3903e1e32465c8831f7a232a772c2a90589220e44188889dc315d498d4d0190164aca454d1fd255d228e7b1815d1d7122660ec91a291070c144608fff1a02220c44c8ef31ea922661bf9029028e228c2b8856f2996226445481391f0e14547b448bb851a19a2441cd011ffe0c1446080b100560824116808300fa006c040820d11760df4a518ee126a618fc0f3866311060c3477288af915e184445a4ee59e6608cc85d4883845a00ac00d81e70162082403e807f11063b541198f53202d3b5676a8edd05a63b92770c9131f9a3b84779c57929953b8603e807f1e923bca45dc20d1a0200ac1168083003602048268ee12022079c9a988baa09b08348028fcd8ae64192680cfff003600ac680838906fe3f348148ee120224ea48265029816200ac104808100fe3efc80f902905a6220a7c3c07d01023e1c0b08f12a09b0e1436e4fcd870a0dfc1c480b100560824116808300fa006c04081e311063f34186904d26a6531c85154e5a3964aba7e6c22d003600ac0f180811f9a531ca71c69d0db9413610688baa027213c3c492ae9a03340403e808100fe0e0c82694e320263b8603e807f046608bc77054e386f2051ca7194e51ea941361bc8383045a006c01581e32022051c82694e329cb0c3477950a39dfe08c485154e3a9964b3445154c783b222ba84bc20d268142462e085e49ecb020c03f85870ab53d560408f55212205740b08f64a1233d5403e80811d7a056c777504d80fa020477d815d20993406041807f0dba1a24a63855d114601f403f8147194a32fc0b28d009f9b425c7e682d32121538625584d0a59b020c03f85712599537e26894dd858a536e3c887eea0273b7c11c9024a02301f4040807f1db640441189012a59b12e42ae500f803600ac0f14fbda59a53627ddc07d0102097a7a9d00f05a63ef27a4cf5305a63d247dd81651da93ffe057802902493d4e03e807f1ffe3d4c0b28edca6831b349a08312a9b30cd403e801b010200ac8ea93a904bd535e322820d062618b4a6ac8330f3d534e423881f0bc53d5603e808100fe3b7c80081651ea9534612f94cd803600ac0f454b1a7e218b2966c6db00fa02049665065828e26f2818c6cd10294016041808126d53d6636694b09e4b3c948184ef380fa01fc7798f589f1f1a9ca664f6980fa02041868f1b02c23e3a779d0651ed205847794f599eb24012a67c39f28c9533616c87098d761c2442c54cb8052006c08654c5810602043228647298a244aa64c2ab2439531e014801b0d3e0432965c03900d64b2c42154c5a6a62432a61c70709a13bae0b2815b1dd548a69148844a98350cc26754bf8cae19a27accf5902ca3b92832c15b02ba3b0a792cf2502ba4192a5ec2812977072410154b98846177c51f54b7a4ce044aa5ac27b294d52ce338867d0a0108f63c48815047a0b22a58c645041a217ca57d29b061d52b60e781d10d3152ae8c6850f0afa200440785a2a95301e413292b2a94f070410154a580be06dc377534587464d12a51c0dd07120a92a50c483073e181c1fc549f81d24a0aa4ec07b09021f42a4dc273030e4a4aa4cc5990b3e3a8a8b4c0cf01a2429283dd1690b2e167c83d5169a2d2166c83c549783260c8c0a9549581ba524e0c680c0a9230374a47c18f0181523624983fea91709e431d8226a91309e4122948783860892a42d069220e447ca41c18d04fa0e041b551958f621ecc3c48851232952068d086b8a8ff17042f4547da8da030403f832ca8f74adc8cc53a3a7460fcaa3cc0d91d9551de13e836aa8eb09f41525473a5d6127aa38c81310c151be3148650a8db020414180c0a8d70a1c104546981c603a475a54678b5a06caa32c6f30e1d4a0e02e9282a5f34be49625463846251860dd92c4a8bf17cc0f4545d80ae00d2a2dc29d066a1dae046825c851f0994147876b258951660c880f502494a1e0bb92870231515e0c9832305060daaa2ac32323e5514e2b485a1101e20443f3885109ae134420486730d6d51468fe87b2a89f0d2c15a8326a89b16fc2f2544b8952141c2685449904a2062a23c57509c9511635886190d85510e0778152a8831a4c2fa543f89721e5aa1ec4b909c950ee28f942ea873207441854378d821a342fb543585521e4416154338fda2182a18c5630b4550be2b884b909cd50b632193d4a85712e427554298c3617d2a13c4b907b613aaa12c5190d75508e06e85b3031e470a317c847106618ba3b9c82d0ee550862de941f87b617e2a0ec79d23fa4ac2a0dc21d23b5506628285b2a81b142ca0684d0a82f172431d54158ae6116c2ab54138e962182a08c5cd0069503e3248664a81b1fb442b86baa8174efc2559409a452200aa03c84f0d7550162e685cb0069500e25c8556a62b0a6498a540186661b729dfc565277d4ffe32f80c0a7fb4af41b953fb8a4216ca9fcc19f0b6d4fde083816ea7eb0c6436e53f38a164f429f8c833108d4fbe19c8372a7db4a6c3a153eb843a18f29f4c5c90bed4f9e366885f05564a6c18953e5a56e1ada9f1c21d064d4f861a893dca7bf0a7c33453dd8cae1ba29edc2ab06254f66291920aa7af070c11353d580f601e49e053d390a220c29e8d2b70d754f3e0cf838ea79b213c3a293cb8ad601dc03a93c9834205b29e3d2c72786200a9e2c6bb109e1f9c08384d0a787) (q (ReplayFast.packedGroup 6 0xcd404881531b6e0584701551d80c6546e8db813aaa2b01d403d8db708ca39baa84c87525053fd613a82671cf2198c72e481190223fd4a8e86bf2a36149c2018067004e0064a8495151cd954262018027003210442029508aa4b5444736552380ce39b42078e76aa4315a42d153a5802a001c9d24dfb80ce018c6fd840f1be5547e0338e29081e387aa8ec8112a363abc05c80b51fea164ca7d83030a4e1414a8e8403116e15cc013801923d6116c1f1935308de172496c85f6aa3b1b2444a889b10fe12a415488b10b8a1fda0e3c2a90c8a071aa8dcff50a5e2242a8cc03f00d60f0c3de870eaa2f12a491a55158822107430c83e3224d544e0838958aa1354247354dd780ce375c208841d1f39375e0338dd9080a375aa88c411083a449aa86c2d3121d45ee35883010d853abe0338eaf22f610a474b54fb8d5e1b0a757c411081e3aba8bbc0671d5210448bb4ff5a9f6204403391b30d5e0c0c360889b10fe1864a8694ff1fea3a52a86c0d111362294437806700ca018c02c8019004a07a4a8694ff1122125c2088ff3022222c4872950fa5ca1c340fa87d0aa1b019c85f841100ce541c448550b860a46ca9a3c2a9268d542630c83e2a74f0e5c9d355078c3e11027ecc06700ca10342138e4290232044a7d8fd8aa0b54144b0850913355416283851312b553fe357920aa9fb4c1c16154fb8d5e2294a7f850d11353f66a7d83031fb22044a7e55039de60b0aa80c1a1210153f603290eb10fe3fec458518580ce3ab43038e94a2e74b841484ffb80ce018c7fb917105a6181c8ab86e523093f664088fd923013fd644883ef11613f66408889b29fa019c03191731fea1054448806300ce3fd40328fd90c3e3fec30188b0a2e7019c44d84f522e553fe9058890a9fb019c0318ea91bf213d474b54fb902246ca08dc1ff24d6046aa7cc5610db953de1a88331071d53d62c986eaa9e7536c95854f180ca018c1b082b505f92046293852f0a0a229444d8891112a15a425485a110221fd491a88b0a9df006401281e88fef1aa43fb9234a9db0194031835705e54c3e38987c708224c3a378c6f103f153ae349869703a553a61998328a9cf0e5c20383f2a9bf06dca63c27503f1531699887dca8e3124c1fd544f81ba0e040d985af027d4e1635986e8a68314ec0a451a980f201dc72c83231c1543e60c38277069142ee02e81852565428e06c8090a12f0ecc34c506584da07fa826c0f902491dc610987710f5a193a680cd010c9d40a61f080530bf1405e9fe86bca0231fa43d94fff836216da7eec8471f9b20cc3154fc1a75a46fa7c3c331289d3d9e03181af02793d2e7bc8f7d09ea3d2a7abc065040600ac0604ee1909e206c2f149e58ace1b2c15881472411277619886dc93af1a8c35b45238a461e5a4e8c3bd138f17042f149c18ce619d4a6f49a58d660d5c3754995831a51b24c7c45b08e10f662e2862a87930f241ec8034922f1484a174907a18e434c31490dc92033ef404348e3a70a01aa444c5190ad64f42043c8891226021c041807d110715e423741c78d5617148d34087810e220c4ca89d70ad2238c0e3808300fa11bc2b989c1028e263c80289e491eb09b43e848838d5e220c362852711e923ee1cf926e91eb220c47a86c3010601f4016801b0c320f8c23648f58c3e1b0a463c2bf0d31071e36688c7298a071c483891712024b3447a856910c21fb447d810728952666a3885a2922f051c4838563118e531436688fb23524b1a0e3c087122e220c4cc8147038e231a4ccc883010601fc480856f0aba1a3c11bc52d0d89021e0438237120e244e2bb931a838f020c03e801b010201fc8138ee3041a08cc48981c7202908de7ff888310fa021c4cc92cd046e3b844d84237816201f4040802b00fe159c0a382b10d9a409c7718fc1046e1b543d1831105a608248104999a63621f404385770ac20ac435386cd010602044c08573136212ac0a3898f13a24d4c32089c70b7a191c8d3498f8562191484b497d907e25de3f684ce86831fb441f408790fa1b342b58f57010e531447a885f259a48444808147258e23ea043cf570ad621f436688831ffe021c3238815109e0d048cc850f12ed0d067ff888310fa3d5c2b586cd010e191c40a884f0daa1e8c15892cd06820c440a391990a1e26622d2c593264d0d0619c92cd1ffe220c43e8f570682165405980af010602042c986eb0d1a19021a0c56b0d9a021c323885f24220ac4353859506824b342d289bd20ca4b1c4d245a58d9a191c42f882d056202cc057820d0b823d6431683390c920d0e2c986ec86831b34323885f010601fc4c7820d0b824d043808147094e4ecc4be40878d4e15ac366808300fa01cc040807f13ba218440a8813109e1aec2878087134a4d4c4d04087856215ac1068f59204e3f7478890f906860d04043815d293e11dc24085a493bb020c03e80810c8a27749a9898f0af20f6c2384f5790fa220c7ab49dda00a27727abc56b0a2a3d5c3f684c50d9a01f4014801b020e043426886730d763b0411ec23d109d3d9632483390dd13d5e366885710c24664a6248d59ece3d5c0ae8ec091a715bc7b248cb909e1e249584883860a230444188cb1f7a231c98d82b10d4e23542bc88d291ab3e1c28588d49f0f041c7b4c2c50f22216435d4f5580fa006c040802b03d2097a7a9c07d0102) (ReplayFast.packedGroup 6 0x32443728dd489a7278c4c489a309f213fc26987070d6d457e168859d93360fbc4e442d18b2a07cc2ce82d11bb941163e3929123a24a4c005811485a31654168440988123a1a3e7c5c10c861792168c59d05a1169e3e7885685a307cc40885a705a23a822d3c1f3026e39c22cec59d0b4e04dc82245a78b4e183c0f9915f082a497435e885710264c762b585a0a5d316fc2f1526184e64c2292ec811117945de2f993aaa2bf204416881f322ed169e2ce904503e6169c8af8137085645de0339170a2bf20441688067026e45e22d3c415208a167409b841703e6460a2cec1f30b3a169c20b8fb49f371e2416445a78b3a20440338fab1162185445e459d83e6019c7d2904503e6102c20a8f9f0b3a0f6c2d394ef1ef5169e0328f8500c63d3c30788111f363e4c43788bd0d7a198c42b8fb71026121c13a886b0b4d3e6e7d88fb300ca3e1413380cf036e018c7a781391ede05dc97293090e1a3e6c93a86e503f2181c7db459d882a20442ce50f7804e006434f869d07c63332841c03924ad41160f98f97208a04d40f9913f10220b42822c0630282100c408853109c2019c0f99009a2623cee20591289b73009c00c92e88b3b22f4a29889489b3008c00c810c83e7100c4088067047a07cc73684272a2244cc26c8f9509c214c226cc1f300ce08f47369511085244d40318fe700ca434424c80b50202038c26c870d0e1e1c54397871b0f064e5488f859d1e4e36e4a27813a9b73019c03290d1014e006488382671b274974148459d80ce39b408080b500c60094421816502c208b4834903328aa513c87b8231220d13660338e6d226e4b9485783798be653ba0f9c4031022126411e81f306f216742988139017202d40338d931bae3ea47b684d909be36e42c94ee98be6094c0f34db98d3e019c6dc8ec702ba3d742aa846e9b7302d405380230032024423293b32802054a6c9c4031022126411e81f306f216742988139083a02d403380231b26420c8af84d909be059479d815b208a11942ab81549b2707cc2018811093208f41bc859d0a621a7c09c80b9016a164c2b886dd097215c427580a70032364c2328091066636e26c9c06708de15544aac9552012058477b495582ca056c774459d883a10a42138403017202d4033806500c6009c00c917722f245747f990e51f4e04f42c980e3285e0f8c2f990bf25ca1c34397939522a60dfc8db4379826607cc20e8429084e08f424b84991022019c032806300b204dc7f990e5210216746c9895510ea32448a98379034225126c9c0b9016a07cc213813722ee164c11e80670ae6364436e495580ce04dc6c980631fe6457408092610fe6213c35e931d058a1e3c3c887ed0daa479c4c883db13be06843238955066a237a98ec6810cea1402930c17702021e2416482c525ca0aa415794b6a30b1cbc0894eaf88d24d7a74dc86f0fa1393622d863a9bf709541524c9185a609cc94341f3902207cc168c5190a1a269a0f9c23d00ce3a5c6fd80651c8632440318df3092e12642018811017202d402c8e95026e04e46ec8e1f01c605dc75785310b2614cc25c857109d6393437d929325aa1cb416882d30fa61eb473e86e51d36194432985c503e61fdc25886f50892010474884651b79393603280671c9a390a757c06700c637cc0bb80e300ca390c9418e4d84ea09cc74d86e51cf937ee033807b00ee3a4470385551c2921e64088530847b10442078497093208f47578e77081e01942088e4d1bf6103475581370272378ca8f80e302ee21e47418e8b8dca199243cc05905a609cc37d950907de21e211ec4050822103440880b9016a08f47448e6b1d1646142c984b90ae204dc2755185880a10442068e89080614c263bc39f089108f62018811047a14c463b4e5b82fa527a70ac0b5273d383e086813a9b7302d40118153276531de0138019080608f41f185f30822103c2068497093220448bb8e3700ca39240318df718ee1b948c2898910f2278c39586bd02ee215c409952098ef019472481b700c637dc02c8e8103060b4c139886f24c108f6208840d092e126440880b9016e02d40328063004a1a7c11e91771bee39247398593285e15c436e8db918ee53c4a218e0d00ee05f439586570dca08ac7408e5b10ba0c341f789328e57019472480591d5a461413a872a98ef019472480631bee04cc7128c771d020de41834c7785a631dc1f7890e9b73019472480631bee1acc36f86e3230a54347404c7780b20b4c1398871250d08f6a8e8411092e126411e4919909e23363c482c2847b183c27084df2a521a7c36e80b5014e06cc26c84e10a0a2044032806300b2008c11e822d0666054c4668dab04aa093c23293b31232384c6f48e151bfa385c03c826d02fa496248cc0b9016a056c2c98e0e919b37340d089551232232e46586bc847b029c00c8091016a0194031805900460cdc11e8dab06320c740aa88cd1b6236a46d98dad1b72038c03c826f02ee4c72466c06500c6016403a804102ca389c7098de91c2a386c2aa80e304de06ec0c188fb1c4108f62b58dcd18ee369c0d08955119a08f435e55298d3e1b7405a80a7004600644ee8385066a02440a98dcb9b5637346d3815d1b9536ae6d58dad02c237f26d5c16502b636aaa93c1d90c8e17aaa8ec40508221a7c05a80a70046006473584e109be374ca8e89dd0dba)))) (q (q (ReplayFast.packedGroup 6 0x54b404849ad8bea169e34984ea8707019c7498e6d00c637cc1c18e950272387c8ae806700c637cc1c18e9505a2040420180b9016a3a5c40881f30b2614c44e984b90ae21a9427583b71ba210be35b85a7085d0e0e279850d0a2220444e942d187060b4403389ad1f5239b24d6c2d1070626b26f1c0671bbb387471184051c3d37260338dc91d0a3a4c20d8e989b93102474684051d4926b64d68dc89bb710147234dbb9b7e10146dd4dd99cbe1014732475384ce1d4a6ebc0631be210146fa4409881e10226e4cdd71bb91d4e1368e508707372420e87530706019c89881371f49374e169884a9b9f08e40444dc980ce0b443a99127070604dc7ce475388220b44033900907060b442058411026e3e7a168c753070604dc16843ed80ca391c06a8e1285a337246e982d100c60fb427d8f4e87db37241688dd3090a1d4c20194ef070601940318ddd082e3ed47a78f85030a0fb4765846908ca3ebc6e68f9300f601647d84dcd816e029c9ba935f05490fb620194ef007203141f68f931b9a4dd40328f85016e029c02c82a50cc608b47db82750e31373605a80230ae604e40aa8f6f02ba3d821f6c0c5007201947c280590032009413383ed0e323dec11685f303cd37266e984110ea6103c1c182d1090a37646f18dcf00c637240c280590272373406a84a10fb252743e88ddb00ea11946d34dd987061d4c6e9841105a2166c09c8dcc9ba71d4c1c182d100ce374c7d28dd90b3604e47b64dd980ce37642148fab1f06018c7a6818508f6034402c8f9528a53e5e3f084a09f2306dc0fb4f8380ca019c7c1826704ea3e443318fac9f2b019c03a807b1d8e11947d14dd38ea626b609b83828ea70e0c033875309c221de6e98f9508223e5a3a9c38305a2100c032806300b221dc24287531f2e39c47f490d5082e061427d91431b7204d4859906d007a0334034870d24e21cbc08c88530016004ca8783f88ea70b4443b8753070615ec2088dd3026a38642cd85b700c654c46f7487780ce13647ca475387060b4403385770ae6118c70a88770ea63e54898912f206614ec09a89ad0b3641a243bc5731c2a118c2bb8e711ba639bc701853b026a26b42cd8e188ea700641c184df004610440868f968e0f1a9435d438387060b442bd80672a5e1c1c3a9813310ee52647f99171210245762cd88a49fe7100c03380632a0a1084213915b1fe2138c279897290ef15ec3a98133080621dca828415081a13c4203897309c63a1a43bc0632a0254ca3a9c1330b710e0e168857b070654bc383875310ee3fcc2d981332a653fce43b857b081a13c42d9899b026654fa43bc0670af6018c7498e951be6165c27985b313351d4ea97806700c654f43a984271fe213cc44d475380ce16ac6ea857b00c600948b891171fe6107423d826722ba45dc3a985b3026642042cd887710d554f6031953caa3b1ae491e82c49f63033c13387d125061c3400280689f4f325c36e438387061c1e03387071f623e9c2138fa49f6310542088fb08e0f019c3838dd887070b442bd951d2a5e16cc0998383293254cc278840d133654fe2cc8e228707018c1c1953d882a54062088ff709f6226a1c1c38300ce226c44588a50a1a5402a97c0672a5e54f420a913f882244faa9ed1332a77109c898515f80ce134c209915f081a3a92a8ec40300ce1b74a77951d2a6a1044205841522c554d66c7841d1b09134e20a84d2aa67018c7128ea11bee166ca98c4fb133552662bd806700c6387c74a94991be613cc4cd515f80ce104c75544d38822105c8c142d185a215dca9a9533082a104426982d122be54c489f5539837612d22f5c64703b20b2477985eaaa6f53bc6c4553389a60b448af953500ce54dc2139533226154de033953322651d7e136875eaa6b457c16884d32a5e54ce2bb9531826616eaa97c0671cda39cc2068e70aa5b381ca95c33302a50fb613381b704721c6404483ed0e3a54a695281f8aa3b019c64b8c8f080e3232a86c6af0d8138e6032826704ca38e2a78d2971dc953be01380190d3e1a741f154e182ee11e402c94538fa24ca2a27c6b329e14eaea598608a73f1594a70515f85a2134c29084d8a1ef41b420890689fb341d420890769f5339ac2028e709f1b10448b14f899d2a37968ae841d22e10b4616888a49bc319d41624ddf8f123b926eac06700ca43947ec90e28ea742fc21390bc8b5716ac213842922f116ae8b8842b22e9134e16888a509a6019c6ec8fa508523eac2138fa701a2375c6678fa900c63d340328f8305a2100c0538027003216bc2d58f6d02ee14846dc83e31ef21b742ea803d036e4b9438787130eb21d4c0ee81a3045a0db419b80911d8e05741198f5d063a3e226e8c6151391134e2698411082e3ed416888a50806134c20590f7082a104416880a700ca018c01380191f663d3c7c28f9f1f6216bc2d58f6f019a05dc2908db907c63dec36e85d5007a06dc972870f0e261d643a981dd034608b41b68091066e3b2c0ae82331ec20c747c64dcf80ca373c13a82671bca198c6e841bf837e06f438049e38e022132269cdd309a6373409c87079bbe10346ee44d380ca373c6f080631b92067c09e850522be14b42908ddd081e10143838de50c0e134a383c063033e04f46ee852101aa101420784790a5a14146e4870707de134a383c0651b9e018c6e4805910ea) (q (ReplayFast.packedGroup 6 0x8f474d89031baa0bca74dce7500c637bc0328e3d05a637547344de59caa0ea41a48e712a5e0b440318def01c6019471e93951cd21cfc73a85af047a37563728e790c0e27221d4c3a9019e0d24208910b075203141a48411014e019c00c90091ae63ca423486dd04aa02421d4c349082e104403383a92012450c972837921650ea61a484170822450c386872f06921044168806307523954a978fe901c637546f285af0e7e45026f2c2d10692104420194ef016a008c23184651e5205848db8d09206d375616883490822018c7f480e300ca4354a97870f0e1a00ec2018059227601ec1cf94a5070a42cc87d8db909be1ea42374d9380c604fa39fc18509f604521d4c34908161044894434980ce0d241d4873f2a2244c239fc34900ce0ea439f9137085244c2684c9dd02a51cfe03383a906920064012913101a21cfc38692e528be42ba39fc3a906920b4403180671fce038c39f8d09226203446c985af226a061423d8dd5067216c46b7819f014e0064397811305963794a4286dd1c3a0ccc819809102c23c9a6f2c06700ca434402c82671d35364e1a483a900ce0b440318fe72262034403290d100b2364c89a818508f637948838267252a3a6c3864de587520d24168806300ce3f9c071873f226203446c99135030a11ec6ea80b5014e0e040d94dd580c6019c7f3806521a20164179911f04e60b4c43886fa9b27019c1d491310af607cc4524d0985a2018c1d48101027d0ea639f834905a2019c1d48ef71a12445c21391149a133bdc6c982d10692033c6f28dd504ce4a5438a87831a11379603385ab019e00ec0338dd5252a1c34387872f0e360de46f28f37084e3ce26f2c067004a02240b08dcf045a08c46f2901928aa426277bc1390e7d379603380631fa242e407193949b271cfc1a48067027237921d4c40300ce364c1d44e919d22107421191749d23456c21491609bcb3794213842122b50ea67488389020202e405b80b5014e009c1d48ef70dba198ca51846f048e06cc09c8107112a245c27384610d2618f277bc0671ded3a461c483a91d213bde09c85aa875302d405383a89d23019c2018dcd1b2753bca9a473f86920b44033873f20d2364c8308e9100ce346c6e6846920ea107483f4e9180ce3bdc06280631f92019482b89551d2241cc7a6c18324c13a4601180b502a60c2405b80a700ce0df4a4b905d25b601940339057037609b406293652589364e168806700c61cfc7e480e300ca415c1a480b500464a54133870d0ed21cbc9ca90731b263bdc4aa949702a6417418494629b270b441a4873f00ce019482b92950e2a1e0c13380cf1a13029c00c8d92937f16544df473f86920b4406680b5014e019c0328063004600640b2815b0e7e438c7f88f37208605dc0488153045a0c24684928f049242f487f92e5036e09b497c4d09804602d40a9830900c6019c7f8806521c64454684929526121c348a88769292e518487f4e6188d21b7239fc2d1016a008c1a4841d0e7e05540b28e6100ce3a44659921a9d2b15cc2374e919cc20d2474880b5004605542b9806708ca54d436e4e91816a008c0aa8573080611aca7786dc9a13019c011826704e609b4887949721e11cfe0ad80cd00ce019403180591a12255481190331f8640f40bb846908ca41046e6807b08ee40bc94a82670e7d39861a482d100ce029c032806300321b6c73085b71be2056c74a841d1d222554811903d012211941278257208240ac80c807b08ee3f0c136886a9d2b019c79b8dd120853a4670a8dd10aaa46fa730ce9105a23984033815b20853a460338dd11be23cdc730c9bf1149397e05b80b506320daa72ac2d10202018c09d4df182ca0b426e8c0b5014e008c00c952b012136f60338019004a4ea4698499780324cd21c1c0b7014e4dd4152434980ce0b4473683830692387c0b289971b7926fe2cd81f2932f019c0318df302ee038c08a87370f06029c00c8091045a26fc4cb8e54937f019c0318df302ee038c08a87312502019472180b5004609b40dd92c50612054c0ad8e06932f029c00c8091045a01940338e430492398413380d305211ea60538019049a02421c2c07903761bca1a4c067069204e474a434980ce02d405383850a26132c28b8e850f520d242bb81b3060a274a3d4c06325850d260338c8f0dba019c0318df301c6019472180b50046397c08a87370f52265c70381531c3a0c2473e827305a60d224cbc06700c637cc00c80651c86029c03b81611b7a11940488e911d26093c12a84771cc21d4c06b949e870b019c08080b500460e144cb81551c0d265e0338101070a26fc6de8c8f014e00640488dd1132e051ca0089289ba3019c2348e9308323a124dfc0671c2a058470343858a0a50bc4b9438385a2019c0318df31cda02d4053802300320e0c6e88e9509e6144474b85770b7637c41c28e7d137e381c70a81530aaa0ccc04891be937f019c0318df301c6019472193950e624a0413980a7003205846de92ed0122093c719822d1caa06dc1084385870a019c05b80b51c3a381c7a6836b0b0e0c0c4df814712713d3603380a700320ccc04881611b79387605a80231c39397e03380631be602d4011818302fa39f47038e1d8632054a6f8c067191e467a6e8c2d100ce39b41c1813900ce387c64785770dba05946de80b5014e019c011801902b6) (ReplayFast.packedGroup 6 0x36fc23487a910f3373473247a9880611a40bb8e9d08fe01ec0328e4729de038c02c80d304ce1d546ed86fb09f60b2c1698e7f0f5216540d1815b06da1b7472f8e0a8f5320441ed85308e33100c395829329de0e0c11e813905a2118c232871910f2265c3d48dbb82ca388a3d4c2d108060a4ca7783830e5608f409c80cb0f520594a8f47a980824dd405b80b5014e008c35f86dd054a08b41998089060e054c38e82cb250a05943d4499787061cac11e81390692019402c8dbf1b5a36c423c840f01aa26fc0bb8dc50cc6514c13a8dc690f34dd405b80a700f201d46d986dd048e0a9238cc86f052611943958383047a04e41a482d1016a008c43c8e231c2e36b423c951f01ae1c640c2817d1c4e21cc6fe471980820194709826700b21c6411c83791c2121e614984650e560e0c11e813905a2038c1a480b500ca008c6f88dbf1b6236d423c82670eaa13ec6e18dab10e715540aa47a9a4ee37f23aac17701a64a0a1c2c1e30bf10b9634d853085270e0c1a482e5052601d403b8dbb1ba2382c2028e0485270b941a4838310f237246ec82670e5608f409c8de301a605dc16880e300b20fac1498e870eaa0e5c02483848eab01647438e59072e012437981b71c6a092c4cb42e586920e0c43c8dc91bb2099c395823d0272378c069817705a2038c02c82931d0e0e5c02482e50eaa0fac1c286f302ca39640db8dbb0f5238d23aac02500f221cc72c8669265a0e3a172c87904ce034c05b80b5004600941b6836f1cfe1d5403c807b00ee46a472c8e9d1c1608ac0ac836b0aaa195c17286e68eab3a1c024839702ee21e4071805907d60e143798e59036e38d40b292d91b750fae39883eb25a90a4e1a4838310f237246ec82670e5608f409c8de301a605dc16880e300b2008c2028479137e0a4c1b78e7b02b63814a4b8e5300f2514a149c26701a605dc02c802503461d443aa8ddb250a1e0c03c8077272a0a4c7298e051cf608b4a2a4def8596515a6edc7510e9e4a143e883eb87d604526e4c349070637243318ddb1d4e10147474ddb86920e0c43c8607116121e60328ddb1c810e0e1a482d100761cac11e81391caa21e472e80cd1cd20e0c03484110816019487080e3017202d4386872f0f721cfc42990ed07ce0fac232859321ce14cc2244383819a100c20584111bde016473a83831d3639bc6e691129d374b946e690a49cdf016473a8403081610446f7803b01c61c34397885307ce11946e69119214a01eca52438380b239d4201840b082237bc20b8e6f223a094c1c14e7582ee0334071929504ce1c34950872f24ea214c1f783eb277539be0bb80cd0806102c2088def01c601641bc8dcd22264a54133870d254221bc949872f07d6214a734c40b0822105c73481651e6a0de47a14e6981c60594066841100ca3c3478192e50e1a1cbc93a873f10a64e547a083ef1e5e537c3728f449cbb100c20584111bde105c01d80e300ce019402c8fd920b2422c7348ef900ea03141bc9051036e397497283e728c939a6734837920a139a60329059007601640db84651b9a421c831807b073e519494a4e5d836e01d406292e50e1a1cbc93a94a5022a0fa404f81f890f30b441a4823d0e56395420b8411081600ec09c80e30806019c032805910f23f6482c908b09be11a46dc8ef920a2118c03a80c525ca06dca67908690f30d2439582d101c6100c72e84df1cd21cfc43c4e69819a00ec8e8871300d139761a484170822102c395823d0806459c35f85790a613956290810712e60fbc4c44defa9de361a6f2c1071129375626186988e570b44071823d06920404201806500c61cac20a840b082254dc6ea915f21d6458c2bb813d1bca446c067929504ce1c34397927506f2430c9be81b703f21cfc7fd91809bcb02dc05a80231b9a1b74a518f3f0666054c0b090489bab0b441a4823d020202d405380631baa379427d89a7027a0c140d94de5a4ba37561a4872b0822105420b8dd509f613fc35b885710264c744524dd585a21cac1a4841708221054080806313361af409e8857033e204c2b585a88e570d24395890389ea226a395c2d10202018c395813c90e315dc2dd472b847a0d24168915f1d42101423c8e89120637542bb872b1bca37bc0c188711d0137be07180590df601d403d8dc108ca3a7a6f2cc970196035c6e08dcd1ccd21c66ea857702fa383470e8fa68e570d247508dd50aee08f416880e308f221c40328e49016e02d405382cb05a63a041b585b30dca4e8470680771bca05f43958e669bcb0d247508dd50aee08f416880e308f221c405b80a7054a0ccc7d3472b81ae1caa6eac23d06920b440718ea108f221c48db490380ca392413382751cce198c756487180ca392402c838906fe399c740826701ae0b4c0c186fb05fe21c21d4c68f0d2e0bf211ec34905a2018c00c8025075237bc0718e71080a11e4a918e6b047a061427d89031cba375402080471b6e3ba47184dd59baa0ea420182d100c637bc071952f1ce20d2423c84051cd608f40c284fb120639746f287311caa548c0328e3d00b239a46dc8e31036e1bcc1cf8e6f08ca36dc0658ff5250539a60318def00ca38f405a80a70a4206cc1c082f31cd20b4c47b4dd587520d2473884052a2a39aa481c0631bde019471e826701ae542211ece5507520d24738952f00ca38f40318e750b5e))) (q (ReplayFast.packedGroup 6 0x1c8c72c4f85831203027c1d1fd1dc93dc63648e65108a18bc60d91fd0cfe3d3e08382c49e9301749434f458f460c4a317c6c90c5d3d0e8ff82c89e83041c79ac4d729b60b224acc10512b13cbe0838e7b2432135a73dc1a102d5397674e8e751cf63972786cc0b0a1a2f52781c2850ccd3bde08381a119813ba60e48281045539ee00f801d045602ec0a94e75815602a4115802f02a5397673d857308e63a742298e5d0d3a0f4c36e83351ce93b8635786ea9db303bc0864ead8a2614542838be69ceb020c73a939d0dda1bac35782850d6608ac298802f021a0c1c09f4e5d8106114c73a8e7b0ae611cc74e939d08ae0f8c72e8335048e3a9c3768285045600bc336810d087204f2753c18903653a762b983330646395273dc57308a6023473d4e9ba9aa18c2747c217029e030273dc24f1cbb020c73a8e559cba1b72690ce550b2e167c6904e758506525c0c980230181399636486431cc939be2688e698d020b12732c5c10c5d397e95b86bc9cbb1a143754e59850a19a2727c5051c9e165c2cf907b09963dc2727ce4f22ca166483b4e559a3e166c6d24e53860e35d2727c4cb1f6616647b74e4b8a1e4f42722c0d126e11cce0bf8732932f03444cb43798c220de2720c0d1261d38fe02f949a9c7709bc9d74e39832a4e82715c2732591389e24993888dff034437f4dc38d2a370a6dcc0dd1b71373e0218dce8813105c2044e2183024d024e8c64313a1263e2b9898e9c37063ca334e1784fa5252108c26f0421219e06a886690cb034c432486388fe218a70ac5751e91079e02b81e68ecb11dc3b24e13832a21ca1f5c0db07d53846321947e9c0b15a4a25485b80ba216a421c0c5108537fe19891de9bfb06549cd4dfb8c6a47d26ebcdfb00ea01e446d89c51bae273a6fdc8db03b227126fbc6070de137d603b807927b537c624a8285018137a624893b09bc71a44193424183b209026edc51d0b65376642886b89baf09043b993d49ba30ad417a4dcd86a21ba26e4c3572709371e13d82069b8b00bc00e81e89b870ca4197833323e936fe06d8dfa9b77081c14492fc9b730e240d94db1838208126d6c69705f136ae933806a9b534d6c0a1477f845e1dfa378d3a50de132463ee849e939306ec83249bf80a604324cdc57509cd134e2088e908827134c209483b89a63a9441d8eaa8b57041c5ea44d389a616aa4cbc427264525fe0db827303ed079e12285f30386079a43cc4b90ab121d60ca94428f53159c9204765873211223adc1c923e10f0e025841b0bbe0f0a1d7c3af06d51d462e784590c751cae01d80cf00d11c6638c8ba10a162f0238cc5070a1e2ea22cec21d04b10fb613d8202868b1b341a243eb84920fa6028809087cf01dc074817d24dd0de635185bf1dc21ae21a4c34912fe143c4b943498a2a142c4cd42d18552469a149c5bf0c221ae4427881b10821b3c2f1423d8c0e531a082c0630692041411e8293082a10447fb429380c637dc2068df4847b018c082823d06920a4c16881391bd10b46208806302723f2a149c379020a0d2416883e908220a4c03183ea85270f9c234829287cf100c20583e70db90fa6168810500c60fa40b28da887d304140318c7906f20d24730829286f308f409c8063020a0d2416883791bd2041403182d11be236a46e8815b1bcd0de609c86db0db2018c01d8411082e0a4c7fc83791fa63f2c06692e50e1a0fa47f18dcd07d7059476c43e9a4ea018c0328fd7036e099c0fc83e902ca3b646e88fc500ee0394a5243e780c653bc67743838e3a1d6c0ee429380c6375c20584111fdd07ce2bc84ea83e3159425584ce83471f9c40785a8820b1cac168823d02720e0c0828085034615cc70a8daa83471c64082808508dd04161a482d1047a1cac1c182930e320fac23c840329de04e4032810507da384c7228db1137e01ec23481a31b9a38ea0d1c0650272384c0bb80e30046068c94182691c7238fc0ad94971bfd068e23480650272384c27d8e4b034609a41358e3f0dca393a0d1c177080653bc071806500b2376c37d81a305960db41b7815b1c7e37fc72f86dc820b0b441a4823d0e560e0c149871907d6100ca77813901c601640f985210aee11bc0828e212a3e167403d839f1b7237341f78e111c2e011c0db82670ec9041620182930e5607cc1688349047a0e0c38c83eb0aee11bc2ca94ef020a07c403d80771c12374436e41f181aa5382082c34905a2038c3958505047a0e0c149871907d611e420781f30a5a14843a883e700b2026c3d4873910b607c400b810511291ea61a480d50b2a11e47cb475181aa05dc2ca805910ea269c08a928519224a0c3a8826703461d5638286bc8b3b100c23c94ef01c601647108dad2a3e01ec1cf84691b7237347088e17008e06dc06b8267002e4a0c3e58185030652847138e1b0dca38aa0f9c34905a208f4395838305261c641f58479080653bc09c80e30eaa38846d6807b08d216740f98499030a13ec94182671b9a385a2cec59d06911d561688349047a1cac1c182930e320fac4df899b07de0d24168823d0e560e0c149871907d626fc4e443eb880653bc09c802700321ea41f184df0a4236ec4cb8e9d1c4636fc1f580d310f10fae071887902ee0e7c23f807b017202d402c82670eaa0fac27d87d31d4645bc224499780ca391a3d4c1391b76100ca7781391c46) (q (ReplayFast.packedGroup 6 0x1b9c324876b00323b644a685b30a5625b44e6898313be3f444cf494da36e254c4e68983129a270a4e6c6c90b82190c7ee494d9dee25324a9d1b71316254c77b89cc8ed74c543b580c09f5301dc03a89bb131a3ea49df4edd80ee01d445994bd0c0e3b7283dc0a920f543fe90c8e04a1f7213c400918ca1e302b423050ed8c2a29ca873c2470cd1438691e86bca1732edc9108c50a14b168c8f486b6a10f06240d9907b82aa02b40188460a0ef2f147f88c42a0cb0e948325075866a4cf2839c831103a271a832c52709c9418628c85111879417619d8fa2a0b315e434f9400a0af04144b7493f820a24fa4b6c10512d9414629287969d1f054410c85791d1e00d404683dd08e53dce0838f72a0930ccc10b802727021bac230831f06ca0ec41d983a50d3251f436b808d08e5392e3528e4aa087040416243af86720b5a013c027075d40f61468376a05f4b4435d502b8a1e302a811c64327810ebe05c846084974c54334419d849606741d750198d9a53227c9c5771f250ebe7fd86ed050608ac0198461017a4f7c1d74ffb891e0a147fd501188c20ecc1d285f4a0130bfc17a4ffb845600cc2304ff78a16145c5f24ff58a2a142c61e4fe385524c1c7724fcb89561aec42788590fce20043db84d1277e056c1b94fad832203d40aa4fab8d7639be42787890fce39ba7cdd4db09a13dce8c692131c093cbe48c86bc9ccb1e2c7724dd99bb220c26f0c815108a213c8fe8de10d7130362df82d090773eac28a8fcb0d751ece0d08170833b092c2228c0d033a123c41d857708c619a433282450c1e393c3d94bcf8a1e14645e74b019f36213a3d9c28d04164e04376868d0d421acc19c85f90f662c047328f2f1ee631847e88c389ee73eb4254810703423ed47b98b3c9f5b2c8c7b8c1071fc52c067b88ffa8f673eb458083710f66214435c8fab18cd2c065df8bcd176212a45804e4f8d5e4e0241dc3331b51104e209883a9b5339749c0419d8496020c23080271c9e067498a83651b513f8e0d08f739dca51441bb4f719fea39945da8aff175a041c7728ff323190676727824b08c20ecc1d8819d0d3a19a47b886910dc253a20cec2190496118401081e903393dc634c831f0dd526561b28e54833b092c23080271c9e0ccc13084670106085c04680c106660984046819d132a39520cecf7106ca06727b8c333032e3952727c24b08c200c41d283b3076230342228145064a0c8c0aa81891fc6092412293ad1dc217e410584730dae1a647b98e4f1ff63994797cc1b182a309c0d094ab1815393e7b9803100420434350820b0dda198c7278e651e5e29aa727cf711c9e3fda7b9c031004204347b98a509f8b0ddc95e86b89ee71a843768663146629bc797ce4f020e06847978e7b1ec63dcc2ef8fc49ff72e9c7328ba29feb39945dd4fe3849611840188155031206441928021021a0e941d983b1181a08641998fe304c23fd434e85f50c321a643598fb69fa312a47e84f719ee23fe63218bba9fef041c732940b17693fd67f784609fe747f44014ff1834252aa7f7c02103d13f8e191833308ce39527e2c7470e86214490893bf189a316472786ba9f6f0c1c09d4fa98ffe4fda72ec6850db9303610c8333053e2dcc2308031181a19a49968da9a9d21a443754c0d864605540c4838e96e7123c3344b6189523ed25a1cda902810c3e9ed921f255d092e2b98e5d0ab2129c344868f0d263edc187857308a611148ea820b0dba1bac373824b06720a0c324822b004a3f147d48e6516e617dc30c8b611686285c9a6879f0f3620cc3d886310b8a488460e4b438d922d0c5d48ba505564d343528fe296c31b245b08c11181a0aac9a686a31fc7171499c4b738d922d9c5b98fe318453fa61f786089f532dac6078c290d9a0aac9a686a90f3a3eb441b85bf184a2dd630c85f6861f39745ba830e9d37070c2fc4b759f6e15cc2ac86930d1e1a242538453088a475410586dd0dd61b9c12583390506192411580251f8a2dd25c7c1071c092dd674d85f90bee0edc1e9860f0c322dd45c785070a1614245fc4b8f899e1fac3f287ed10664a6c42b8631269a19c42e286b7171d2dd65ba810709a92dd63f587e510664a6c318934d0b8a2dd274dce651fd22dcc7d486c917063f8c62e4b7396e631049a685c51d353fa63648bad16922f0c7f1c2ab269a171435493389faf0ef48f34fd38c3e19b2187ce5d1f6e15cc18785588347141c08381a10346381205bc0b700690c3e349868f0d12129c2b98453061e1bac141822b004a3f12294c5290b653f460838fb4861f15cc8ea820b0dba1bac1258339061e17e42fb8619076e29740838fb509aa2e443f282ab295d3f2e95e9220861f3f441878fa9170e318c7e58c5e861f310c5bb81070d9a0aac187879d0f4647f43f486d5058e178426a4fd1969a2ec45e28bc91f971b3415586a90b7e4e0a7e4c3d30bf13f162db81ad13293ede2b985590d1250027dac6a528193ece289850717c93ebe3c882c49f5b307c5d38c2d181e4884352850f27861eca580c515020e13443f787b70f2248847728b009f572f346258fa98342041c1b990111c093e9e3f78fa58f223b927d1d3fd23313e7e1ef8f9d83c217e274ec61b07a610fa72ece9d1cb93e5e8fe82c49f2b20dc4184f93835e16da74ec57308a63a7473a85b70312054c01780230456) (ReplayFast.packedGroup 6 0x16dc4aa8f6d03422b02294c3ef0c2a14442944773838e260c52885732682192488384450d92472c770933d06321564253930f05524e7432287731846171499653a18d5e489a9cec6c915862b1432185c1265b1aac9ed530f888a2a143b98b18a39711145938fb51761444e0a783650ab23fd634786ea9f6b19143b98c231f6a309a3b9c6450b82076431594390ee53ed636485c50c5620c44198851108e466488e856b0a0a16cc60d4bb195862b2456286430b8244749e9862a964f2c7c5428b191636184432285c103b21a8c8d141c78ae644a44c18083038e4e5c59391071762041c2b68ff5168230147da8c4a9f3714242548f9a9f6b14249dd45298a521aea79ac82510992c9e2b993410c92441c2228bb1164e1914083856d0d921b5442288470f221fa44198ee50c5619f42e284d1164a142c59f4bb1820e15b434e86dd0c323b84a8683190a0a156434985f70bea07541db8f34964f041c2b68b271dca1e3c3c887ed10b22ec42548fb509a2142455d4bb195a64c3c5574b27820e15b45498a830a2e3eaa294c855105618220e3c983088a153c0e381070ada15cc88391cb265a1ad4770933d063215642538b2727422ec432381d905921e3c88987ed077a38145cd8529177d2c9e7708339020e15b49ce940b03b22c9c772934722260a341de8fd314852c9e59382c90f1e444c3f683bd1c0a2c3c2948b34a817041c2b68a9115a23b943c791130fda0ef47028ab90a522b829cec6cf0c8e2bae5758a91272b16fc9afc6ab1fc54cb6083856d0ae64cb432381d91fea31b45a08ee50f1a1e3c3c89113103e1fb436a83b7077a513433c8c050c1e13442828442a65b2bb4996939ca397041c2b99107272a2f1459d8c6b1dca3b843c483390f620dcc0cf81a10b6e317a0e3c56d0ae64d04324910723963b8499e831506321564253935f038d4f6e7ca862a838f1b244e68aa51786071c57f535fa20e041c2b689cd26be4b0e36492c315ca2a343c385c527ab0aa435587009f9b31a459e85c51f9a3b928e5c56d139a472a9a0c6ed0dce1a3c34293f50ab1472e36481070ada4d0457491cb16794f3e2fd85f707be504291cc33924714f0e81e8668a05740ac60d53c19de60b22969d2d30cd94e5e2b993969f4f3e9c70253bb89523e6c77253af860651129d4c50b0a2e2f7a9cbc3d30c3617d434a8e9d00ce1a741e9861b08e617d42fd86930d1a013c9cb53a58d624bf248cc91923311dce2e086431c2217941db860f08e6199433680850c920a34315877304854e8657691f515514e0e0ec9382a73b45945705395820e15b42b98fab0a0a14542d98c5ea707041c2b682c91e6a1e3c1db874b08e602140b85365a3f24f3a9afc6c90ada191436a874d108a47f408382c9058a19fc317820b046608bc9fb91ab028a0ce41975341820e15b4996931ca66b0b2416286810cea13542ef86b8a65b50647d5531d8d92041c2b68fab0a2a2cc456e91cb9dca19148e5530f8a2e4662984c61713a14bf618186c2a5f31abc37352db8d922734422864923fa1b9c3578b1f24ba2b2296cc1d905854aae0ec86ab25554b46355861125713fd6083856d1fea3eac2b794189f9b3f343c652c9a3fa0b1a961cee515194af62858b228a9f0cc42a7511d8d464472943c6490cd149be0d785b4a4bb0764920c2a9058548f625484d0a12f0ec484b521f8a162b42909c6190cc947d6198933ca3e3142c28a8c38a3d307641644385806600841c25119817e02b488c51df8d121b728d4d4350da9460624780c0a2ef0cc415a834b065144661528b72870b0ecc1d283849bb314544c5c1071f55260e2228333033a1b4c2b0933d220e39544ca94010d121a1434e85590dce0c8c32491190ada260c4c5899111e226242e086a70c2237643155141855245028b8c1a124f1457e41088230f221fb48af82c69feb3fd47d551658a2a3eaa8b0c61113ad1c6638c8baa9f5727047d5515f8d0213528aec60f0cc944be083912f06e22cd46ef87b0a25f041c28a89c1225d45060ea82c2a27715bca00512f8a2a06848175129898205442ac454f86a23954375854f224f1a446ff511d8c221ae2889c78f0f221fb436a867909a9442e1bc8bc89f4b041c7d2510786c2421e35986ea9fbb39a426a4ef7a866135a4cfc107245125362549228833b0ccc0ce894d1dee444c7ee857708ce118c12f81e1210e267c05e91072216065c2308031076604342fa86191f6d267e0ce8333129a3bdc8898fdd0aee118c233825d04be078484381df0542009c041899f223206cc2288665006a186415e91db1db203d41b08fb6a10f0c9c1958695056a0af48438ed90bea055430c81911f6d4466041848f05161daa889c19d129a009c19980831fba119c12f8dc50666378c1b2899f02aa4e04348832c9bc7378c375510f8c862052885c189031a0caa883c2b506be0c9a7eecfdd0666067488381932215441e1999107064d3f76199819d1fba442e19691078d1650027eec333129a05540188da908c13bde199829f04b209745b9846726861184345803123b60c9c0c98154929b15cc4a6869d28012586082896092a74c544a981df04b1277e36485c10c86270e8e685e492330aa448c499fa62a1dac145866892a74c5401a808f04b925361998573267a114c0ce8083088a265472a836328020d4434486850ab2))))) (q (q (q (ReplayFast.packedGroup 6 0x44ec4a9856b12c131962b5857107b612e42758b1d14e1226663285c51131254e0a783331d1e254a708d3d1108a19d47cb4dd7833a12e42b88559077e0f6c275810109ca141434f8c13187b4fd43754c138d1a1a84a0f86bb03aa2c0258ec5b7255246e246cc08523710efe0ce88d90ae20efc9fd83d98ad629c21dfc19d163a06741df88d9088a2ba432285710d92217c416934118d219241ec4bb78c922ec62e2852891b32ec42b5819d097215c41df90510da60c242228c13176e16cc1df8bb1033a12e42b8844506121b4c8288bb709ca0edca178101179a076446c8ab3184714445664bb78a0a148446ccdd711b207645db884f0d7a458430b8bf4976f15c425c8bb691b317042b884b911b22acc30b86bd109e206c3c4882f0bca178c811862b03ae076c1db83b904e213ac96281010eda0b1415786f4982706742b88bb1184616cc6098bb0984f144461c4c238a42304e2b58a6a979b4f047084bb790361e2470887730591226644c862a97630efc0ce84b920a22ec45528bb7163b15c42228b1c976f1b245cc8571176e4fec5dd4bb7908a214428c924317852a963218aa4976315c42228bb1163a15c49fd86c9108a214425c85710ab205145db810109ce14149e891990d46441c59c4bb78d9221843a5884523fa05bc73d82c9058a2b7433f82330c5d2ec62b886430c8a2ad49a08ae50c9217143518529159d153e05f854e963b273444cc64926811dce1db810109d51dae3a5922c877f41640ce43b38202141427342ad8ae212e402b81c780a613aa0cec3bf038e3f341568899038e305c3658c250ed6159c0ce8ac703b2191c1d9877316390ece60b86cb223211841d883b317622c723b5c2ad113230943b58ac70c8e441c6114b1da3522c7244cc1c711322edc9e983bf176e0ab40e392ad15d611145e48649139a29325e4d119004d2ede9dd889897631a6c15a86b10d3122661df8898964f3a6c1134a9f895e2af24e8c1d91499226615681c713a22ea47e682ad220e2bec5d285c50d4e2e8c32186110ed6226454f49d1838e3f3415681c70ed6441c59389d10aee16dc7bf848f27022dcc37686a1051a0ce43829347184e076456449d1a20e11144e88c19184e3084321856325b527468838b27088a1a9c3828649091e197c5d884610c8a00cc11389d11f692bae2b3856b1825274636486db0ac2378c40a89cd06721ec49108c1a8e0b1bb40138339091e2dcc332828d0c1e1c1435c4995856a0cba41dc6432902271a168c4af18210ab60e383bf1f9a265488381c723ba11141688e4f13a211849ed8033006200841ca83a50ed63ea40f5810d10764f6c53386cb0956041c1568aea9077315c62f8f7318850b464ca83bf038e1dac16885770b6e16cc0cf8f7f0a0a123c9c08b730cca1a84146860f10762aa49c18bc490773f14576938318d50b463b58995077e071c9ed82d1179a2efc5548bc517922edc28a86470d461b2c9e842d1838e441c4ca876b27b64b0c41d8c6d1682316c57685bf0d561b2c255864705a120ee0e383bf132a1dac82486db220e11148978461004e00cc32f82271bc60ce462393db107630f4628850b1f9544be9ed912ea093071c1df89950ed64124623c6a30d4a311a824d2c3263a11841d280270cbe00cc1138021220e11cc04880db20f619b430786b910b21edc82483390dd642e6348832ea0934f6c41d90b918c62b848248b34a63b4f6c883912f891e2dcc376828d067244ba961d3db18d6376462f50498d9636a632392d0932b0efc4ca49d1838e27441dfc1c70ed60efa4cac1c7132a27462bb876b280d25de1de89d112ee208261bc4a9186d26560e389951b523f363b58c289b531a744ee8561038e06741df4995a20e11143b589950d5e1b9c3248da89cab07644f54da98ada27342b686c9020e36a4322885f0daa20b43c8862b1dca171459c4da9820e2b3c25492c2932b071c3b583bf2232441c22280270c9215b44e68107263a3f343228ae8804f11841d28033004e020c37686e706c60d943488227018241ec334832d01b61b6c239476b838e009c0418333273a50046d48e55132a1a141b190490ed50efe19883510dda378c247865f077e118287dd0fb0d6d47368e689c6a80f16dc88c8f7e9d37173474d53db8aca15a462853d3870a11842479212a7771a6ca00939d8ac206728afc57728013dfe230915f27593dee02b83e29ef319144304f778d464f423e1c2a91082501a1dfc033044d0ab632381d9108a3dec7bc8f771efe47f43f4847b00c20efc1638681055e0ab426886f309e21f0ca7353978a2a2cc2956d11925594cb60ec89dea61f14142204aa58c8a2a92956c57708c24eb48af85b6a397123c332515f8042428a615c5770b6530a61c2911908c1308e5638c2518522c7461681d90d564ab24c1d4dd09ad20a6083856d22be38423b9c2b51f0e0d2c35883010eb60bd22a7c0ad054a19aa0e3c0831306115c22985732252153c9a086490cbe071c8898773272e2944513910714061b248e3808312b203046118645105230ac30c8ee1279e19b419c81d5051a4d1a615cbd718561a9c4448c1d035a16da414c64512b2020c22285c50d5618ac41891fd105249040ea93cf0c1e182451b83ef148d308e4ac869d0dba2b1455e8aad0b8a1aac1f785291592186477093cf0cda0c6470b89bf251e) (ReplayFast.packedGroup 6 0x53760c793b8a9ab06ec39954cf898215629a3c33b268d0d3e3708698869b0d341a754a1a94246fa7fbcff717b2144460754c9972614445cf43b5876a41daa63c5c10c5552be7188fcf212642848558dd3209d52ae2548a54a9470a34336532da65a217aa50c48d2759527e3e987daa48f14b492353f98af64fe2a4dc3630cbe1ba2a4cc58b0dd92a7e2558a9e85a312ac1684fcb86c63f2c1935485855251ec282948509cd525623e827101455216080921c877f0efc2f2548187a211aaa3fc3cb09d517a632385e8a8cf1844a2654638a1e145455e45e983b2211440e91fd05920b0c080867f0bd213aa5e5c3610d662f2a848c64321214e76287939c95db191c3218aeca8c31844931944c9073484441c5073a0e65042a2fc0d704d64962a2ac61114d91f0e35387c2a8a3120c22451a18c8e190c56350918d6e4684848544b8fe22132a22d4db09a950d6996878697970ad45e58dd0a8670aa4a7e54199dc24fc42c94e698c3e39a22f4c3b70bd150462e0862ca39b1b248e641f18a260ef40f8540d8f12311c4204ef3a4823bcc848540b8d961b2456c540783b24fd6a81909098af1b2c3648c56a7e7171457253f1a42e125477053ef891a164a9edc48f212e118297bc06725ed4f4e2bd93ef1dc14f1e1d68400a77717d402b81e28c3b14bc30e950c9ef31b247bc539d8d4a4f1a9c1c0bf050a0d0a9a0c445076e11aa996d2110a8139a62978e68a63b0b8419352db805e00cc2614fcd86a23f3296cc65d0cc94b26154921ca58706e437a876d25894ab635293f2a55715ec375528d8d221ba241cc4ab1071490e32e8592a45b293c30a8a36a39f0f342fc513b8d961b2460b4ead85521a9c16b4c3f8d660c1a5e7cc3f1d5a2f3c89d51b5a30642342cd9188a35341dc1934c3fa3524ea461f51a9981230842888bd2987f2fe42848c3ea27730442868bdaa25f123424792f8a24f0ca4195808120ed446603f80810655442e24a91bca0ef0aec15e80349f9b0cac19480810d223f32832d1271d1d415e1a8838ca0931b2c3648c5aa08709e41134ff1895e2c827e6c35124060cac7e5c2850dd13f1635286a716413ed605f85929f530c9c7cbcdfb0d313a3e1a886ea9cd30c143634e1180ba4a326d4ce690a8131b628284ec988f129c3408c4698c31a9428893d0988f410c2754c3da392078a614c2b506c20ca2606c2b506c20c9a5e3c8150f620dda5a0c1d9239d2c0628087f510052b46708866f0cf63da2466d1a3109e19fc46643bf8cea540a0cec19d12a60efa4b6cb010d790efe6148027033a25b45e38b1d0af21a7c222910728020efc5688c4b18b6313c5768c6b18da2d0425786ad0d96191c6064ad19b5230f4630856b15a2311c35d93d1109e1b2c33d878925b22b626d4cc5115c2317c6318b350d96159c6d44c618a0a143c28c879717c92b462b58c3d0c8e2aa456c8ff115a130f62b5907718ad30a60ce896d163a15e434f9401185125b60ce857127f631844b64c138202149ca17496d833a15c425c8559029e009c34f808308a62c74828896d220e4d0461e94010cbe1a840608c13097215c48288f97076e3a3c7da8f731f513ed66358aed180a31b45a081d90c8e184c9208ef328993ea674786bb10b21edc7d48bc51552191c8854fa983420ddc1468f7e9cf715ac73d4e8f98ce317c6318e8f15c13e5e23980db1eff18843364c1387b613ac27281010a0a304c53e4f738a1e14645f24e8f8c8e0de2634c6471d1d009e013819d18d22f1a74dc4af0a7d2f1e34f8579178e11841d8906498d3009c630c19d0d3e12e42b885590d5e30f25e3c9dd28024462382c1d913e918be35885272461009e0ce8953004d0efe34784bb06eb4e042304027877e1c140ce8b1d0d3e15e436e9401185211148838c4f0c5e190c3648309139a205432487b1004e1bb45b983390cca0a34307932d236a2b8c0d083748c5f1b245748c61178e31a459e86450342171440a88450c5e1ec48fe8377045e4902747c1d92351375e0ec89fc98ab036c0484c4f8ad6159c6294bcb8eb60c9a5e4c32d06520a0c1134705833a1c1458ec69f0af22772581c1d913e52b7628c8be08e0b06744a9819d0af21c142e08643077e1a7c883940115ba11144e6864917912b762b3856b15aa2cac9558c4e8e0b0efc3824aab83423f12382c19d0d3e15e4a00870495271a541934705833a4774222870512a630a454986c9108a214455583d1087e10f430785050d792aae3648847106621144288aab15ba192431586710b8a22245fd4add8daa1edc37686e706721a849108b9727a12aae62e8bf30d46185435c4a938c8a2a9456b8add034252ac5674961a56a1aea4a9c57927f51c162b3856b033a15e46148c55176a313435187050b6e123c7bf43bf833a1a7c2b889dd077d1dce8fe881d058e1dcc2f448dfa3421ada44cc1011dc90efe0ce84b90ae21564828845308ae375c1df91290106226482b89529133258422288990ae20f6c25c84eb0202156434f8aab179619142e29341187a441c324868d160618aca0f82a91062075496448998ae20f6c25c84eb163a040422b8559028a44a4364869f0106111444c8e7b0e8e1d348fe86d51dca191454988df056a11cc02680350b9a3196359869891331b24571864527e222624b0c4b90ae21564828845308ae44a434f808318ca)) (q (ReplayFast.packedGroup 6 0x1acc45286a10d76215c409956d068a22940df86a100c623a449f82a903ea250429291b7247e3da20fac6b50d76213c3f380631c0a258408081f4868b22940df86b30d421aec42b88130d6a1a3c03188f705523da4080876112e654840fac19f1f6d06fe0fa896f0d0a229405c80b5068a06fc2c986e30c0a1a446ff86a10d661aec42b8813109e1e24342868f014e00649d9857308b64754048856b0b46227c40a83e71222191446143e787ce3b9244fc6cd0d9224d2302c54b1a1106fe4b788a5068a07d430281bf0d1e02d401181530f4b15cc2ac41bf8d421acc35d884f1002029c00c87a5066a02440df88f711fa23942d0c147258d06fe35086bb10ae204c2b585a3016a008c0ac82a91ed206fc19c83e780ca018c0ad81651da906fe15486a10d7621347b480b50046056442b8813109e227c2b185a101aa06fc3708f3102c240ea0dfc1050d961fc43c988010f361e2402c82a905ae0b6447689a3126612bc8c692c725624abc9a68501037e0e7c23f804704da0f9a476c8ed02ee20043c480710e1a1cbc772815b258e551a476c0671d2e181c75847a58d0a53e435086bb109e1f9c3c486850dba22142bc86a10d1a1b3495793d103aa1e941db85e10bf222aa1a2c8a50a1e0d123d2c89b23ca2252302c0b5004613de83281550ae61e920fac8a512de07d444d86a10d66143c35d884f0fce1e2427b857d0af61a34302890f137223b449989910d9a4abc4c487c303aa15a48f285db076e17e44ec48ed8d66243c3d2857113121f260838ee48c0b1a8428786bb109e13dc2be857b2b4a1f24ad081050f121a84347860512ba25e436682ab2562149442081010b7e13a41eb89b28f9302d4011906502aa1e942b888948f4b1a144ee4761820a41444ad4345820a256c34783448c0b24a42be892c87430aac18843498a4a50ba1a2c5050f2e0d220fac89b0d6615ec452896f0d42143c2c0857d0afe07d448789b905521c1c7c7884f109a1e243c982db068a12a44c88988868b0db41a282730fe2041428181bf0e020e841fa87c924be07e21a2c2730d9a0b0c1a381b72a521e920fac8a50afa16044b7850f06da1a8403195a70d7621343c987f10a060fbc1a282a905b63e3c30281f50f861b3463d8f69068e00ec3d292a100dd0d16350850f0d661aec42687f10a060fbc42787e70f120db447e88ed11e21d8435080630c0e18141a287010dc233fa3b0c06500c6339438085fd0b7e3f6c30d8908868b018c302870119da0b0c1a2876112fd23c635986850556239419886dd0ae22e3c47855a7914a15f42bd84a9113e568644a89918d0a1a3cad0496f92de1abc4d388a50d6624544c88f4f85522e3c3f787911e9d56963f38b8eab47102c8b3496f8d5e25baad0c5711a1215624b7c10512de1a3c828559f87ae50a2684c0b5004634224b0c5690a2a2582acec56d09ad566e033806521a213ec86c559983aa25b2acbc6cd05561c02acac7890d9a0aac38088150ac2311a9c6c03d294a4e32ac9c43909d55196a32806aa987530c35b559189f60012a76c2ff29d9563ea0881d504160962ac6c29f0cd9543e32b9416a98f019c74e53e386664f8a2d3c5a70bf1274e1a489910a0e274a720c4791c8138ee0bf8e3aa2db15ec8b654818c86531aa08c64328213fee2bc948095d715b45754dcf8c6e3fea4e3c643138d1676199859c819303246e74e1b81b2386aa1ec571287908de3588303046d4e8e02f950e8a731b2c29c46fb80ba1bea822c05d2089214e20e803f00d50016720841123a2214c00980052745396e03b8e5a852f0a7414b80c0aadf15bcab7558b8aee16daac4c351071e0a747e655878d5e1b9c1458ee0ab0b041c95855838b1a16daac0c7a923ff47fc958557f835a4ffaabec52113354ff69fe86b8a7ff19749ff557b88a6155aabcc58b270155de1c5957584fe5242ab9c35b06b20302ab8c1b1071d49be290926eaadf161c2db50578662415aab6c1a10ad6168aab5c07d010611c2ab4c07f01061572ab3c53b18ed559608f82f8aac7172c1e785f4816f02c405b556189561352aafc57b0b69557619d878aaab717340ef85f6aab3097c13082990455532632d95530cd108fe106823e972b53242858517172955261178370a1e70f3c25d84ea8a9f123c2a750a780fe0204196509daa9a19a2790c0832a913c6e0cd83289e0b3c148798f210466429a782cf05045e08e478d4f059e0a08c484e5557814a02c4152555584f208a2aa6c0bf2a99554e13c827f0c79554613c8224aa9f015c2fa53a9a45a14549d4526d817649b2aa6c0ad0549552e1c28460a7771a540e293ba861f083418753b7805e4edaaa4c3a5006954aea958b570a2e2d92a95c5152a551eae32887ad0f55551e0718114aa8b0a7c130516d890245b27f8cff11655550e15e81248f171e2c16143b58d2e1a541da554185ea04c417e553f850e080aa9ec2fd060d54de27d8e5aa1ef115c2354c37a1ee3862168c2d1186e3062a99c607274d54c63038a7aaa5f2914529851314e154b601d806aaa5714645a855158c82196c11242b7856e5452a91c1990281547e08f813caa2b0ae401a4891820a2242a84c28904053ec602f8fb0a247048409e506fa24644341b7906eaa0b0afc1d355038dca0664179550181e203cc34c54fd8a5e1b02a73c0f905f9538615582a915e5) (q (ReplayFast.packedGroup 6 0x108c6d154ef992a362e6c5841b083a326a6c5c40329de571c6c5927f80a249faae3d5c7081e10a464754ef8cca100c36b869d0d161b6434f82a10532362cb0a846f04be18dca7783a5091e1c8c1f1801f04563c6c0ce4d8b9b1610a464656158dae1a7434f805708de0e941f1561384e251bab08d283208a583e00983f2ac1b11ecac8560ba3b6064c1935609834e16d2b03c1950a96055ab02d3bb03c9502625594090a7d580e07d81529cab395451756018822101474648af8a5a1b02454c8b5115222bc30a8f63112550ce2e086a728654cd60839334abff020c03e8e94abfb12a428584d0abf7020c040807f06560cbc36d86970ab94876083921ca41f46649079190abf315b42b58913130157de2b1891312c557a628e85baa2e315e41ed956a915f22bc4544ffd8af62692454c8a9016600b42004f63810601f41e9846c9ea309bc37d4eed8662429a748c56b22e138b630784171d2122a671688a91181228e4518f5091f73bb47fe81611ec522a6af488a900fa01fc30786af2a1a53f409c8893082e2552454c60f026e54323bbc47f11f508fe322823f11521dda7aec4af0a812f1e2b586cd03422f1a717c0c5259538b646086af00fa01fc30786c10d8604dc09c8dca9b6b1e24920495592aa3d726d7ce2d1c5e36bc1178db49c5f08c41198e2e816302c4057808706d557d6040807f2be70d844ca55f18106020432055ef89c20f8a728c08100fe3942af6c08100fe0ccc1954e5186620caa716cdb31c5a08e472855eb8a5e5432af4c60f29f5439e32b90e711c9579e8e3846eabcb00cc01882beabc715e41ed85a69f5f271c41d88230cea3eba5b2c56b0ada2d92af0c031097e3ac69d98eb10aad577e2b58ba091bf237c4e355dd8ace15b45b155db8ad6159c5d955d98666575c10c91a8abaf00d40a89126abab020404193529f3b0f847ce55d38b9a077ca0f55d1855e040c16255cf8ad62052ad8c69d2b61571e64d95c71b4557362088d30ab97115431d55c98d161b64040807d214e097404355c78822365aae2c12f05ed570e2088d90ab83063437555bf8aaa46f2adec6d708e556ee0198400ab7303440678d66ab6f4b8414a553d8d0a1a2c34d8e1707124c34a9e41bd836e06f416141fb836e07eaadac479093d56ce353929724814d2602b934907c51c163828a6aab63094c0f255af8cfe0b0a4e8c9d10d3e27ba4e8c69d0d3e2742ad6c6d70b7556ae34f8a4aa17b191c85e5263a4c6178aad4c421084e361aad3c10717a556960468260a6234c4403755a18dae1a248eb945919da1572ac7c5bf29a555de0688852aaeb041c5ed51cd8c864732ab4c6a727f930860838c20a4ff1a7434f927ea8471b5ca115529a48a1992a90c1072a41508e33694230b75548634f8a46899706b42dd40498092132aa82d5690b2553e61559431841a0c4a9a6c6570cc94cee4d98dc70ccd4c8e0c7818920c9415e1a893f11dc2485c1989056a5e70c946fe8fa8a0af55dc82b521d8ada48721d8c3b10aa21182971c101256214148704875a76621d42ab50bd83b2233271ace35082a42f2955c57907b61392922c4952ae93c6e0ca8f1aa47f15cc2ab4df380b637ca90ac0cf01a6035c7114df380ba01846f9506381a20334831494192820d5c9c2839103564ffa902c69f0ae21b728b2c6db04b9452602a84e4a23f479425492049de3087419583270d2a03ec70986408ebb447c3ae8ef0a23f05947784ce58c0633926fbc4871bed401e062806a9fcb0a141154f6daae61baa7b5c57909d93bd62b688149dcf3b9c0b0815b1de93b9e7738165200d3d767ae8ec69eb73d6c0ae8f6a9ebb3db40ae8f5c9de33bc40ad8ee28ebb05848014383808608e41c180c88e3f1d7438f4fe1840e080c174924c9bdb3f946f684151fc140ee07481149fb715d49224fc7a95a47ca7e1c37b0db9379e6f38fc7082a3f0a7b4c4f50a353cc61cf847f07e93c8635386a516093b7e0cf8ed58aea376a188c2b106213ac60ca81529bb714842dd4dab80f201dc76f428f837208bc1474d09806600c4a824cffa1a20b4c88f4ced89160eac2004ce5a77a0fd463dc00f002a12d261fc40d26452e3e244865485b7017402f82da93b3116c9d949b98ade161c2ac49b38512081a4d1c5850b65233646683bf8ce20efa466c8cd0d712666083856d1f552646067917300d526262be943092f32134383497388ee127a4b7c05703d525762b58998928f15d46ed49458af211ca4a0c1a506aa0e42419c5c1103e20ccac785e4927f0cd4971493580ae3c82499d2150a8124b629d90209253181c30091369223016c979490fa49a0812484c08100fa096c43e478581ae0a4424f87e10f0908a623f839f07e50896114822503a218ea47ec0f51c2523c60c2933a89970e5c20384cb078123b62e4863c91d3195c33348e58cae18f243cc57110f1230e29391b2913f4ac4a6d8e048ec30ce49554605819e01aa1f3c0cd10b600ec6d5434987a210f20dfc56922c9016635781bf00b2141403191b7187e050202cc6af00b222f20fad1492266180c86b4059837e01640fa86a107ce1acc474893f05523da40808107069225021f3c8a5128e15f44a2434586760e8202cc8a5034207d4452856b0d42229435d88590f6e0ddc42b88130b52035c02c837304d2061c23d884f0e8a4f2c082923683eb) (ReplayFast.packedGroup 6 0x9246938d3d1a3234c42088479023a01f402282991a5e0e5c7158d331b120194a998d249b13362424694909c5725cc3148da38fb61f4c2254d898d0a1b9a68cc2531a69047612980d11a69011614c829f008a03340628d0d2582329a022c045023a100c68c82531a5e34d493f95cc9a33100c36b8d071a6a104423791c71a61341e20186d72c2a11ca08ec299053e08b408e8d3525824b2c65a411d808a045c34f811d1a0e362468c8cb102ca26fc6664d89845a36249658ca69b131a7402b81e9004a1a7c08b822d137e4b2c64f803b00d61c5c3f08d8902b632926c4c867093e32e423a81950935341e34f8d0d1a5e32a40b28cc31a070154086411d808a094c6978465008a094c6978051022e1a7c699811d00d600ec0868cc2823b11dca39404585320a7c116803f008a04741298d35083a01ac95087170fba340c4b98d329a07094c69a81170d3e1f844338d39011e04347098cc302b6340a38ec6031a4904761db95bc808b00fc6868d1d25821074653811d0089126e34e86d905424c54391807d29a10476998871c822f1a7434d829f1b8a126c08e80ed01de368c1838133026e0b2c08b8d3719c2340c68692770e721f8469a80cd2539045e08e8da30266126c8ce869f0d3a341c00e803107c61b5c08e869b053e368c09b81330b76100c18382cb01da126c0708d8922fa56ac38687170e5e1f8408b8cdf251633d2683c49b053e1a6c6d183070596047409980ef01da46746c48e2b1a0e33bc93b91d10e2656a48be519d81a2033468e4e2b853e1a6c6d183070596047409b813301da126c07086d70d3a1a7c6c4842122fa1c3438b872f0fc216ecad5811719be38ac67d85df149a47c453b4e2b8cc633d467e847d132d362614f869b1b460c1c165811d026e03bc076849b1a16362467b919d22f9368e24d8da301a235ca6d1c11d01da126c14f82a10d3a3714695803d1b46008c0149315284611d4018801d0d361a7c0a08d732c5e0f8c6b68e2b083a4b9aa11c475026a06cc6ba8e538b2a4dcc6b94da3817a04740768ce901de341434e8dc51a56126c0118029005e0a646d1819b1c2e35dc68981412846394c6b65423819a00c400e869d0d3e0f8c2198d6f2c1a35ca729c49b004600a414c802f023a03b434e8dc51a5603bc6828da31c2e344c0668ce901c200c4715870d0e5e1cfc2008d6e9c57214c6b94da399d21a1434582f71ad608246a081b71c55047614c802f1b461a2c344811d01fe064c342829f0d36062409d830704060bf26d1ce531b4604bc09894229b471a746e2849b1ca6008c01493152c4211d4018801d1b4634d4661803b2c5a11d434e869b0d3e0f8c697841d25ce214a6d1c49b1ca6008c01493152c4211d434d869f007a368cb178d8b29de01ac973c7170fc24b9c298562f893600f423a962d880652e6a39806a9b47126c01e80e11ca60a640118029262a5884018801d005e33d4b16870d0e5e368ca5c8d8f0e7e36842468d9b040601ec1cf94a51a9152e624984370cc9368e34e869b0d3e0f8c6c394b90c42368ab16c49b0d3a1a6c8be962b88061884a7756298816363ab10c0d1019a347409c8d729ca7588424d869d1b8a038414f8d37007a394c165811f027e33dcb12811323a21c4c6c4806b01a2367a6c4c49b0062007434e869f08060f8c6c4841d1b3d5896165809f012a060c9be8d8305c2352a729c69b1ca5588624d82a105320a7c282869d1b8a008c01486d72c4216542dd85b32922124424684752c4a04b4b138cc319a600f49b95627807654849b98d8f09ea33d29b9c0d126e55896282869d1b8a0384017813f023e03d41048d051ae634ac6b78d711a8201dc0688427073e4e32b10d6210d161a2475380ff025a3324b11d5ab2a415886b1095ab8d36588cad5850b14e1588e34d869f0a0e143c5295621aa42334c660961f8b3e295ab0ec4930801508e07a8d051a26056c6644c93992618043018d989927353c2ff8d448937126c64a44a58a162f8224dc29f003a586c08f8c79006200bc34e86850d161a7c14c84a52c3a0f8c24d92ef0872323c1018c9705f213d4099952118e9126e34f869d2c3a007401883e31926129414f82a12c36047c63c82cb01c2008c0148665248a326423d818502261ce43f0849b0b2e325c09a9422ac3b129414f961b023e31e4165869d1b8a3204070802300520a641168c8d0096587464d86650bbe491464c818502261cc438d8759008a31cc1248c8503720772b0ed61b023e31e40118029005e1a143458d8b04060bf417c8e17027204cc21e8c9718ea1244a9084f31931362e34e869b0c41324e34e869b1925129634e869b094a324e20186211b15129663f829f2c360b2c0708c9301da03bc63c8c7d02fa044c39c87e10949586e34d83071911129606a84a50b3e325c09b8c88992731fc06a869d1b8a320415082992c3a586c3318c9d08fa324c3ed849e9927327463a8031004600a4343868b0d1208b4940816518e6092431e8c8504e206e41098629192612348e280c10aaa047407f561d98ea31fc36b85b71932166c08395aaac37008c014868b0d12470c0cc819501fd508e01180290d161a24a11818b031203faa11c1b30a56508ab0cc12105f9585e0838a36a9df362ca778da31b1e105c64a55c7a97a52d412f54efa9de362c2018665265e361aa77cd8b29de)))) (q (q (ReplayFast.packedGroup 6 0x3ac3318c9d04ea11f4a2940eb992e19948e080eb193107ee65a816519a503ae2798a56808b0094342868b053e01140fd80eb0d161a1434d829f060e0bf4332802500ce0924249849b032631e464282fb18f907ee02294ef0492009464d8c79190a3254647817704da035423c8ce4808b011408ec0250d0a1a2c14f80eb85f2586a022c0450492198c2408025033e1b5c63c8c85192a03ac03c80d508fa04dc7a48ca7192d03ae63c8c85192a31d40bb807901aa11f407186fa808b198c64e8025822e1a6c14f8025008a092408e8307059603ac17082e3042603340fd866306164df4240c26d04ea357a185c0cd00b634fc671830b1a92353c03c817723a252520fdc213019a047414f869b060e03ac17182e1059601141248025007a045c11694ef22fa1c34387872f24ea1d64185937d03f609d40db925b03ba357430185df1abe35546a98493266d0c2e34f8ce310b64a2c6624213823a0a7c34d830701d60b8448182cb008a09240128d111a1e09b49be80d11a3903ae481829f0d36047418382cb004a00f44d18131026e03ac68b8cc119be060c071811323a21c4c10994ef00dd084e481811d0d360a7c4d1813101d6337c09b8cc101c6345c0c18cab060e0b2c3318d1d2c42348c23e8ca481d732ac03c811d134604c40228025007a016c06680eb19d605e413782130cc633d467e847d25264a84035885308061044677927f19e1084e655811d0d360a7c4d1813101d633ac1378179019a00940dc80790d161a1418382fd00ca011401e822d29de33ec8be870d0e1e24443b4875908ea08440ee849b19ba177c0ca8cef19f211942408cf281d703340128cab037201e43458685053e1a6c08e8307134604c417e8065026e0b2c022803d045a05dc6518c6f19961cdc1378cbf042653bc66c917d0e1a1c3c43587690e5e1d6423a92c5022604640ee849b061603ac95885d7032a1e1c66b84fd0e01084e03c805b0cc6334c66d847d25aa4a4c94092a10426214c3148ccd08ca3342651c0cd004a0a7c34d811d060e0b2c01e869d1946216a655c29f0d36047418389a3026204dc48182cb008a0924012803d0d3a339c6638d1110b60334651d1d10e2658ac03549a392060a7c34d811d060e01141248025022e1a7c4d18ca3251604f2653c5bb2b55328e165812905ce33046638ccb198a0334137937c9347240c14f869b023a0c1c16580450492009436b8101027a0b9c4d185bb2c45268e68f8d5b1a960334136937c92070a7c34d811d060e0b2c022824900fa009408b86d70d0a1a2c150822d026604e40968ca30b2a069c48189a305fa4c3423a85b30922589c67b96251b06367c07180d11ab6329603c8f5093471a1434f8de52af2385a481c6d719aa331c65e8737197e05544d1953d00ce240c667473783720b2c93b87310e6e4a0492f8211194d328e08e869b053e04b409c8133060e0b2c0228249004a0a841168ca319aa331c65e95ab03723292653cccb05c2496c6624ca59b723a9c0b9818d197e0464665873125020842651c11d0d360a7c0968139060e0b2c0228249004a0a8411696231ab633dc0dc80e32c4a044c39892811b723a9c0c68d0b0422360a0f4d5c31b3d047608e804500fa009401e82a105320a7c0f4812f2642062c6ba84751ca606ca0f4c69f022e011408e928b0492354403e802505420a7c6648ce9027e06e403c805b045a35ccb1081e903663a9c0b9818f031a34146bb8d6b08f609bc953821083d3016c2ca85af1aee11ec9948d77030a038c03c872f0fa2551c39f826f04da09c4acd8d6f1ad635ec2498e16823b344c0668025008a09246a881b9007a08b4034870f0e2e1d643f081dd023a35b42328d711ae611dc24f8403082249fc6b7411d8bbe35e43318d731af610744364045804a00f40ea81170db20a8414f825f1a320474068806b0e1a1cbc6558cad0d360c1c0f482cb193e011409c8131194e216c651404583d2327c36b8cb72a4256ac2dd869b060e0b2c0968045194649dc65241e98d360c1c16586d7026e04a40998cb7194616ec0f48ca6995704740688d19253907a6ad5817702310116040949703123a9c0228154823b34646c440458dae1a14345869b060e04e409682fd13464c32012c11d1a66341c71580d1023a34cc34e94cd008a0a648ce80251962214c38b87e1093e11d423d8479197236f4a484025823a34cc715919d01a21a7434f805703d2070465580251976199423e92ef093e32cc3ee860725224a84657d2f11091009608e8d330d3a015c0f481c1195638ac36b846f004a0344a66804505420a6424793210936385c651817324c232ba8cece2b045a03449654e2ba33a38aa94ec22d25954676699811d1a0d38ae08e8d89996a08b47174d33823a08b465480c52596346634e869b2c5504761298d191a660474201841d24fe34ba08ec08f1a66019c68c811d04a609246938079008a016c36b869d0d3e0a646c48d3b0cc64bbc69e846b08fa09c4245923702e64ee26c4cd3300ce346408e825300fa011408b860f1b12199423d92451a7134ce68c811d04a6045c34f8d31082234cc3318e2b087e4674661928b809a04328cec69f2c2d38ae208847904a601446c4c69f093e04343ee8cc3254254b2699cd1904a634c42088479023a09246938d3d1b1211946998629073e368c24f4d8984a6) (q (ReplayFast.packedGroup 6 0x3adc208848705de33640978ecd09e2165c1fb42ef8c0e3aec1778dc6995f104466c848700c209c403c87d10e1a32bc3038ebb296a45f475c4caf80f209c4243806119b21cb43e587d10e1a10446574cf980f208bc92c4191a08a0fca08ccda702323b2c0c88ec7017a109c20e8d5d1d9904667658cd9023211ec7678cf91b4d04666d381191d6e3b2c66c8cf91d9e01c40c5c7170fc2219a08ccecb19b2046475d8173031606240c68d531d65333e6678ed099b303446d3485d922201ec66c41919d96046475d805f02e621747598197032206640c58ec31d6a3b3c75b827300ee03546d384111a0d35c6035800907e92176765847902323aec0b9885d1d6e03546b884fb1d9e066c0ca8d539d863ad4a34827305a6354a1fbd1af07ed35c6765885d1d6e11e406a80051b4d2176765847902323aec0c4818f031a369c75a8ecf1d86034427d885c92ff0b4c4bf4d5da7623b12687d4ad045533e608c8ebb02e606640cd8eb324c23b0a650c42919411dfe0678da68def033c97241199b4e1bdc08c818b1d6e033402d81991d9e065c761817300d24a843bf918f1d7a339423d8eca8eff329c08cceb302321dfa650c47b12211dfe05d82031d6e063476181891d6a32840e581c103923ae475e832f061a069c0d28a1b142615ac0b8874d0e961b543da823513d240f412d41199b4e03346ae8ed31ae207040e48eb91d7a00f4034870d0e2a1cbc3c18d0f1d8604643bf8cf89a1f05cc0c98d0f28d204526aecda719fa357437bc03d0dee3ae26aecd5d019a05cc6bc8069001652da6bcc05b02e603346ae91d324ae3ad413b81931d8535c605d82029abf11e47654d5d859602ec1034d5380ee1bea100d4b51d7104661008ed302320b2c4d941199b4e03340b980bd0dee3ae401e91d300d23ad4386870f032a1cbc3de8ecf0232044c27d84f300263b1c76693b11d8a0f0c76542019b4e03341008eb5032a354a6add18f00f23af26a9c6490dd91bde05d94a68403354c0b98da700ee080476385ff090e105c37b4201817a56ec6a98da719fa03a403b8173017608026a9c0bb1b4e025c138827704d63af47618ebf0392065c0c98eb31d6a354c75c803d23a6355616582089aa7494c1af94889aa309d423a86529a9f00bc1778d3e876318f41d84d0f806658746878ec690d709944358ebe9a7f065c0924d3389ea044c766817702723ada691c01f04053466201842307f60e8c7624cf999f23afa0ffc30d029100460c1805d05a6046c949929f254a00440ff411b8016003408d4d17850e321475d4d1184ca32aa687c4fb19b71b94767486b9d96336c0618da71d96037475b886b1d7602ac6888ec71a1e080a688c0dd1d6e369c0bb807900b63b2c0618411000a13ec8be8ecf0e1a4a843e88ce504e2342c7614d0f806602b4200486b80f205dc136886b24c211ec23e8ec31d9e342e3728ed2997b13ec65e475d82f63adc3ae8da69a0f11ec8d64cfd88fa3b2a67dc623045533e63318ed099d73b3c67584f119be3b32675cecf11aa49c466e80c307e6003c0048ec100d60b9c17192a11d7638fc7614ce782f209a43e84ce580f209bc9494ce3825a3b0266fc1311d8133767658cdb88f211dc7638cd999da3b2266bc1f724ca01c2669cec105ce3aea668c3a728b9333e3318ed2999b45bc3b24ccb84c609941338ebd29763aea3aeccb100c23afc06b803d00d61c3493a8ccb1d76099c0db8c7d03ee3b4c1658495091e3b3c764949d030a06043ae8eb2999732c475f80d7007a01ac38a87830e1a49c46628ed3092a123c7678ec9045213ec2788eb3198f04bc7664cc59d7e035c13594bd052208bc75e4cc1a8f2369c658803d196d32fe1be8ec0997b04947594cbb8926199265cc3891d8132de068806a996310446d34cab845e0a42653c2e71d811dc61388770994b12341d84ca385c23b0264ec0792a71323e75e94571d69322e7658c8598fa369a641c607090e4a4495283f5002a08f263ec0d704ea31ce2088df698df188c32748e380060034471406d80f611dc0364c3f80e2369a5d4c6e51d8605fc0c18eb511fa3aca4d1c7691d81240ea5e8ebc91ab3b0442dc1311b4e10547664769825a3adc0ba875da8b23ad239bd41d07411cc621a94708bbf510c27345d7a7fe19a227ec4fd1f1a3a2227ec40508163a8208bc6c9022d126e3ae88d489030cccb05430b990e0dbc64542fb820e2ea208bc6cb0d9a2dfa022c0d1298a25ca012c025008a31fc17d8133027204b463a8c9718f2548427a84f3191e3264033811685f7009464442f98c42199208bc18f0922126a022c025053e0114165961a808b067c012829f045a011403282f92c36325463c80d502ee045c09d8c7505c20594071885b191631cc398824904a64a046428c8103723294108847508f631f424d81951931045e02281170db2571c34f928a85f30be4012821285f3067c01286d7192e16ec64a95ab2c3d047624995bb2a1101160128c83004a011408e82138262322208ec025033e325cad68c890252588c63a40eb99660594667404581d6011401286850d160a7cb0d8c79191e31cc17c8177018e059463a8137192e13d408c87390fc2325423c8c3e81d7011402f819f004a1b5c342868b0d361a7c150829f00ce047418382fd18f231cc0bb8075018e059463a94cb026e325c2dd8c950b3e) (ReplayFast.packedGroup 6 0x127a227c0951d66025c07084750922122c7678ec91d96061403d8cd925063b2c66c80951d66017423a84911d9e061404b848b1d9201ec3e8870d006213cc1fe8ecd08663b144298da6889b4d14768421580d6001c0fb41fd91c607f20ffd26b1391052694f80f98596081204ac031012a3b4c82280f9012a3b4c13f8ebf05163b0c3bf80971d82369c42d812d00e21c4475b4095829203e40ff8ebf04f63aec02f80f51d6a025403b809719fa4b547608da7019a354a0a4c0f51d6a03e40ff8ebf04fa3b0c13c8ebd061a09ec75d81bb012a02fc04b80e100624a0439d82150292188c314853308c23b220ffc1ff1d763b0401782e7040907fe67e877f012a017c07a8eb500ee025c94980f9017e00c42008ec711aa320a04ac0f9017e02ac07a8eb5012e00c40118029012a06040ba817f1d9e3adc76191c1050e3b4c6d38ebb08023b1c6fb8415198d03e607c81ff1d8d08466588df71b4d07fe108938881f300a401181190422030406181ff1d861cf475d805f01ea3ad403b809701c200c407c8ed30c0e322c2438ebf1c2e369c75b8ecb02ea3b0405192b30dfe4db439a880b1d920c240a485330caa188c23040f9806203d407b80f9042200a401181190182327c39e8ebb207a030c0ff8ec300be3ad403b80970dc21a643728ecf03021cb43eb95671d9218cc3d242cd85c63b02108c73d1d7635c41088ebd01ea3ad407c844d1d8e124424584931d9e157c7648ed3030214ec31482cd14cd1136765873d1d7635c41088ebd08ea017c07a8eb500ee025c2268ed3092a123c7678ec9030214ec392444d837611d407a8eb5012e08f43038767193a1f2c0c0844d1d9e0e7c16ac48d1d9108460ff8ec304223b041718768842311d439e8ebb00be03d475a8077012e028c959872d0e6a202c3eb82111da60b54245848d1d8e181c637802f033a08aa226c8491b4d0b5607a8eb500ee025c23a873d1d76017c05187350e5a1f5c1088ed325264a44070802f1d920b3411583091c423b3c2488ec70c0e0e7c46a83f4859b3b24769847500ee025c02f872d0fae4acc4058623059a14ec76784911d8e181c32742cd88ea1132108c47501c200bc2498495091e3b1c7678ec90a7638841cf874083ff1cf475d805f01ea3ad403b80f7012e0384017833902fe2e3c6b88f8d0e6a07fc23a8493092a123c3968ec71d9e3b243eb853b1c420e7c1868cfb089d07fe7c68735171e35c407a8eb502fe0ce439e8ebb01ee0384018802f207a46b41088ec9233a1d6c8e28ebd0a6607fa108c031171e46b46b880f51d6a01dc04b817f0e7a3aec02f80f701f240f4959876f1f1a1e9c39a833901c200bc64f86350eb63af436f81bb061a38ec10886990e66052416a82cd0b7a191429c463580be327c31186df0d3218d48b751ad971e35c407a8eb500ee025c0bf873d1d76017c01880f701f240f439687d71f1a1cd419c80e1005e3b3c8d68ec90a7638841868ebd0eb6188c227839f208946b675a919d0f4b1e94230519d80be188c31b916fa9aa3af2822d61d1d8d40f6b0e8d5f9abe3b1a7c6cd7101ea3ad40bf873d1d76017c03b809719ba028a7a8c6df0d312e3e5c78d7199b23b2a67dc6230eb63af25c7ced301ea3ad403b809702fe1cf475d805f19fa1cb43eb92b3101600c46b88ecf171e181c3008ec71da233b41fe8ec9086a3b2c29d87651d892e3e04b8b8f0c4633ea6b8ccfd00624d5c7638ec10e7a3aec303805f01ea3ad403b809702fe4a4c950929110b635c46d34cfb81ea3ad40bf83390e7a3aec07b8097005e1d6c75e8cfd19391d6e11594e9044d1cf6653873c8e83113c1848cfa8e7b00bc104409784c6025c04ec02f0405026ea74875b065d025e1318023005200bc08c8ebb04ce09b475f8ebd0136025c98a8226812f3aec1398ec304ea3b4c66d8ebb04da3af413a8ed30c6e3b2431182731d86025c1918eb506120284070853b1c421d043eb844c812f3aec1338ebf023200a4131809b1b4e09cc76180231c2e3adc0608ecb04da3af413a8ed30142025c018802f193e08ac8f9829d06d60ae43728f511d9e03e4b0e8eb32b223b1a04dcebb04ea3b4c2478ec909263b1c1cf84951d9e09b475e82671d7e09cc761809d0136098c070802f0cc2089c115824506120c8c75c8eb5036e388439e86f5007a369a7a8c6e10c6a1a627a4c6e70d1a18ea729c1870ed20b8c7614da3830a05ec7598ce31d6d353e02d859708f633643e887d910d1341e23e8ec91a0e18a41cc8da2994300cc2008ced2c3a0ff423a84911d923b4c767807b1ca63aec0e48ebd0c52328421b84351d9a369c76285970732368c4344ca183923af413881c11d723b3c66c8ed11b4e00f46508185030e3acc6a78ec29ca712447678475036a394c7688d518c0209d40fc87670f5a3542729c403086e10d47668da71d8a165c01f8e449c7f1c349724e2b83064a8402e8cd919ca3af4386800b0fa209cca5e8eba9b7b060c02e8cd9040236f438692a10e5e044c0058d891da604747638479120733944814dbd99b2327c4298ec5074e01ac20184111b730ff47634201807a08026c4c47d04ee4a4a6bcc05f1d7a01e438687d11d82357676181831d6605e46a9c12d1d6d341e66c8ec9195f11dc24e43f7819a01aa037c76724ea1f2c38683f5001201ba177ccaf030e06140bd8ec31d66))) (q (ReplayFast.packedGroup 6 0x31ca108c06d012e3b443318ed31b4e3b2c2088cd92a9a11d402d82d51d7652d475c8ec107120df475b8ec3042205e48c78ebd22fa4a8467242d59b4e104423a82751d820e241be8eb71d8605e437f8ec9091a3b3c43392ff0fbd06e67638c9f03720d1caa641b9845a01b404b84751da2369c64f86631da63b2c36e824704a23af475c81b905de1dc4767862905a90d1e9ba8ec08147104465b4045883a011204bcecb00da3b4404b86631da60fe475d86071d8e0d1c8e38ec9090601ec03382751b4e016c08c8cd9014609e439182a5092209147678eb9007a18e4766925702f6061475b812f1d6518e6213859726e1028e66c806d1da2198c76983f91d76181c7638347238e3b246d38ebd0146494476240a38906028a1a3c3f91d7601b476886631da609d421a8ecb1d8a0d1c08c80670e463af46768ecb08fa33646d38ec901470e64314844b0faa4a84429409787f23aec0368ed11b4e0464331829b053e3b4c76582750c0e3b1c03380a3080610dc21a8ecd1d8a00fc1a3872301823af404b80831a0e0e042cf8eb6868f12442458ecf1d9201ec32740a399b2046467e836d1b4e016c31c91c709223b24767807b197e3b0c0c380a30e5a1e9c3d683470ca2584c18486232aaa3af204bcda708063b2c66c847d1af20fdc04b464f886a3b1421b8ecd1b4e368c6a7463980ce030401683fa80db369c036863487f30fe46d3406d80da22a408c86010c063b4c763827f25ed01b64588da700da18d61fc8eba842b4934101406d842a3b4c6d3811904ea01b43918ebd1ae21d7c93a870d0c723b1c24386348c73369c68c8c3e80db09d46d384751ae218d4763849109163b2c7678ec9085201b46a88181030e06ec75a8ec31d7a0c8ca4481b71d7118d620b86f0842b22a46d3811904fe3b2c0608cd90852124c2478ec71d924bd43e58717187d02761359292801f11e40bb840d09ea02740079610813b103404e419182a63ad204ec17709ea0642049cec71d76099c0308cd908ea004408c8c851da6123c24a8ec91d9e01ec1cf8cb101264acc3e8929324be1c3494883f3197a0b2c10a8da6812705ec0c28eb71d6602746d38093045114e61468ed3092a3b3c0308cd908ea07040e48eb91d7a09943ae8cf8889f328410143f99b8e3b2c140cec104230b2c17382e105d20b747598dbd1d8507fe3bf8149a54201c207ec5c90bf103e61d18730813b13c4663409799723ada04ac27b0ca9004664f8031089e3b1c07c8eb501f603f40088475090e121423f8ed31d9e3b242aa84610c663d42008cecb1ae2113c7638cb11b4e0044049c7cb0e2e01c2008c44f1d8e32c404e8ed301263b3c6d380951d66025c02e8149002235c432787c504522ea4764409d9d96113c763809d1d7635c404b82108023052404e8ebb089e3b1c04a8eb3012e35c40ff8ed30c0e0044761827d1d7e345c76541ff8292027475d80951d66025c070828b050a3b0c75e818305a64c7a0a4cd71089e3b1c04a8eb309ea3b3404e8ebb01263b3c07c8eb501c205240bb818302223adc76185af0dca369c08d8ed31d92181c1cf8ecb10921f1c8e88d331d81052604e8ebb089e3b1c0a48ec303fe09f41458ebf19163b4a0ffc2810c9e07fc7694281812a3acc0a48ec3089e3b1c0498ecf00ba025c949872d25421eb414086e50ca63b4a140c3ef187d052604a8eb3013a3aec04b80e105a605241408ed30c9e1bea140c0951d66025c07086fb03ff113c763809d03fe3aea0a4c09d1d76113c763814900f23af41428ed303ff181c4594149812a18d4759409d81263b3c04e82811d7a0a247698079012e09ec75f877f012a3acc02e82871d86060c39687d703fe1f443a780bf0232052475b836f03061ca42c941ff81f23ad42278ec70a6615544318ec8829302741408ebd00f2025c13d8ebf0efe0254759805d050e3b0c0c1872d0fae0a2476980bf01263b3c07c8eb5089e3b1c0a484f51d9a16bc08d91bd1d9214cc4314149813a09ec75f877f012a3acc1438ec303060a0475e8079012e0384017814882371234adf4093805e024c75d811b050e35540498ebb02360a1c04a8eb3030a113c76384fb01f23ad407e80fb012e03840178c9f1ae24a7c03c807b1d7a3b241918ee9041218e4178869882373b0c2278ec701c20254759811b11e24a140498ebb030a01746b889028237024c75d82cb005e0812049c3f91d7e113c76387111da6181c0ff80951d66061427d80f91d6a025c08c853900f2024c08d8ebd00220b2c7618ec106fa0c8c1b541ff889e3b1c04a8eb301c209e413e8ebd1d860b4c0ff88f08a7335c429c471187f23afc04a8eb3030a113c76384fb012e038413f8d712506193e07c8eb5006200bc03c807b1d7a193c76443f98efe02547598185089e3b1c27d80f91d6a025c018802f07f2181c769853900f201ec75e8ec9050a193e2478637045605442304539812a3acc04b8185089e3b1c27d80e125050fe69de8c7b07f103e63278ed301f23aec04a8eb302fa01dc2278ec7012e03846b88ecb08f254dc37d85391d9d193e6b880951d6603e475d844f1d8e121c0be809700ee0174959880b260503e601780f90efe0fb475f40f98e2200bc07c864e8e23113c6af465599460822327c0951d6601dc0be863581c2025c37d453985a61b94761444f8062113c200449f99b2) (q (ReplayFast.packedGroup 6 0xe2a0f1c33102a50726abc84cb018106e6155864303b253e4106824102c20b1a0c8c56d020e53cc26b411b87a23daa089c3d709d21a4ca1440a3843a190204fc0350ba2088c04ec45b0c81025e04880ab23d6089a04ac6950d1a0bd2036c28b292501160778154806f034c04e4011802243d411990a8802308e4118909e801b03549bc400b819a5642001c0030596025c0368eba8007002c02280df012e3aec001800d1d66011404f8ec300223af44358eb903820252008c09f1d86025c75d800d1d66369c02280c300220724a4b8eb523a600dc01e8eb9048a078a04fc0451d96025c75d800d1d66369c00180a1013e030c10080690e1a38ac8c24099860e1afc09e40979b4e002c75b80450186025c75c92e50e2e1f8400182731d8609d47698ecb04ce3afc3318ed10852219c66d40978006099c75f826d1d7a09d47698045015609140e18657044d002e02280dd1d7e332c001ccdd0016000c75d8ca300db0114055820680070114061806d1d7e025c1b695b7008a030c6d380690226000c04c409780da3afc005800d1d6601146d38097013206140bb8ecf1d6e51e408987170fc2028c7638c7d1a15028e022800d1d6605dc75b9479093e01140068eb302ee3adca3c81851d9e369c20e842701463b12089c045001a3acc0bb8eb728f2061476780c31b4e214c0388ec51962109c76380a39bd23b3204cc06d1d7e00347598045018602b46d3805b0fa24a4c92b8fb10e1a4a94003807103f2100c1f783ff1d8d025e0068eb3008a030c6d3807900ee026475e8eb51bde49a2036c00b001a3acc02280c31b4e037475b817724d23b04165837d00da01e403b8c8e80db0034759804501ba3adc0bb8ecb018602b46d3805b0fa2495c386803f00e24cfc76284111d9a4ec4763400b808a030c6d3800d1d663b0c0c1800b24c23aea005c00b1b4e01b401e8eb903820114055820880db00347598ec30306369c02d80450186495c005800d1d663b0c0368ebb05a62202036cd5b00173b0c0368ebb012e028c762801100f23af40e4807b1d92011405389351d72002c165800d1d66060c06181131b4d04662d7811a8227044c93392e48147025c0058003059600347598183008a030c6d38ecb083a52dc0354097801a3acc0c180450186369c02d87d10e1a3b2c04b95771d89025e0068eb30306369c02d804501861f4438680ad014e02940088c9f012e037c76082dd05d2028c75c803d1982244476384290899028e0e08cd0812f0a046d3406d801a3acc7618183008a030c9308da6801b004408c812519a6025c75f806d1d8e004408c812519ba0b2c02280c31b4e016c0f782670146181c7698ecb01be1044096807103fe1c3493a8ceb03ee003437286b325263b0c6e8817f0321028e04b8ebf04ce369c0368ec719ba011406188d50de1025e0088119024a025c1668ec2812f01b476380110232049466e82cb012e3aec05186070c06333a051c0450186369c13980dd1d6e05e4765841103f9025e0088119194e0492036ccdf00d9024e2878515173d01b6049806d1d7d024e0088119024a01140568c9f01ba050c17582df278d01b6022828d19c6037a022c0931d8e028c02284911b463b3a022c0931d8e01b404b8ebb0146011475981831d860464033946d1d7a099c3bf81b90e2a1e0c1488cab045a3ae49278400808b3b2c0498ec700da025c75d82671b4e004408c8125059606e4386927503ee001c67693371d92011476241b99d96024c7638da700da1dfcabb80711d8a100c99240a39d9633740498ec700da025c75d82671b4e1dfc0518ec5007e107442e40a383723af40408cdd01263b1c033806d012e3aec1338da70efe016c08c83a301464a4c03d8ec9091603041428ed301263b1c03d8ec90916025c75d93451166180476840a38146024c6dc41b99d9633740498ec700da025c75d82671b4e1dfc02d807929524a4c40592a12aee3b141d180a3238e51c4764946f1da5028e6d3806d080607fa049cecb07ca01b404b8ebb04ce369c3bf811918fa024c20884791da6028c75e8081050a03040318eb303ce21bc0dc41e783060bbc76140a3812e3aec6d3806d18fa3b4c1f2809301463b0c14581e705de3acc9bb807f1d6a060466d42ef8516004408c8c9f02fa061475a8ecf00fe030470e86dd0423152c0aa41e7812e3aec03c84791b4e104403682670efe06e602d92de8147025c75d81bb00f211e46d3841100da099c3bf805b25be369c208806d012e3aec133877f19ae060c108409780da025c14488ba812f3b2c2278ec700da0a346d38119294e3ae401e80a30e2a1e0c66282030a723d5a036cda71d7e18d47658cd91d7e06e4033809702323b040f3872300da11d4248848b09263ae47678ec91da606dc03d94df04ea497c17784b483cf3b047658cd91d7e06e403380971b4e016c08c8ebd00f209b43af92a524be079c45a80c108ea12449598ecf05df394c85d8eb283cf3af403c8cd91b4e016c13f827d1da63b0c6ae8d8880db3b2c75f81b900ce01b47688da702321c8c0f3848b1d8a3b2416ac03f008906e676380971b4e3b2c66c841108f206e41778ec884230b2c4d18eb2837306e408c8083261a3aec763806d1da2198c76982d51d9506e6763806d1da206e436d82110cc63b4c76582d52b8e3aea177c7c125e90b5613a8da719b2) (ReplayFast.packedGroup 6 0x2064411929b0ef61e440dc473586620d4488c873491ef1a9435388f699b3291453b861314f5134e2698ea52b4645d2665c28319b1134e2698ccb1d3126b61ed857913593e0e30c8527286d044e2928112838317340e085f69edf518c566850b1581002e8a69137090a002a7abc9c711f750e4a40400ba26e41c48a18feb001639da451c8fb11453be677c816102ba3dba77cc00302b63be27a0d07d207e056c7d04f2d80fe3e1247dc8fb02ca056c76d4f238dae16ca78fcf2d02ca41c2765d08f0b3e461a250c7c7020e2e2a044c0890941384603b8e1082b33b2c0ac4c9188fa3242390c333064d022639080889e2b15d42764f07a32e13aa779c6990cd7130425f803487db0fb4a84866a9de3142c28a8a569da711f42514ed18b76063c2d94ecf937e340c2fc4ecd8666087412e4ecb82aa0cba6f8c0811be1391601e8e449d9313cc4f14df7818a37da763cb0916660fbc59043938db64aec1c981ab00d93b162e785d119a53b0e80986b69d831a7c9994ebf86a23af619883269d77067465045998b32422c2cb91b48b3316648da4eb983b2539275bd14f1252436a2c2c56f0b0a156a75ac6e9248a1baa1e3c3c718f93ace5048a111cf714545014e6583b219da729c07900ea3c5271dcc77262e08a2685c5770cda11bc06d8aec8793186c685955b079138ae10e88ec9c4339ec2b5941295db11bc1f4846a95d32bb4574864518d5387633188ec9c031b6c36c934304a211cc2f9866c9bdf09443364dbd83aa4aba6dcd34308e536b69558693283d1fde28684af0afa1fda6d5c2b9234936a610d85d103a5369e292811a9b47195c3734839828e353cac2859910721e1a6bcd4db273d08be36d822e9ae306540ab470b86761c2c1a24d5f8d4e54726aec56717d11c0e13480c925121c0a119c2330cd1356ea56825a9aab1bac409857b2ad91dae3b587a89aa706341864d3384ce035c8b995769a1734cc2fa40238062008408640198032008c6854d51850254726a7c14719c7041c6714d33a80a07842fd4933828e50d4958431192660c42667c107199d34660838af09a2f041c67e4d0b821a04fa0b5c56702d61d1c3a191fd242236a2683c19f2abd33f6a79939e99f7580c900815299f306844ae4ceb8ada577a425d0252002407c7df884b1c0133961de819099c747fc3e24bbf9ff22efa66fc1a1020e399266ec10716d5336e7c1874684df09cc13790c68ec709943b14b8ba9b60b1a5b3cb6717062ea45c54cd98d221a2c34b8d0e81ef03dc69f4cd78d4a12bc2be86b728961402669c109021600d2668d1192405003e06a800e999f1594a044ccb881e5802663c4572bc133161998ef09983033c0384c838176320a65fc56d27ed32f62b593c898ef11fc63b485b8aea216a1fcc68707f132e62bc947e9963033c8314cab853e4caa653c039200d328e2bb8ffe994315c4a014c9f80ea36aa648c0d31921327632193f4991f11f4a2f41a38ada068a149c6a30525322e3229406990b190c77942418c8e0902641c359270531f62b990f698f70cd4aa24c738aee1c9a637c64320e530fe1988fcc986716448894ba98ada3762013c623004d2e3e30b90ec83f315540fc4a6780a648aa4f1c17d207527260d2839093470aac4f14211832a03bc108498f8aaa4712488c2850c6e4f5a481c68f1b5913f648184fd082a10342038e8692073e24481842108323a4a481d15b084e3a12478d52522610fe6346869507f10a1e143820691c71a3c91f45238a461a3c9ec48d58662562245ac2a30c3619b2437c30520ad21ae35186110c8e4f92433d2b50e0d218e2c7938090bb1494a1f444388864cdc220485b8a3e139a429c567028e4cb2424c339210d209619d831102b63e8a405d58b034e06b49ff86e70dda19a434286b304fa0dacac58577280206749c3846f0fbf014485147d78aea49ba3e5c08d2941079e19a81e68f8f041cace47c5820e15b40b547c187c601448df437986f20edc88e884f2b2a21323d6c07500b6031484147a78c86191c554477f8b223d223bbc0c10b1e19847a4477184c2096c1998fe48ed30f4ca144767aa5219b23afc57909c91d7602a95ee8e9f4edc4df47418446074a39ec2ab058d0d061a08e048ca7194c375473b8d4e4ae239ac3510ca63a3a399c6cd05622102396c8470daa207c3c8872c8e63191c0ec881b0f121cb6ad785e48e53143c38347258f021902391d09321560b4c7e7471189521a94a61400588f2001237fc5bf0d521a0a04bc5c9013a03f44c781c3009e093404b46f187a617ea33bc6110d464a6232ac6a90fe220949d54653871a0e2c92286e88ca30a1c9b0464f805e00cc9e783e28c7301549ac46358ada3d02314c05126b114e6239857308c211b2274c5f500ae4b5a26bc6571b9112d630d93e8861b4c14375428f81a60dbc186828e893f01ec3bb448b814a02bc0d94475908a19dc2f1444f866a4812226c0ef031205521fcc3ad07f90f5e320846504bd0d1e357862085df116c9b542eb8cae116c7a442e98d9a4f4216fc21d0666097a16ec57926790b3632d935c85230f740f942818d4a1a8c619423384b6098436d83331b9e11ba117c47308de0e9423040658106019414491808403020c246948e802300447918f07045e3c7a0ffc331071907f636d838c83f306549f741f78d1e1a5c17b41e7853e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17762f085dd1e5d1f963f28811117a37945f88ba917d137965e785651bca190c762ca93173537de1158fe505061ba26f2c105055648726afd16117d922f65ff8ba917e51f9640888bd152637942bb83370fca467c2828d5f1e45337e66f80909bcb04145f58bff156a2ff42b28645255a2f826c9c5771856357e2dd94a101b2428c5768cdf80424712638c6470c862ae245ec577102222f44ec8a930fcb15b40828b9b0c861f945f8828127a12e6e4c58c049527195c17c49d98032244c2bb850518563b442dd858b262a55fc33447e58956051c083939f0fca1fbc908874d0a824fe43d448bd8aee20445f58bff0aca16ac6a78fab033e14142dd481196be2d542b28107102122ee85e8ab0912311149da487f8af6214a437c0192af2092a41bc2b10d4e20da392c611148118ce00c89d902a2505422d83230e4a18fc8e0808b1d290f8610e8a9301450c861f0902909d50416364886f11220c8431988bd17362f640828ee10af6161c5fb8fb311750416364886f117a2e6c19c810517ee21fc1908bd906c2337c58741059122161c08249398ae65002082c633112215bc08248bd90fe18cc357869b1122226e32b889a91771b4433c8107117518ce19086c90c6630147fb86c90c660c845ec8107127118ce3198321179e18cc190853110fe195c6388891117a1a3444dc89b27b922f632b8e4d112118ce4488d5f0ade161c349868d0aae18cc45e4d5f912221fc2b785870cae1bb447288bd062e39724acc5ed0d310c8644884b9259a21fc4ac8d5f0642027e00c89d902a2027a190c891097215c4190947e9abf224419084b90ae20f742754c738ae2509a4d3d2212ada0ce42bd932692b7172447249598642224425c957d285e149c282886f10fe1b245cd8c0517ca2fdc3948857102655b448ac57b1d750c864488571097221fc08089150d5e149c36084e5076e0c8430786d10d9219ec36782c50f1a47f440f84750c322ff2190c0190d5e15c425c92cd0d3e3b1422d8699064215723c0c0190f0124e636886c90d9e2b4460249159122245448ec5710b0e4fea48ac939003222449668101122a3b142b884b910fe24742ae831d0c81247600c887f11224b3408089151d8a2472190c32127b924e69028890923b117c669822311c9245636886c90d9e30145fb8be50a1e2b4247bc5870b6522f62c386e691771344911956c913715cc22d863f062e1b723bbc1b31685117622e877691231b2c51d486f90fe1b243658351113621bc2c38bef27ba006444d886f0b0e1b2c3648bef0b16163443f83511ca20cc43488ebf044203040d891fa90df1b2c43786c917de226c43f88910d221a3436f8dff114b07e431d48918d9621bc3648bef27c221fa437c87f06a221bc32b889127b921be00c88a5113616442c7857b10fe0d4472883310da21b243378bf710de30147b99365214921be00c887f06a2394443748a5803221fc1a88e5110de0064307889b0b22163c43f83511ca21b244528c0523f223a2452c0190c1e226c2c8858f0af621fc1a88e51066247e41c7819f11d21b443648bf717ca3dcc433489b90fe0d4444d887f20ca053c00c887f06a21bb4728833127fe0a8c0d5838e91371b24365932717dd2256151866891231a34726488b901e55b243fc6cd142920465b08b528bbf161c4dc96090bbd1b162b78587020b14b42d94063803201f49458035232e01661e5875e8033006403183050032018c49c88a5102215ec02c81050d8a492477083510a5e25644ad8fbf123902e613a8df680cf0e5c1e04063917a019c30780b9114a226c28786a50d6e213c3c4801900c6040477294ed10fd018e45e80670c1e02e4452889b0a1e1a9435b884f0fce018c6f28fcc8173019c30788bd111602e408088bb0a0a245444d86a50d6e213c3f38fcc9117006417f889111ee21fc4d382a9020254721bfc66f0cf2530a033c8bd06fe019c220889086ff224400c8067087e14ac29283b7114a53b447b837f109e1f9c44a889b0ad2222a031c0631121274e89990d7016b181c8a540638a4a018c4d3813f00b202d21bfc0670d721aec307930e8173006403181af027502d600c80b9016a018c09e942f06fe53d24d3c0190a563d9a4d1c40b20fd24e629688ba922b148445dc01900c606bc0a048b78af63a6a458c1af18e5222e4e991e4910b15c4a154605a4ea1c3430240a7867655248c84019911624544488019014e0c0c292944f110922ae32b88ba910b22f445588b1112a226c442911d0d4616fc25486cd1345222e48a8019014e0c0c03188bd115622c488e884f0f12222ca278885256204048db813c911700640538303117a22c448a88ab0c22222c88e88590f6e1a8c448806718e6067c21e8377076e0a3441d86690cae22da48ad4c71121029e053889089b3143c43343498552357a053c01900ce0c1c29795068033136400c8895112202d405380630a4a06cc0a0401980c6224429580191122019c1a444d99122136448a80630202546a48ac1010a56364a26cc4d91122245426280630031245628289151f5615a429588a4922b269c29588a51c0a227c3f789390f22513c77289149f9b226c44a856d2bf93efea89889e89b346cc05a80a700c6149c29684d91f6306cc09d4fa18c3e53ea7c6d0af2126181c85b4f89828a26e27c2c10109d93a662ba95e88ef7) (ReplayFast.packedGroup 6 0x498c3c883b71f0a4ac245ed0bd1565193e5fa850f17c50ba60ec8aba82e305c417483511ca2193c44dc3051e451fae02b85388f8b163426a95711aa5193e174817106a20cc431087c5034a24fc0f2864f1e36065434893dd187d193e05480bb06a2394419893271bc60674113801f0c9e024423647c586620d4472887c505460a7c4458d530dd21bb4348868d0b1e123475e8dff02aa00bca4547c5871e06ac362cd530ccd135615184d48b572fcc5f0939d17d513564458d53293111761a884d51d1d068e6fe8155057a3ea20b8ca37144a05c40d18a3d0a0e28e20d1c6c50d360ba40b886af034611742b994010b56226c63845ab8ada22f4651445d8afe11743218be517ee2fbc08381a10fd6381222ec56d020a21143f485ab020e11722d5cbe92b4e4e7a2bfc6af0cae401443093dd25f20d9478341a392ca259c5f98be10b56068c0d08e050fde1f9c3db874d101e0ddc1b987c52ada035c134817f0afe48da783cf070b2522f645e8a389e0f02b4aa685d6803300647834df1803237c2796c0191e593bce00c8ef28cd70064335473580321cd21c9c0190725299e00c8a669d6b006475a4cd38032334a1e4c01907913c8e00c90568ca70064329480b8032202a3b3c0190ecd080600c82008c9f006432741c980320722166c019059924d600c893480db006403645d78032175a77bc0192bb13b1600c95d69c430064a0249418032250270bc0191ed9379600c91a8852f006414b4d5f803255ca6a9c01927fd348e00c9244876b00641da434d80320d3215bc019056d345e00c9076999f00648934bdb80324f3a5cdc01929212d8600c946c94870064a3e49d98032385a4a6c0192629240e00c93b891a700648e0488b803247e2414c0192385030600c80c0806b006401a47e58032465a22ec1a10ad204144228e2123fa0514772845c8d8b05c41748b610d8a15a451e46c58d8a2f9c5d48bde8d8b2f3c25486c517f255d470287e50fce15ec44546c58d4a20a4323864317361b14430c65727d6087434a868d26d6476c0fc86e6905304149e847eba44626222c2c1a11311135692186e882e3006417481710d5e526c296857712263b440e4417185d22d842c2856d2aea2f9c25487e50af6161c2c58bf10f962aec0ec8171076e135441487eb180a207c32b915d2a4d05c62bb856d270e46e422280850a7e333c40385050e9a16ec0cf81708fcb04148838c03272a2c422c2c56d16c2161432386430d8a276476246c59fa22aba2c2c105102a211442791fd0fd24cd222ec10510c21d2c0b880850fda257477b9229273e15ec1db84a7220e11b4583845b08a6115c3d243418afa219a174ca3708ba0d0450a82e90b0a28f43bf8a388b0b234c2c24341946e0ba42b9834105d2117436287e50ada28f451c88bd0c86290a45ec1050a0e25323f2c0190d5e218c34d858711a623dc375958702a626e425f958b0fca04bc70b818d0cda4ee435f84731206348c1f141538326054c2608cfa8d8b092c174434197c211745fd82e9142a1b145f986a9117a2ff42e28340917b117445e8bfb0d520ba450a86c517e6195c97c85490c7616f41a048bd97c20ba450a845d0d8a2fcc45e8bfd17f617143548341895204142d582ab068122f6174845d0d8a2fcc28384a9173215b468b857b2ada203c3f385ab09a1117622e8bd505d2092c5ec864317b6354c5e9856b11791dfe083889e88bb0ba41258d530ada04145e78b6108ba2f9c60284a90c8655d4914445d8ada2e6c3218ba91945092e00c8657200a116c22e82830efe092a5b0c56d16c1354e00c858711a6562c0d681a727fe0be2141c65708b60bbc72682250d1a0a0c9ee42eb8032161c46982ea917b2f3c45e445d803202fc05680bd08b9345e32b93270dce1a3c34686b30ab2515c4724cfd8cae4c9c37383390d663e8c5854b6197fe2f842d58b6099c7392c5f04ca38ada04145ef894d820e25325eed38f0ab5057e1a2833b02be0dca5a8d4c10ce64f4241cc30529f5161600c85730d5e161c7708ca306b63db4897938f0b0920462c38f9285d70bac40542e9946e2854174881117ba2d4441c4bdd8032135c8bd830106ae26946e493f10cbe198c1c5839129ba08ba5a8ca3b17ae28042558a3d148216fc3558b5113c920e65f585ab17ae33f441c8bf297af1abc9234811946e204450a8bd717d2041c44f8bdc97af289451e814717ad20de2df883697af06846714b518afa28e241bc2b10d564ce41a2481180320ba4357869b0aee1b74abc83370f964be4ac38ee12b161f9432b8369277208ba3e5c0191226163498a86690cae1f2c9ff47e58d5e3b846a9958a85d30ba43f28b5117aa2f5c5ed47e58fca20445e785050aee4afa408c2e9142a20445f58bf1156207642b681070e7a1e3c3f695fd17b9204668b8a1485d31f944cf8de510222f645e88b5117aa2f6c3218567106e19cc17448118fca37944cf81051022345c5f58bf117de15b4321884510a2357a41bc105106e3ff4429499f853e52fa41bc105108a21448b08b0d1802170441b48118fca2d545af95dd10222764a95481196b20a7c4088643297e2d72408c4ab020a267a3f2c7e516a22f545ed881117af2ab415581d90cee2f5a408c7e5102237964ec8bce917b0414422885122c22f5a408cbd10ace2f6c5ea810515262f643218f7717ad)) (q (ReplayFast.packedGroup 6 0x49744f645ab82a605c429382930d5e15d444985b489670a4c82c817086f315f44ae4293852605c40a9833705b90a4e0b88153147e0a4c96686af10c60c444a6857109721a7c1258cc719f61574293943d285e11940848cd314ce356a188c5911dc2064c43c42938c5e285451d814705250ba62c9830c852704145128a01147229042578836841f195c3d492f88373195c9ee93270d221a34452832882a7054c0b88b1d03722ffc0a98b5f041e2fe443f8abb0c8e0ba41498c050b821dec66c85e4852715ac5af84d704962c445f8814717ce15f4257829306720c42107c1b916be2ffc4b8815302e21a7c2ba891d23aa2f9c5888abb0562191c7c982e9041e300c2df829317e212e42c38773264e1e74a7c8c048527300c2df82b10d5a041425789e50d0615ec9938c04841f1a7c2ba91d50672328a0dcc15303720cc437f41b98b5606e443f8fcc837316ac0a98171020a0a4c107837909ae1f2c259856b10be211c422929b0ef247f42ee85e903724b3445d41b983722fba2f4c8d111762ac22eec92111762d52259cb5715662fd45fb85bf0c2207643bd85e486f3083c14985ab02a605c408283790cee17742b585e918d22ac42b884b28bd304145838a83097215c42f445dd8bba2c2233bc10516aa2bbc7c284b90ae252121bcc171089e2d541bc8bec8967041455884b92909083e2d58153020a285433b84d7134a37242bd86490f96051c2b3885f108e214c908929b103e19f43408543062601ec10794d718020764a33420f8cfa233c55c8ab7041e184497484b3009617923e5c357134a3ef449f86210ecd19de50a85ab020a21fc2b3867725a204146348ab68bbb0ac42ee4677820a3ae454145dd956639945fa42938b56054c2ee82930cee26947df891c8cef05c43e587d7107a0ac40ec82c30cee1e1c94d8c0117da53e425c8f88907b0ac40ec867717da12e42c389b9264e051419c883c8faf3c8458381d90bbe141458686111d851f2e34f857523aa2ac42c387d68527054c149891312390a4e2d585dd02e21a7c0a9857523aa3c8414987cb117a051c47484af17ca076418748e9828e0ac408286831cca300245ec153120205c42ba81530fae1484768858b0c42222c47447cb9e42041458282ab03b212bc58685bf28c10a4e7908105155e2a0c2578ab70b7e184414993d50a0a1f2a341c5c1041a1a0a3e5c84d0d6d17760b8869f02a615d48ea85ab152a07642ee8b550b0e26943e545dd82e2248434f81530aea47542d58533117a177448ec6b3134a55e42c6888b1efd22f654a81d909ae1f2e57782a90cee2d6a2eec10516a62a545aa8b5d15de12bc0ec94328b572d642ee87cb10fe2ad43228bfd04962fac0a385aa90ff05c443381528f97054c0b8869f0aea47543e545dd96b225a40a98171020a17745f9856b10be484443f8beb097222ec2b89485161522ee35989a505fe218c2c8888b128121fe2d08be090cf0cd476045dd82a605c42ba81af1bb5054e0a98a448b6b3b442da415382a6177437f83331f9a054c2ee86ff06661f2e55a864515262ff237fcec102e117760a985dd0dfe05c43e58a41020a184435188bd109315ac95c47cb8d3e0414a008561102a213c88e887e8dff17740828ce28bbb054c0b88a3f123a177437f856717d91bfe2ba85211da21a7ca008105156e25ac2f4868f0b69177608286110d4622ec95c45b5a93607220a9c15314490a4e35282ab0b7e184437f415382e2054c2da86470f9621246388a9515660a0c1558ab1155e143c2578ab70bba0a4a424c6430da6257c5f1824b17ca2fdc7b987290342216482e88670f6e2c3c2bd884924412f8e3218be317de2f947e78bf697c73b045fd8bf517da3f3c5f14bfba23a213c42c879b0f6e439c34693dd067248841d0814717d1257e5ab8b5d0342092c5aa8b530683143c1a047cb82a616d40b88fcd0a42177c48987ca8b6b054c0b885b512be2fec50a4cfd866e1b725fdc37917ea2adc5f181d920261ca21bcc5bf0d460de24afc5b502e21a7c19b919e8b6b054c2da8fa3020a2054427911d148121fe5fa8e4b17c516d60b881530a42177c2da895f0f972a4c40587a98b161f2a2dac105102a213c36a8791223a28542da8101256116d60b885210bbe15d4082957d094e1a3cabc887f067249e40cf87cb0b69054e0b88bfb02a6150619b8ec082a71b4c2a08bf303422d640b8869f17c2143c7a2834120ba15ec5f58b0b19fa054c43c454182e21b4c5ac85750a422f842ef8beb028e12bc7f5810125621e1c3c792110e96150468387a89fd705c4290957d0d1e55e43e58c2a97f704145fd8ce397e615ac6714bfb96b20aac0b881050a422f842ef86a517d6159c0a384af27ce2fec8d3820b0b7a17144728bfc9f9f051c9ce487f820a1bac5ad887f17d93d165f9886717c1054e35981530dd51a0e7a2868292bf4b34afb895e9f9b2a4c6384fbf8b0e257a7c9c145028e3e4c5f84c6d876e04046364fb38d660bfc329482d9206096a40cc819105a504245dc5670ac21a7c48e8bf1280222ea265c4cb0181177e2ba84b90bbd3e8e2b58a3c9f2712e44dc4f858ad62d5a7bbc0ff052200d27b6cfb506d53d9e05591b081630d5c0588d5e9e5f16343754f078dd6442c3744ca396be0ba441e4967876e259662387c28bd7139c272810113da0edc2f546ff8dfe) (q (ReplayFast.packedGroup 6 0x28c63078b05154a28c460186a3147d300e5828999149d184630788371676183c41b8611161f4b64549c6f107a61da4336928f0b9614e250fd1f120551f162b98c328cf326645c646118cf218423d8c6e50f8919e6454860f0aee2c3c33692d90546222c2c48a928c23183c336828d25a6047c552856b160a1ad43088a31060e483433c8377205e34543d886a7151a205233cc1a114611846308860f106e4b643368665154a15ac582811f115230fc151888b032a053c0ce8961143e1aec048884f08da1f9c1db86790f8e2e3233cc6bb109e1f9c9e88679227518463088aa50ad62c1408f89610d9a1aec9e8884f0f1256145c649618d46258250fc0212c3a0f5421f4611943a184450f4b3b87a23fec676843e946328bc3088a3096172ccc28a8b1a960b2c145858aa5a8aa29aa548c56d0ad62c5a2c4c1a90b112a365528a8d0c862a42552c6450c8e2cea3d3c7a7154a2f12549cd0b03524eb4549958a869b0cc41a64b8da3422b0c3228c24964b15b42b58a4a88770f447fd943f087519de33b8a6a961f199432f866d241a0a94ac5956f10a52a0e5878645150526b636686c91719258635286a7164920de41b89ad0e4920de916883712c2266241bc8371805260e2b68107130520de30a8c090a0a145c28c8837183930264cc922c980748b42da8dd914791c263848eac834706540d144978a32466442c87b710ae204c3539221034215ac19e833f205e16a424c849724b1102671684091d0a106c7494b518d3a467a33ccb510cf2133a600c12502752ffe288851718152ff6106920e97f704d409b838c97df02ec7da495d97ee1acc2ba8abb0a42072208fc95d135a047a5ead61d26ae1b9a509c3cd0be921fea5e8bee8d071acc80441c19426051c515411f92ba21fc1e9811f12ba0704341487f92ba2f5408f46839152257443f81d50d661a7435a860f17aa17c402b9251079a0adc34c8bfb06720da43368665051a354c37280dd2b1614c4209868314492fee3b086b30c1e4e143758ca517f6130c01783ed29cd2fee454860f0b22354c33680db1d292f563b0860f0bea172c96c8bfa83831d84359856306ae22a43078bd500ae0f3415b82ff03812f5630785f50b962fea08fc95d0c1e1bc4454860f17ee1d84359811f157655e4060866d01ba036cab78fc0823f257430785fb24a217dc5ea811f0d6a14c4454895d10fe48b430785cd07da1a5435982fd06d219b43328d5301ba04f420981010b6a3eaa2a7c76907a6172c2a74bfb8c1e19b4947853897ef0d9c32f938497e70f6c2fa443ba3ba10ea5f7c20304f6096247bcef111ed2fb62e4876897d71f945f3ccd32af92f861c385b68b1316242db487f90fe18542888a5a9743089c13c8f0283832f840e082f486ab0bfc1aa812182420bca049c0931756142c5d0454f88da153c29c4be59d3a013c676846c96bb1a545ae4be185ea2f841014be387b651049554be1aa120a6c3334bdba39611b25eac8a90c1e2e2e2fd83cd17b52d769dd85f696b3183cac649ad9152183cab183db135a17d45aac5cd19a52d4e13d8fe0962302b405e81b2961b47dca804abb8d660da47974ab18c924e123b0c60f26991c1e383885710b2204c3db8760947f06845884761aada1d8491049618a0a20da4aec72516a62c343928ab106c2441c9c2857b092a25745358a2f147e29cc52686a30342258251fc60f0a4a110a4aecb0d0d66441c1b093dd0af62ac43089455157629e4364864312ba143c51f4b0d961a1c945a9c52b106d2c46a51902e961b2c345358a730d462ac4517860f0cda0a340d08a590a1e40ba586d15d1562184432b8a790c86183c336828d0c22515450f8bc714612c2e28a8a4c960b1844a2a8515149d2bbea5e94a704b12aee3088ab7834228c2559c1af0e4d17ae36685ea95632adc1aa8ab322ba1c9455d8ab083ef07dc10a4ab7a2ba183c55987250cda22a455b888b1577123c7fd4ab785fe1c94292812103ee1e5a559c35715652ad652c91e514992ace8ae88a90c1e2acc33682a31aa52ace17f80bb034a04841798203003e00bc7074a3f8c22296a392cb8f0e4a2e3c51f4225844a18fa558c8a90c1e222c3364aaf9ee62fda54ac4b90ae221d2549ccdf1a1527b62b5870492d71a7c25c869892d304f4171814292bf22a43078933929a19b248ec999181123de523850f149523a61b380c091a30d741af80c0919f15e445e84e709ca0f2c66948bd8af212ec3f28cd307ba13b2449c6d708d518a6235862908dd21fe51c850b146d217e012926c90a719b406d94a0908f452427348379152183c41b483da41a16ea41bcc2b0ece21c2419c12f0b6d1f5e0cd80c08ac7269424a8dc88683158c1a0406d835a01b23e5c5671265132e2958ed109951e762b788f683ff0d2c0ff477b8ada3f423b9c2b92ac91bfe1ab8fb28d0746541b846778a1e29622f5c6c9171117a61aa80c089a312a40838b8b09a10d361a68de48bbb15942559445256116d62b6856b17a512962528bd48b57067c43841718c8620ca0a9c1072a3904160b88153249604122bfd3dd06b6195c34f8579112a3f0c2eb410582a605c4317810489670ad40cc819501360bf2149cfad05f904160a98171020a1a7c1498571280212e4293950d0c1e17ac51f410582a60a4c25985ab0afe28fc6388a3d0ad6041436a87911402) (ReplayFast.packedGroup 6 0x16ec768819f067b06b46a993c282232ffc25240278286024c01381110cf2057e489860c822310ec08886a70d924f442b695f90ace202c2c38c1482231a9c35c884f0f123b94ad98047109a1e4c15482db10b21edc417879b0d92190c2e088df285a34540eb853727a21f0cae8856702ce14d4258815f202e1bd419e876d0faa4b14a0894512045009e0a186a7012610ec35c88590f6e215c409811113321ad460d8c0b244255b419d857b0afa1c1c5b3802711c63052088d5b30d4e1ae442787891dca011c426879305520b6c42c87b710aa1f34417879b0d92170446f942d1a2a075c29b8f030f8615acae8856702ce14d42588ac102be405c81781110dde1bd45b2833d051a1c343dd876d0faa0ccc0b8872b07824b14647843118ee408a16cc333214e3b4c6694111867e044416c41438d4e10ec35c884f0f121ad41838589028610ec00b86768b131ad418386a708761ae4427878902861624353809308761ae442b8813109e1d5c37c95b30e0a040cab68acf0af615f475d8ad68eaf1b243538643212227b439d46f9943a2ff44fb45898d6a0c1c353843b0d72213c3c48589028722640a145898876162428283750df116262c485210f5230aa2c4c0930b121a9c21d86b9109e1e2477281011b4e10ec0828a6b0d4e1ae4427884d0f260aa416d822d0e8a192a2c4c43b0d4e1ae442787890d92190c2c488de8dfb0cec1a2815b2ad11be600b86f18de22b7461c46f18a220412325d3cb092d189e8b895d3117a4aaa216d26d241a2d0a049c43b012610b435386b9109e1e2431387c9144d189e35386b9109e14843c486f92481131e676843c885b10b421d84c68c1b1ea440544c78d4e1ae442787890c1a131c5ca86fc8c1b1f245d144c788061a9c35c884f1bbe1a9c41d86b9109e206c3e7804b105e50b42e08643109a1e4c36482a903ae1cec16d884118e2131c07384b123d9050e290899b028604fc25e81a7024910be1998ed2885b024c21d842d0d4e1ae442788010aea148436483490202245c4cd84ed094e0edc41d8bad17322ed466f851128f61f0c31388b7185510b6353843b0d72213c3c488991b4d040e364864a8127024c21d8b97085a183467585d50d4e1adc42688551056213c3c486c91dca490440a80470c8a1f240818b93173e250c5d285c507de10bc9ea460d885a10ec3538b970d6e39dc427442f8c1a12c4a5281bd0eae0772216c43b0d4e2e5c35b884f1de210ec3538b970af21b2421686d312ce2eec4448b98885b10ec3538b970d6e213c3c48ee50af21b2440a8967177e2eb45cc8103129e1a9c35b884f0f124904772804710aa20ac3e6884d0d922f0c4a085c507de4f541db860d096210b421794a5093238fa089d25525522d0a049c6a708763bdc30d811301261adc42786f103aa36d2089c1132b3e042c084888f1c413bde353843b1dee024c35b884f1de333ac7788f038d92443a77bc52506eb21743cb8ffb0d1e12ec8e283749de32eec5d48ba29dbb190c95c4ed38576086419684810089214e42988289d8b00740924cd987a233647604ccb876e47323dfd42f287a04041db8fae8df307546d644b78ace30ba00bc6a70d72213c3c48ee52b66011c426879305520b6c41786c90c861704a16883b03ae3bd439d88412ba2159c1cd86f9002e12dc3df851107810ebe3f28697199608640f783af0e413ae60ef85f8814f49044fd80a7144131f61e68c7c9d5b282c85e89e69d3b1b243b78a089d2747140ce4e85a48239ee0ea95e29cef1e2492089651dc9399630d86f09c9717143994e2d8e0a1dbe2b58e5e8dfb1a9c35b8643109a1b24154947b098e289a29bc6432332213436486a70552131c9e84535809650b42e086c90d4e0aa477281d70f860b6c1cd80e70dfa1be43b784b70a6a14dca409023068a09c49624e15881639da4a0c9411785336670a93b5194a251a4a0c5c51281192e32295ce8b131cec2b0858887e3171432583f10c11332e3f2821929d525960ea81012bc525064278789109a311c9ea45db87de332a2c4c919076e176c4b2456f85fe2502259c56f0b110d7e1af84b281630d4405847a98b0e1ea2392c72519b1335e06b8ed29997143c66b43b1891a0ec2002c0cd00090f8619983e0998f15cc6634a138b96284a176c31f199503de17680f6997312ec65c4e0f86464bca673c6c92961127e02d946482f7018424f40d381a6339a006c17b00193796afd8ec49bb71b34a724dd99dba327a6add5ed1ded170e88c8de487730ee42e185e29a2b0aa464549678d7a213c3c4881b0d9217044b389c6898f170441d84c70e01301e2b38c069a0f15b42b38b1499c715ac62f4cdf8ace2ed2651c56b151531c677a8b9e94870d941b18a428bbf177c08b4c69908a4ae440e86710d4a1a9c2f18b22970715ac5c146118282184469f4c33835604ea362ce7b0d8a2c5a60ec56d0ad63072604c56b1661300e95e8b18906f0aa44c14611828603b40a0443b8c2220dc307852508752646133899096b3069449f4b398d261a5434680ff032f06640cb86ea954b0af45524b058d4e1a8c59c46c58a162c82308c6110d8a02a4056895e8d8b1b1430792d89463053c518855b0d2e3c6a518c14f0ab91b1641b860f15261844362883716b228c42c681a727312a964a68245090128fe0ce855a8d8b22a4307894d0d89)))) (q (q (ReplayFast.packedGroup 6 0x38dc8618411217d153e02a83e28a6f06c46a9453584ce01a223ac47520d914a62948e47081a390a294c415084e438a14ace4921ca10448754069819e0a54970806889db3fdc6258c2d0a12301226cc96127c9134e1c08610899323ec3e744b1807600e400144098812134a24bc8f1092e3cec73844a5894a39c42068e6c894b1054a9d4499a6aa523497c4497aa2210147354475883a419a218d13921ba180c8a743c59e6a1ae2135c26b2bc50d163d485b684d745c41ed857921e611cc02780192ba60244056846123dd07262bb8abb0d66244c5fb81c88477206c41789c7268252020c3c56d0ace30520afc56714c1029e15a8cc7056d024e3528bb0802f005c50781870126005c05382eb1a0d029e21d80170d92024c1a2864504d6057c0c340938d6a061c29080930876005c75680a70476061a053c3c5014e005c2b68a02878b029c0c38521078a1e742b38280878b10ec0c3852110760edca23943d097630ac8e29386875f0a2437440a78876005c05386c9068a190c58c8c0313150d1695c86a50cea487458940a7802e10ec0c385210d92029c3218a8d0477005c486860c814f378408080a71ed5061e11d8187002e0d14548850507b615aca1e856716550d1611d8187002e2a4421d801707b60d040ea856b12da159c080888516550d068b895e3283e04240858e208477061c00b843b0d6a08ec75985050ad630242b387bf165508ee3698e9c830f08ec00b843b030e2c5c3bd8b2084d72a143bd8a86830f061c5d48b12830f09ac36286bd10b21edc42b88130ef6061a138c57329c5061e35286c511de23cc0d092212ada2aac2d4833904d2061c2bd847b1636035c3768bb7246d09ae5d48afa8477005c11d826b0a0a462c30d8be284d7005c11d917107b615e4364843b1cbe19141358271151509ae21d80170d7a215c409884d0fe22154415884f0f121b2411d8e5f0c8a0f6c2bc8341150e2a044628c470d4a12c45478aab15060684ae8956d0b8a0fc429483ef04d616a42c0850309321bea1a0c43b22e20f6c2bc8271aba609c4080810902163884acc941e84e309c42d3423b802e1b2421d823b06822cc43218fc525710d0628785190682190c59143418d9204146d381011bc108ee00b86c90876397c3218aff16622c8c35a86a503422aac1a0828d165a054e42e8f7e814f0edc6344047a72e2c6200bc0170d4e10ec35c884f0f12011c3e48a50808f0aa421d86a72a3a040402386b9109e1e2474240478d4e10ec35c884f0f12011c00b82a92b66547408080a702a61f246128521122e364a0a9c2a908761a9ca8e81010d72213c3c490bd0f922b1c2908575122e55f42768ad92816129c1db85671082176463440a7802e011c0a980a7055210ec353951d020256cc35c884f0f120d145738ce318be06843e48aab184a08ec39d8c4318ae245426c43458d4e10ec35c884d0f260aa416d90bd11ba2b845d48ac71b4e125c55c40a78d4e10ec35c884f0f121e6c42c87b7014d054e00b81531789058e35c884f10a2206c23a4153802e011c554843b2179011e11680170d4e10ec15481630baa1a741a281532a3a0ebc2bb804728023372023c6a70d7221643db884f0f3656cc154951d008e0cec8c8876306e10ebe35380170876054c35c88590f6e213c3a295b303aa0aa4a8e8163068a041c60f922115560ce419d828d16d60ccc1308085011e32f40a294e9199e1a548e74153802e058c1a282a90d4e10ec0a9434585521a9c21d86270a0a54744b2891882c7005c15486a7087628cca8e8163067b041c52841638d4e10ec35c884d0f26213c3cd881b0552547408088512b6607546d384310a42245cabe8f6b094e0edc1ee83c510820ebc0828163067a17646218b890a2220920b1c56702c60d145bf43af8d2e0ccc85383ae88630aa4353843b0d7221343c982db109e1e6c3a2951d045a41640829061104a192c5c3415382a62e9a1e2c6cb0bbe26f41d7433d887631a423a8c5685db578c1ed95d304e3078400c41bda85a520481182712585044e3488fe505da1ba2073c5671899024e2bb862707b60c1c0898f6a802f039c00b86a7012610ec35c88590f6e06f428288711226067c0d3833c837b56cc0ea85051b5a1ad47328bce828714642888c3a81cf005c073815f122610ec35386b9109e1e24772810105521ad45a8880b066e16342c38d93294216bc7db810f28b204947c7802f003a0af419c8091065e02ac3ad40e78286005c353809308761ae44268793109e1e243a286c90d6a12942588531055256cc77282db03aa011c18383c501ce494489984310d921a9c9e88645037912c630d87691cca173493e854e894b050c00b809308761b2411686a70d7221343c9884f0f121d1435a82a92b663b9416d81d5008e3994298830701ce494489983c5037a10c62da8c1d07de15ac48e43c58d4e1c2486b83391b8e081c7b3906e837b266435386b9109a1e4c15482db10ae204c4278745149655b455581a1090a099c2d4864b0f09039e772869d0baa17e4218912b0d2616f434687c3121e039c1cd90d7078a06f452587bb27961bba218c5f9225616f426487c28227044c239433f895e4f520a1c43b002e009e35386b9109e1e2477281011cf656ca00bc0930876050c01385050d4e1ae44278789002e287c3e486a70d7221643db8577130e) (q (ReplayFast.packedGroup 6 0x75c1dd882f10821e4ca1684ab095a0b6c37a81bd0eda1f5422480a109064b1431647b18c861b245488a02842f32ac10b8c7a8b571cc40d486430d9216aa398c33d099b0cc41a89119233e1a1474787b10dd10cf60d486430d920cf439886a7109213345254731867a06a432186c90d6a2a44398877b962e3acc3b747318c86188c4f6433d8e620cf2266c6a70c861b2439d94f1099a20ea19ec1a90c861b2419e85aba17a16ac35382a91092487456045ab95162ea4542433d8aee021c0d484b3067a0aa464587a513de21ac4e0433d867a322c0ec82ab0f9e34649e0433d9a0e2a2453f8b99150a353c28285aa835306a4433833c8e671af43bd86b8867b06a44cf833d141d1cc62bb94d9068a14dc9ef433d8d4e0cf4a78457f916204120d4c1a90afe42f44fd457f8d6a17542bf86570d1e414417c46c595be2a2c566833f15a90efe0ec8647077d06c619885770dba1a1434583511bfe3afc7e58e8f0dd238e431b81b1237e11ac1f5838e83531b140d4899b0e6506a60d48a0f0e622b1c2b6921f13811cc635385770e62213c54b41a9922606a254bc6b710d7141495f46c5974a1b14399d0bd158e2ea457046c58baa1b14353824b15d642f47b789c10d6e2a5c399884e8d8b2a441258b150d961b144e08b9910d62c6a5d2c577257e14145d28a0f0d4e1adc42787890e621f245634ba5810e06a65d294bf03520e0426a4ba5ab1615dc32b94bf2b06162c44a829b018112ce25985372add05c619a829f02e12e8e32195ce896712cc4898577112a19a4576845311150f8622d80a307c21a4c319415f8ad6057a5cfc5670ad62b525ccc9c115092c5658a8ba916551846018815485770aec3084b978a1e269a5cac2b50b392ae622281bc82c7397c0b18c6d0cf521be3598abb0cae4014437459da7c648e42ce4671820e0b242f08fdc8cdf0d8455c416382c619c433794d2867f16fc19f467b9bc219bc33d951c8e830aac26846118ba21d0222fc4b908bd0d162bb83448c030f6c3004113839e044a1f8c6a907e10dfe368837e82470ae409143b18d260ec22e7c5cf0c21016625d8058972732e47bb480b9226202a5c3c31d1c1d018e02680628fef1b2c3fb4aa580522a92341c3570d0515fe802857e89a315b42684b6782fa38422ccc57b0b312d960d58390808f011c72f45178a2e27025aac21d198a378a10bc351042e24fc9918903168719749ef4b3f9076213c42683b72b292cd617f834b03cd05c69ef864902e12cc617f81fe8bbf1a7c2ef4b139c62102c8574b0fabca425a585c07f0106156a57fd1d91be12bee34e869916aa139a557d061155d2b76669888495af1b343648b6a958712bcacb496d92da0bf255cc65727092a3e7c39177297a2a3a554d5011d9d2a3e7d682f28ca70d5c3598652950710e42dd49c1820e270473786b69407041c6f049ed820e2ea46f086c91669268e08394450f91266e19883510371210e2e293068a6f06a429b43d7a1c21f22044c0cb0111086e199821d07ad027622d8e4d013a086c01a866b2766505407d8f508e3f077438f884293331b6c130498b834e06b4166483daaa620f24c3c4390a610d3623f8e4485270a4ca74421f843e0d324b6d4bd2639259e30793e908752596aa88e1c82471acc091494f881210fc082456993ea15a44f7490980fa24224a2d2db24990046040801092133c144844011915201f40084941929a52fa486c663121907060e08a2a80230044484491d84a602342eb44c7898e4ed2474c36911d1048e1b4812305f924568e394710c7d243606f8d528b0b27d44f889eb0b0a27ca40cc8190f9d23ee240815485630ac4a18420d841a3d647b28ce68e672b0c55f8ac5153e1cca477c8ef1cbd23c6a568df691df1dec95c48e3895652aa0e0c1c1273a28a246fc8df16521aa459f48df8d561ab4624426b98e609aa462c5670ada29220e6c205231e0734472450791ee29c452f850714a50de60d083788b4b51d42d248bd8c362c3a45bc7e52af92266307936f0875039e2b580e6911f16440a694ce8bcb0fbc2f248258cae20949ee453d8d961b345a243af9dce3d6c0014209841251ac1d741ed8a7a07b4374488982ae064c0ca86ea904b4d8437347cd874e37523e1c083014a2bb23dfc6a50d4631023ddc5bf0c151e962b68567157d1e76263846a8a7f14fc74d84ab18151dee35186a716151cce2df87328ec70cb437d80448eaf37747ec841d13451cae1e889448e1302ec11386fa8e0f015402691b88df70c9c0c9832c884b10946e0464ba91a19921fdd1c707f600cc32546f9aa462d0a2f2c5bf0c1251242f240478e76011a325c5cf0c951bbe74191590822455233cc56d0ace30622afc55f23961e9233bd1571d0210448a943fb87f651c48e380bf044911d623a8e188c97545431d445f806215c422f8eb08c23116432045a9a65e104a215c0d908d910962d48f3e883f422c20890848837184420d842b083e109474346118836184421084191d491846746842722cd162601883e28847399c88d8411222d106e2c484230836107475544239d42108c8c1460d8b9a17e22d4c42708223ce2252c4a50b51169e2d38e3c8c031d7c8b887e48bff15e423845df8aea47522dac5b50c02180c89c45b5a1a217fc86e45a9a26644fc73945a7a1a2104486a4589a2d6458c2148e888b03) (ReplayFast.packedGroup 6 0x256a2d4c69503720c7c47245298356175a089cee917ee044c2b189a51bee07b417e8199038624fc4818c7a87a7186c1e98a9312de2f6a20fc5a908350fd656f950c869719dc1a58ac685130a24a53423d820e2f4207fc107163d01be2de85f4802b1a4c34a80fe800f121c303806f047a0054003931107e9103e207841e891312242948e23081a3892294c411082a4222244d07f1c3e109c840440f8912105c2078e22891341fc2148e1e8697109c20a9150852b14a414a414fa28a39e42089138812b45dc7c38221012a18dc0a7866905463cb4598427784ee12243d590f8829f115404ac3311f0e088c15a8a7f0696053c17f8094829f0cc47c382b504423bb48bb834b0c761964547814f11160e3c4818e94951f0d2c17f8a8e80af015c2364ba583ca34ec5cfcdd714ed1c2601880330e112e669f68cbe8603149c51b41ff8d620c040ff922e8437172410d80fc8ce31f9c3c48ef50ada19c25c2c61910712dee28281c88e0f175408245818b0238d4213840d1c651476706840d1c0d019628e85750d3e0f443cb887119b2046c36e91b90d2e16cc7688707276a0cdc06c9343049e1f941d880651b512dc60f08d5a896312c4035441f883e38a25aacd17065d2d1e19b9605065d2d06a44866680e303340384b3fa1aa44c4a989144962f03542514b1580c201ec23f92929627099c7c84afd8d7e19b24d9c7e1080919464d9865095f747749d893b48ad315a48e682f293f7271c4fd4af3a8e21992575c50f21f516160ef85790b0a334c176473d820e051c39e8ff3277d12068e3925108d50d3e199869d07c21724715821d1f3e173c2e18d17283612048cd834e8ecb23d4a4f876495c302ac054836a95bf186408248f588ee21a2202c4052b691cfe03c88f4890b1cbc93884fb090a583c39f4ad5a5b64722566c18d031e3b821d6c3ad17a92b1e73e840d1cfd194690b865125f12b06214840f1cf92aae8c78dc704b5162600e85888e131c240aa8bc8954f09f490b4a85850e26cc90b49559b962a1420889549543380c81b841120652a6e7938db708223ca254bc05b00c239b2548d355291a1b9a545cb1321590ae615c920093034a5c16444e7ab26139a250c4a113012a261ff948d21392a1e354911e950b3be48068ef91dd63d82540c90304c129fea5e953f064d280eaad803503c22e2a4f6c5cd1d7127963498f9d0fc9269e9ed86e6813b1a742e48f9f013925de55d8563111615ba4b7c091003a013c5c549478e963de2423c3d31cca1da49db8be51c410de636583788aa31a74359865727ba256c373941706d20d847e3848d0aa2164a22fc5c91c990f3e25c943d108e0f3c15b8afa87f30fe492885f48643144c78641eb897215c42e4896b08be0c8415b41c783d625bc0e3494184064b6c10a48ab879a0f7c15b46538ca61b6c559486b8db237f49264849820e294a41fc10715911e4e3c98e98907b023406f456983b215a23a0cbdf16ae1d045e942f383b227ea0fbc6b10d3607dc17947d58ac6164c4d247b1815a115457645e583b2184c2f247938ece251a3bdc5090e611db62b284a90a1225da0ffc2b5069657140ff473392060972398c4a90d5225f229ec6b30a791bf6a7584e48deb0ad41b093e28d8b15e4235464f82b64b1a319c455044918b63238b408b5714ac2bb879c8287050c32745a5888a0edc7ab459d803600b41f1956a8b0b15e42e783cb08b20934238412186d2048229ec3611ba112ce25c84ad8b1e55ea249c49109261bb2241c2cd14cd11263a8863d044600d2166c0331fdd070616695ca82c707043078163067f4d3400b42df83b22e7a16dc333043a0b7c047808d0b9e01f468b85c30df6290c16684550c7d07060b1801705b640140e08333043a2d549b5836508aa25020e0c163002e0b6c22481c102c6005c12589610cae0cfc4558aaa8383058c00b824b0892195c0e0833f92c2058c00b94e109061ae4a8e884f109a1e6c25686fd16f62dc45c286cb067d12b65798b331fe216fcacb44838a7a576c5a38afd17662ef45d581470b7e12bc41f89e5100a15ec2a284451e9111261a287a9264e520ca5f433d85be16740478d1685b7058c00b82db0496112485e84ad09060cf435c44ad8cae3fec395866908aa036c93685a48907175408284830a32308a241c163002e092c25686cb090512b642c87b710ae204c56a89a71545120e42c87b710ae204c4268163002e092c36289a715022a8c5538aa1055216fc3fb444985b61ccc0b182db002e092c85e885710263dbc2c2424ba00a195c1258e4d0d261a3431993dc85b7058c00b86570cd240142ea83bb0a5655342bb82da8777195c0eb866485b721c441e89d90d1a1ba20ebc6b50c41058e0b181a98ec210ea0b1c1d70d3e15e48ea81d7163a0b6c0eb85790352190c36490bd07761a9c6518162877706a416d90bd03ae190c36483bb10922a6a16dc1d70af21a7c8ea82da877f0edc63743bb8b82190c59f86b8867b1a9435383bf150d0b6e0eb8b1d03ae15e40d485c10d920b6c35382a90d7220ec42783b728190b6e0eb81a90af2021c85e862319b22a1c35286230d6a17542598d930a0a1adc427823b0c920be20ebc1a9067a1cc42d581d70c861b2416d8b250e750b6e32186c90d6a1dea0ebc22d0612170432186c90f621a9c15486b9234620ec427884d03b6))) (q (ReplayFast.packedGroup 6 0x1654038401388ca04d2006c0ed2515000686a800d21ae00042cf9055024e3f5486a800d21ae03a486c84ef0806004c86884f51c7a1f2c720853323a2278c81085551c76434a01bc4950181004e01b90cf01d2004c86c400181d2436401b90cf001a435427780a501aa049c7ea800108fa11e423b90dd21a2434c21a820121b61b1c32d843b14e1000607490d9006e433c00690d7000213d4868801387464d5a000c0d5006e433c02a806700264344000817d1db24082009c0e921b2063c01b90cf00aa435427780a5074610d424890db1c7a22a406880c104c6396c81080ef27263a9c10f80348003003486b90d509de100c00080130e1a32dc71e4013a4e21cbc1f980130229035686a905501aa03a486c8037219e003486b84ef080638f40048f0b194e050438b81990fc221cc09accaf21a5002606a80a500fa49ec23290d300f611dc24e87dd0fb64a843e983f722fa0024849844b251e093448390c911a6106486640e9a1aa11ec00690d70b2e13bc0749055024e3f540a48e3d080604d20a4c4f3030a1cbc4048ec90b064084299844c826b034423d8597263103a686a84ef08062ecc71e40a182921f7201bc00d21ae435401b90d90b2e11ec71e8071aaee1c5c3f08868806f019c277800d076e10f40119356801b43542778403014a141409a812b20aa38f47ea803721a210cc21b90cf21b655dc454870d0e2a4a843dc8783014243640389021001a432443290cd1922234c86e40a1aaee1c5c3f0859b08f621a2038c49103f2065466690d2801b55dc38787bd0e1a1cbc454803f21a205dc02d80d5014a350c03b80e913c649dc3568071001a1f4486c847d08ee437486988d31c4e0eac86682cf01421bcc0da803500a60f0c84940a187360e7496e4071aaee1c5c3f080a504c6028403890cd162e166c86c84910fad01c6052826f02ba3c2c124927a806f04d482a812b1faa05dc71e805b21aa0354277840308f2001427d90d9042210e486d88a905ae408403b843f252600dc864807102ba3c2a01bc0a5006e09a486e88d3219901c671e813520aa04ac7ea817721aa0354277800509f64364108843905ae408403b840301d2436c1db84f909fe14bc28280671a8601c438692710e5e49dc9479093007a0acc23290d285672c941cf8f31093e17f4159897d0e0225e4529443f829238f216bd0db1c7a13bc20181f9032a434c0a488a9014a1f7458a82630182125443690dc842304ac7ea813520aa435471e800509f6436423c83e501aa13bc6a190cf087e00fcabb8397274e183c386870f25421cbc16b9021042207e423542d7800a13e427f817700b6035403b80e924ee1bcc15985c710821f8c3ca8d8905ad13be3fd84ef026a4152277ce3d09de433c86a8bab219e4354abb87170fc20334ada90d1238e2f0a277c4ef0ff7019c86b91b3179d13be03392510b4e041429883c18c3253ea033c101098a435403390d7177613bc868892d1faa2d5c71e80d107820e8c5d88141033e23d428d87f90ff61cbc38989e3194e45f47a1816891eb13cc47a4bb189de43441e083a321aa019c86b8bbb0b2e23d69a790d8878338f486a806721ae2eec27790d1219e50f41e095770e2e1f8447a8bbe925b019c86b90d5125a2d5e2138e3c925b019c86b90d5177613bc8688b5721b2165c8e3892c96af4d44a1e91d6925b434c86c8ca117d23eb449647cb9c822ec48e8905513c6113481044ef80ce435c86a840d1776040451c84f109ea13bc86c8fd5024e06649ad90550b3e258c3e58571020a1acc1e747cb97d214f43e58b569777019c86b90d507a2433ca1e843d1c7a55dc38b87e1078223d45dd44e188f6165c9b943c18b3e165c82a91e121b1019e29290d509c2433c5d584c51c7a00fcabb870f0f7a019c1e090d107322efe8e390d2976b2ed43874483a99a120a5dbc47d08f6437469190d8976b1ef40334bb3831601c25d8c4f50009265e2cf92a307ed106602d80d3132d02965da90d71c7a029478580d920aa43542cf80db21922ec420c8cc10e2a1c5c3c187e110ca335c5e240a5814a02b45d880ab176641545cd90c91c7a2ed486b841921aa329c7178717045a08e411887e12126431c98593d721ba18dc5db847721a52ece71e8039176a435c5d8841921aa167c1fb87170fc2106486a80c30152059424e8f8108ee2eca5dacbc91e162efc8688e3d21aa11e420c8bb49793106406d8e3d2192330486a8bbf21a211e420c80c328e52f1686686e521b926ce4d98716977f2ec486a8de9177e433a5e1c97321a52efe71e82d5177733b48694bb1a1aa02b405480ab21b211ec5d8859b20aa240c71e8f0b176f106486a8bb5818651cc6534bb1a1b2435423d841917621f749508bb52192036c5d3cba71e152ed620c8cc11c792ec620c90d50186127220cd0d5015a100c5d890d708321034867932521a12ece43990d29763169c0568bb12762433a5d8d0d51757107471e487382ba408407788729223384c81040c99c5e03241168231212624448634ba7994e38f25bcc6af25f24d8437449978fb2265a5b6d24f276e130a598c11f21792b7e36988cc95271424a8b47f395be1fcc91a8a9295bf1f9c2678c2d163e392c5b64ac7a76619aea75866a952730440c88b7894ff2d846f886e892df115423747ab82f205fc80146778956041c7f14659843a) (q (ReplayFast.packedGroup 6 0x5f665f81d1197a27d45378a57149619140be41d1944e1e9c4f58a2902fb3fec35485e5020905e653c89f914da29cc364856b0c59050636c868b065900ee0a0831b0db200ec22d817d033a32940bc813f03a221740f99043068e52b20f9c45b194a21743348dfb068e1a620e8c03b08b606742c881410db200ec22d817d033a32940bc813f08ae114c0e882791cb107460408227003e00bca5686df021a03042b986691736036c23983e308721acc092813c828300ec22d857302fa067465281790c1e04fc99e8ec10dba39744dc8c3f18520c1c0a08d2a839f15b44e0417d8aaa06720bcc13f0076116c5d081d1039e067465286650dca1b7c19486d90d3100ee74a8573027e2bb401d85730dba0c749d984b909824a2c09f868f0636277406d80d90cda11ac314860f0c3e10e454181410a0e059680e8f7d02b6414a01dc03b1d29057663a9623192d00ee344869f27660544945813f064615cc34d808115da11ac05580c301b60364045866d0076088c0ae803480771b641c7866d0c1e1a1434d869f0ae6089c01983e3080610e4541803b02831c145cf8e5511ee03b201dcd2d198634346408d291a6a34dc01d817906de265a09fc5730666050409f8a310dba00940b2826104b202346f8866882cb04fc2b983330dba538c0a08165049a3a520b2c0250d160ccc7aa825d0e420234469866882bb0f1c310414985e2085209fc141066615cc2aa845302921b74199868b004a3c6ca74832d16c2023409f41498282115c229855501060ccc017801d057a379478d832d16c2253404682610ae6538c6e241418ae62c2c1f0819d0ae60ccc8ef8556827f0ccc12e826108e6086449a413583aa2062093c6ef1582454420b8e7e823310ec41d411584d60f6c2bc852102160164313811388e6024487886c4821f1a941ed889915d611148f740ed8342405c35e83391aaa215a074c1111162287a070c6a3078a182a051c4630145035649f81ab034a354c9ef40cb853e0cd41ab8563134a1acc5fb84d7127e063c0898732819318649a640c593fa29f45118b9f061d019e2e48a7d0c8a1b241168067018a1a546fd8ebf146a172419c86e501422d4453d86ab0b9229f436485cd0b9616f434988c10db60c642ac8a690cee2f9c52940c58d1a1a1c34986951bf63afc51a82a914f61aac2de8fa9065e1bac36d81450af602942c38a5f14d212bc2b39208814b0aa453883d9243a4b2467c83b314a5019e165868d00ce373418340678b9229f43228066814329f43648e9114e1019e3468735146a1a1c34982cb121e000453d86ab0b9229f436486950b7a1b9c37483391d2229c42c38a5f075a29a403384af0cee17b49af8a53020207ca038c5991d9646d2033c929086100260578195002a00d2000ce3d0092100c0008f8100764354068806b0e2e1f840048bc28093435400490d30092433c1cc8e3d01a2107438395188093494471e85a700023e0401d800921a6434423f90d501a252e2009c86501a61df2006c9b32aed002686a800919da4342004c009219e38f4abb87170fc203440048405219d002600680011f021194785800921a24354065816502c241548108e3d0b4e12c4386812f1faa121408c90d8801b00047c0800d1e16435c232846721aa433c71e95770e1e1ef402490d10f3a471a006c00d21b20004009902111fa04fa009c00102c23e02006d0d700023e0471e803b09c24352004c433238d0006000807100123f5407690d5001a38f405080c4801b15d409385ba8013435471e8013001a434400490cf00ce11f471390dc80270024867807121ae004c2108e3c8027043c00980710281004e00490cf00e200040528d41002643640c785ad21aa38f405080671e1611f493d90dd268637c494586fd00c5004e009902100e2435c000859509e63b2439c91d10ffa1c4c28d84c51c7a329c062d28b1e15004e00490cf0026436471e90d508f6019a009c1951c26011486985330012433c000859521aa1d9471e400d8012433c03890d700021654203800d098a15d427280f300263f5427a8f690ff249c439784850452278c86c891121a5004e006800900e2131486790d7080e049c82a8e3d007e03345da806a801b004c78580c5001a3f52062c07121ae0024867840707ca13d421e8a388027000446c8009a1aa004c868807121ae103406287dd254200248698465174d031600990d100e2435c20684790002165471e80d10939002603890d7081a00042ca9291254208a427884f521b23f5471e8127194e41540048f0a802738f486a80131e160354050c07121ae109c65387170fc21c3c38d80c50002165424e847b08fa11dc86c90dd21a6384c04180c9204243240ae8bb720a9004e03890d721aa38f406884270142004a06ac3a300e2435c000859501c203b40778fd5204205f406a8f0b21aa03a447a81150e721f8471e8013a1aa01c486b80010b2a0344213801281d3100c71e80d10142004a06ac0ed1faa03bc810817d00ee017401483a300e2435c05280d5080638f486a80c5194e1c340ae872f20aa3b2486c818f0922389c06090dd04c64d8a06ac0ed1faa03bc810817d01c201c486b88f5022a47443898e3d194e109c86a4071800215dc03880d508d614ac8e340d580e210cc9284071800238f42ca90d121aa169c23c80d1093a10fc3ee40678002) (ReplayFast.packedGroup 6 0x53dc1a886630dd9053eaa785f682930ad414941418b161634445404982820124489958b068a55bca50814912ee2fdc35992cf250e05920a4c1410092562c1a2956f034e4e1c1ef94a10292192462a8668829305246dd80490282562c1a2956f0c32069c9c385f310e2162c2bb869d0dba2becac189130b2a059437186df0cd213541838017227a2cfc85b91391cf2053c1a641658282562c024956f294215dcac1858b068a244c0b286690dd2222c06d947482cb01240a0958b068a55bc0a48619034e4e1c1ef861b10e215dcac189130cbe1b940b241a7870a47120b2c60f0a0a15ec34e83b707b60f342f681f3054e22ac68b88c502ca19f433982d10d6e213c42a87e71056069c10889c1148d08468f28fe9149d069e51c91e5095e2f420b2c11702ca258435b884f109a1f9c42087f1034e133ca598a4f07de17145ec41f3928214142bd86992a82129c8cd92db0eb60cbc0b289610d6e213c42687e70fe2069c28088c5099e293c1f78a36834f291c2b684ce82cb29ec33c88df0fe629120a4c1412ade15dcac1958b1226012442941418d3a05040a485f30aee46e497686dc82a31a94761414982924b4c33685b10b5e050434e815117c248320a8c25129c505260a0869d185616b43b3866d070e1b7412895568283050430c852d286d05060d781a7035a01240a085af0292199430d935502a24e1400b8307094a29120a8c1ad034e05040a48669035e1ea4a3a41499226354a0a0c1af0092202a095ca9b1542058443b4049abaa0124095898b0cd104ae34e85770dba172487380490aee1a741c385c929924832024d4bf0b921a742bb86dd0092095494780db0bf20f7c04840498b9253242bb95d512de0124ac180c0809315dcac58871237237a4a5f85c90ed21a7436e80c305420a8c4ad8657269a484c2f994bd0cae188c19b866f063a0c5c1838049152e126c792812b0f5609cc0a08149215e39b47f38cff26f905266ec84870c0e34020a0c273228a3fb489c903908f20b4c5b3413f8b6216b46154133968223b2052c3db07a21882050c08b08e5019e2da8eb680a3028451a403b827e15cc01d81e529c6092c028819d147e155c18c8ff480a315cc01d813f03ca538c02893b50be64c4c33640518af6019c2b9803b027e0794a71869d13ba092c927898f194a01442f78619014a0ad4632405180a23a2c5a34067827e00ec0f2824b249e019c099898f033904ce2b9824b0b0e28fa033cd0b0be64e1a028c1c3174100ee125857300761a744ee94e3027e01440338151063204cc0ce8ff50aad04ce03f8b8b0c3215cc2bd8dfd0b0e029600b8a1114fa27f451a86c90c8a0292033c57300761a744ee8051002e04fc51f81330282284403389fc828315cc34e89dd002e28fc0998a7b1cca507c2fc83b7142229f45228a530d921714154856d0ef6297a099cb7524261b946e140518ae600ec34e94e31cca04fc16582b500a24c6c63e814107b60f7c0a4846f15da04cc3ef80c301b6161c1b086b30a7a494433693af179e14c417e85ed02521a647798553036a05947508e491c1a3a7c74084772715059602d816503e643a487290df20b6432c03d847f002507ce9be826704e644420a4c03b02820f7c63e857326361a7409f819d131e329415a83610d661ba47cb8b54828300ec63e85732636538c09f93b50bf21834229819d131e1a341af81410156089caf9414191a203046e192fb132904ce58591290ab6155c01a831d29d5014601d94bd2be6441c34e8dfd17ee1acc10a403b80760bbc0288457033a263c6528141026636ec4ca835d0291072e4f381d9141504ce3e2857300760bbc028819d08ae263c0a089dd194a114c09f81cb03e6084400b8b9f0b0e1abc382817919da526c060813304325434905860f020a122427e80d901ba0edc2b483211e0a27da10cce550e0a15ac00b8b9f19da05e4357857b131e1414ab6880f0fce489c082821901b21d9c239860f076e15a455a421f87c611ca10cc75708ca153c4aa413382f2148c293810523664d2c099848883e700ec1778051033a115c4c795f303e61f142b9803b05de01440ce8457131e05044ee8445027e072c23982190dca0cbc5aa82bd07aa015410f87671145087e10f8307202a3bf40b08f74843f03e430786e50c92041409285810d7e1c8c50784c9141508662b981f308e600ec1778051033a115c4c7814113ba1f1436e8ca508a604fc0e586690cca086406e82010dc60c5434c9345043e1be421c875d23ee300210fc307244a1afc2c0810484330304a3a90b9293507ce3e2803b05de01440ce8457131e04fc10881f3043219a406d8ec5012108663729543065d0846028803b05de067422b898f2be507ce09f803b05de01443e28573033a115c4c7814113ba072c0f980db28ea20a43318201a51a0cba0f9c13f00760bbc02884650f8a15cc0ce8457131e05044ee8ca5039619b433486e516aa022c026829103a206cc2d785ab07fa160451c96171e95074604c813a80a304fc02881cb8ae61f0a0becb9f1a5505e638281a11ca9014601d813f0ae62bb405580511b76080c0e58c0d06c21acc843886b065d014609f803b05de15cc2378aed01b2036ca7b86692ade1924235866d0c1e01441db8085158e05140bc817d14d629d451789f70ad6251c65e417d82fa1d1c40e952713f5))))) (q (q (q (ReplayFast.packedGroup 6 0x127e4ce84af00e601dc03d85610a8a201c3d18df51136286a0a1c07700ea229c0a1849f127637d43cf87a10ef21d2c2b58cbf02de264c080888509621a7c2b891d511c112c603a807904820f6c4f0449f866226a403b8075240a264c08390ff197d050e2b586af00ee01d4924849f028637d43d0874b095b32fc44b41438d5e492403b8075124a041c65f92190285127e35783050e69050e357950b060a14bc39a891f124a050c495449d929209e44a5449b9662058a1a9c3530bd1121e2b991d4890b170c308832a88af28d40d08a7088a7080ca53860c879f29a452985dd14450e2e54e883f2b022b6a1bac2a3297d071666486dc806f063c01b41c3838a070c47d91e2859f104c928841a83fb0cd41c582451d79050e284923c8223276475a40f39c12411c208904080c714140a18063085e03cc28881fd0bbe04420fecdad0afd03ce2828063079e058c0798dad14b103ce21780f3066a050c088c04903c903ce0318fdb0285018e21782cf01d2050c079850b05be1a94031843b1dba050c35a811081e7050c35a842f01e6044645884ec81e70b3c2178453028610bc0d780f3059e018c282843b0222058c17f835703fa4afa088c11113420dd439d8b2288a7190c074442f802e0f3e5bd814286eb0bfc32940f382861b2c364827901e50b7e13c913a859f01240a1c11b11ed044e2bc805904d60f6c085943d0225046e08d850506e9046e08d810100c610ec557867b0c8614143788dad03aa0b3c0a1411b823614642878da71471046e03185050876046c7b5826b155e0edc8e6845285b31a949fe41158d660ccc6148361181a441c0ca8aff0dd103ce61a850b182d018e07988c5022a175403182d90a2210ba16cc11501e6018c369850508760b7c2e085670502016408c86b9076e213c42694471e2a1a5c85e959515960b645b7411581e6018c1e784570ace045461844578ada301a1e7c0f300c614441e78115085f336408243cf8092061a16fc567186903ce13c80638ad62c942b0850508760f3c25b86a50a2235743cb83d1023603cc08086b92a3a213c155878914360b240ea84731b5a018c073842f05bd0f3e59285610a0a10ec966942f287a04041db8457155e0d248c58faf08a636b41e781d50d42260222bd43f1649114e6138104889b3d8c423443fa69a52fc21c80db237110ce2c695c12b0510c66a980c10dd209f433444219466068453743e587ca282220cc27f154d0ba635782e887434abc50d415b8742056c958441794260b32207c02f0052233c2c4440d84ae49ea203cb1d07b64dbc00b44058c9e26221fec11f0d710fde818959516490fce9d7861d0a4e2e1430c83f9024e53ec9a68139081e2adc1f286a90342289c51982a909521f24364884287cb06844ff43d5833204f21e6c1a1020e38143f787b70e9a1e441bb83730f661c0c16443c79af23b9202fc05f0e7d0f166d88aaa878715dc3d8420f84f2083a141c03b05050cfe7d0833e87831594ab042b3a2e20aca1d9c57309650eae2b984ac873f258446f41a3834635c21cec07d12390e6e040890886bb142c38843018ada268a093c35d020a049c087830314020aa41fa86190a0a0c042fd83b71305049e0ea835d020a049c1cd8a0124821e3c40982a9021e0e740d0878b06723b842bd956d0a0a0fd21cec30514490e6e181810e86bb043c19fc3c10209049e0248a3c821f043c51e80490209043e2ca8a3d148a0cfc1ae8579020a0f6c52086a30d72213c4268789188e049c50a803b1476043c51c435d948a28f45d48a36867f047c50081051132259c1ed81d527522462190c03d0c0a2c4a093d2af2b2e0754a1040279b8a0552004c61d004e0c8419f83070c9600240938293064230ec01389cb149612a4357950d1dc20c3409b819306ba17ec2fa81e1167238821aeca4b164a2ccc1db89a2824f0c840938b2514960d7435486ab16410d7650d8a3d29c20d72099c13327d10d769a6835d0b8a29ba1aeca570d9a12a43bd9597076e1e1c6de85fa824f009c190833f060e149c3134009947a009c190833f060e002490986e5024d00260138321067e0c1caad833906ba17ec2fa81d503c21a342e586c129fa14140988527026e292c770857b001250645b88a1b0e824abc3c387f107362ccc19d8bbc873728b4a8b833b16410d761db8339004e0c8419f8307052618749a6950d1dc22c9452585050af60d745998c6318760aa436486ad23ca12a43f7897d0f2216f492081d516e90d7641b835c87331714398435d96423b1c543433f867e53ec5384321804e183c30c832114e2005caea80fd03aa56cc59986a30d72213c3c482c3069e5382190c61b0c32183c2f685f314e228f4a0f8320869b3b045254027ab1a1864538958d004e186c30786a3066a3b045258321020e53c45844027ab1a186c5fa860f1666009c190cb250a2e292a18dc3c9024624ca18cc669270a0da44a64317a7ba48e4a5f43158d3e15e41ed8db906810c3e32b895b29c6505c23194bf291203f2178c361056a3ea49cd8c2885df183c96c895e85db03c434a83db1d9d0bae34e91d485af284c50142cf8d462602159c57905d90a4e293950c84f32044175426f994a269a131c2ab15f1094605787d5120108a601d8e92843319746a985911c2d025604a816284231ab433b41f39a320b220b2d107002e) (q (ReplayFast.packedGroup 6 0x3c4c777836f1e1d001603c8075193e3eb476b8e531e323c44017814b000a04e4777400580f201d43c482c5020201cc00284fb1e3a22dc2c9400580ea01e40028db28567059c0a1807300ee01ec03c84651aae40b43209101214616f43c0905f1166245407a86a321fa3f7c3808e5709f200120fcc697054e0b140808cb90522345a0b6c09502d221643db878902ce01cc10e85cf067a059c199807307c205b410e81d505860a9ca0d86fb004d05b610d81d50592040415941698f36059c039816906ee37d449283e102da0d3c4c2416d82860ddc0b1811f02d221643db897b10021e240a1807700f605b40ea82c3119a1a04369854482db059c0a1809507aa2e540b14169912e200403b807b277e059c14188a082cf05b40a1843b02d2059ca1641698286025421d8169139e07e49e686bc83f3018c0a1416983f2213c0b441f990021e6c2bb816d028610ec03b807b069a42f401d88dd137650049df869f1319059e418885102cd05b60a1809506da005c0b4884f10b21e6c41787b7116605b419c8361069a07e4324923a82db05b44598169109e20bc0a1809506da005c359843b00924e14324806303f203b44e741f980f601e4253416d916605a4427882f0f36050c04a836d002e01ec03c89db096217141b08ab10c6102560fc816d012a0f4c0248143024e220445386a728490f4e1e9814282db22340a1807302da07e41e9c163115907e60a1811f012a223426b806313ae22ca0b6c8b50c361da4ac685c907a50256446884f03f212b43cd8095089e1304417879b0eea01d403c942d048205b204ac82f0f361d14262942d012a050c0b1879b105e50b426b834c86ef1d141bb4095828601dc03a8095197e2632262c03b0961130658e84b0895b12b442744b3a482242a256c82f10021e6c0a184ad096250b41a684d702c512c66fa893087ab20043cd807700f612c46fa83d489631e6c6fa8924895b050c03b807b066212b4a16809513764efc760898c895b0cc403b807b136a4efc760898483f312b425983311d82213c0fc87890e8a12c48a0869d13ba213c417807b00f2086c63d846927be17e432485bd0c6222e2258c07700ea32fc4794325870a08a20fcc1430d6a0124198807b00f20d444cd8c3f00c63b0445e8531064a378c0fc9102864b0cc434e89dd0092266c61f803b00f601d41928c830e122c9c11484b0896700ec54744b188d23cf2256c49d109d129e2e28630893b1e6c6fa888687ab4efc49743738f3637d43c4874500ee01d44739241197e0754a0f8924869b37d449b416d8286237404a8df5119105a60a1843b02cf018c35e414382ce050c446416782ce21ec03a807902d2067c0d088a702da1d243bc8049048222b20b6c07700ea3b542564169917e01dc03a834d279605b40b488a70ace15b408088a12876225a1a6c34d11021d1c8fe91410e8e47f41a68881117e1f2492e88971f0622b21a6c8bf275e0d340ec88ac869b059c1a681e5117e1ac403d80750606489c8588efd238e11945458104869b4ebc45f43058afa463425786a907de14345804167917e0c140b3834d028612744d78949279606843a387430e9647f494d87b51bea24bc08a88ff1dca0dcc08083390a4e3b849f89419237a0f5224ec143111a059c45f88a70ace01dc03d93cb03421d0c3a592110f6a4f4c2a1430582ce0d340a1849d022a129c0838305096624ba24ec167069a050c24e84a792f6292c4a184b10ffe4f2a24ec07700ea32fc182874711fe47f43e4430580ee01ec03a830482cf0d3424e81670ace15b44bd4167917e12742b0851f0b6615ec1a6869b02ce50042b3892e82cf22fc0a1807700f637d425987a10202201442d84a70a8e25240b3870b0989127645f834d0d3601dc03d8075093a15d428f94010b6615ec26788070a8624bc6fa87a10e961302267c49d0e9a01dc03a84c19dbe05b224ec07700f612743a3874323fa484426088bf069a25ec0838ee5098b08dc47f44c1a77e15142578974893b225c1bbc07700ea32fa1a6c49d028601dc03a84c1069a246c1999205128632fc0838cda869b0d3445f84c1093a1a6c0a1807700f64f2c0d087470e9a1d2c8fe88170f6a3b9492087c906ee0dcc08081d5051a0ce4770857b2ada1414a17892506665004130854b0a92386c805434d917e09e4260849d00ee01d450d8333098a1e3c3a58cbf0699131613c8ee50f92304c52544c1893a22fc34d8279098a286c48283330981131645f849d0d3613142b894010c5e239a262c49d0286131448d89252796041c3a387e91c0a24aa262c8bf0d36050c1999401096e23ac47993cb020e1d1c3f48e0511f11306a0084b79852152c883449d917e127460984b2893b127403b807504f212dc525449d893a4f2c3a1929b1be9127629988bf028601dc03a849d0ad637d43d0874b197e05bc6098942893f4484835836f22110b8e03980c1059601dc03c8c9f204e240c06d82e305c2212a0a1c14317ae22fa182d3bf100e1d3465f41438286127c18288be896750746fa4305aa1601cc03b8075060a149c259897b1e4624bc25bcb991be912ce03983052a1614bc29384b1100e1e8c6fa8f230962200c3fa89251256247c2be8a93116512c603b807b277e46344ba449f828601dc03d89d5135e542c4ce84af093e149c592854523ea201c50d87a31be9) (ReplayFast.packedGroup 6 0x41c6bc82c6841f2a5444241f98c8e1cb2011c1f900462c0c53280650c2608ac323944d10461e4492e8a0683f308f4032840300462c0c53284990baa079410781f9217d083e01185d5041e079458180650806299424c86bf03f242ba11ec505246508ae01189f2841f008c581806514ca184c2ea81e50806126486081f987de29520f7d50b15fa0e42011c023053e3ef4334865d0cbe07bc29481f883df2b341ad893e8047078c357820f03de008c32b93dd03364be2011c02303c6083c0f78acd00ca100c34d822b24a23abc3368241047a2982120cc370d7e1222115c065080608ac24c852709f908ae01186af0baa1a6c1158b0d251508ae0f1820f03de08e45668065149209045308065077a144c11542418c262992115cf41045608f60d08a2a8457419c35f90788047078c10781ef04722b3405e8065045608f401183af077a2922011c23d004614e211ec22f05b908ae0f1820f03de08e4566806508061754928822b1d82162468189548473064c0ca8ee08457078c10781ef017a08ba107c5d500fa020c454900513623d544de86db0ad6332c23841ef8baa019420181ef0cba199405685d703c62c447278491225e083c236822b04631b6c237422b80ca100c2ea8ec10b12340c0aa8954841f1a6c75784fd041b1afc24b41ef83c607bc0fc81e30d5e526c5fb82e883f3253441e80c083df25347b38903297e08bc7608261059a3dec29c41e38d5e55e41a287a9041e01344898acd2b0e03020e9c6af159a16342dc86bf115d05b668792db0455055e3e481071f3501960328157020a4e845344167a64653da0abc04902d22fc41fa852717d20cfc5e88303160e28e411e8fa682931914155820c821f197c14c866680cb0194087411b966a032a087c6b5021d01960328169023604140ab81630d660d5c5fb8167066a0a7c0658aef0291059e24d89f282af31345d48c1502673b041e88525098d046e024857e80e7195c099406582ae05b408281a902ce01945be87bf055601cca8e40658af24c6c0328ec11ff61cac0d4849b03a62d1455182550235074e0b18bf70af24c6c0328ec11ff61cac0d481d31b7e046ea5f8b730236118446581011971074e0b186b316de286c28780ec82cf286415581a91492041c6a8415783c60ccc0b38b5102d23b040ab8be882cf078c0e98167002d078e0b681a903a6298c58181e283d715dc26541e395be42f44ef8ad883a719bc0dfc16314c505b6093816997da22f20b3c3330d660d8460694bd0291055e5e8823d037d052e31b846c828708c411c9098827305540f180e081fb041c44f8e0515f23e943f740f5a9c20b0a077c58f0b22222a070c685243502d65348a710afa297a055d14d0c0644d204fc0951392175a04ac2a316c901ee0d5843080f308643744077949e2834471830080eb055c0aa801d090901ce0808da6809b02347e04019816a44ca001c1430006213c00c83fd0d4622ca00cc8810286000c42786a70d72183c9a68166800b012450d400380060754002849d05b6059a001c003003200143c48167028601cc1a781630965006600286f502cd000e001814300321e6c3c48df50099006600c83fc800b00141bb8896809b490447340198f12464a002c0030f361d140b3814300e601dc03c804d0032126c03a85c900f60dcc1fe86730d4219d400281eb062624ba03dc745000601340a18019093601d445986a307fa1ae4307840680eb04e404a404d916601240a180730d461ae430786150f26041200cc0952796236a001c49d02da05a4001801907b6079200cc1690f12000c0ea82c902020b0c340888511420016400807700f60012001c1690af2059c0b6878900060f7407e8c47009a116c400877500ee01ec03a8079003101362bc878907ba311c400877500ee01ec03a80790bfe013444280198032090400288d6803301dc03d89b5000b159c2a2400382d2059c001845907961b12001c0730f1205a40a181f90af205b43cd8df51002206c0b3862300ee01ec03a80050cfe1a0415480ab04461f9407095e30032052c1db811f013e03bc00182c10bce3c0476d89b50c6e0c8c2a38f0904ee3bfa077c57900e6059c0558223003201dc03d81d308ca3d7c160901a81c301cc0fc80ab00e6059c1118cd281570aa433f816700e603d40f780ab193e03bc3c08035283e03840a541ef82ce01cc03b807b00f240b432080ef0f0102ae0b3807308aa119407e814b01c200d4077809124aa0cbc05582e2829707bc0a140f5855219fc2bc814300e6578c07a814b08ca006407081ef82c6242a0a5c07b00f2426c1608f8a81eb01d403c8efb0582000a070c143023e059c039802f0576174422481ef11661924070400582d2059c03980050d261f9411188e502cd00160b48789058a0404af1807303f215e40b68167269613ac002822301ea119415981d302950ace04a807700f640d4851832307d6127a07ac07700ea03d477181d3863a3b0207ac07302ce088c3c482c502024d2c0fc80f5029704c45c940f580e6059c11180350f1207e43a2831d064603d40a586b312d9052e04a814300e6058c5f58139a7962712002c1690af21e24162810109d60f440b6884d0566059c34f807500f601e478b84550f1202541628101269615e4275807303f24ec404f8c9f1e2200143c0803502aa074c0c9818916a6))) (q (ReplayFast.packedGroup 6 0x2f3c8a3430f923a11b2128c03b04520674228821b9e36164a021c0430666086c30d86190192012434e825113da17e443f86950d1a098418783ad1d820c1c1b98017179e0d6c4e98a7a84a301241ed8b2500860edc30c80c90436186c1308017179e0942091c2a12b49010e09183730c320c3c6d6861b0092048c5e780c9060e175411683c51e5642d400081b700861c7c73943738c320c3c30d804901920c1c0468373017a0ffc252812686e70c1c3bb430f8c361864024830e8247186c30c804902460c3e1a0853082470c3c36d931b1b5a1acc30d804915222fdc064869d06e6250409384fd115617b43e6801321ce048ca8f816d162204444164373a6361864024861b1b5a2f3c3598a910d3a17544318319024e198c27e8581084622ac2f683df1de606d41c18425011a175c1b4835d8b22421a187c6190092186c6d68bcf164a1acc5488bf70192183c34e8fbb24360c3c444816d04b2097c14686631d5e023c9c285f909fa388419c8693147201946d5810106e61d541ae8a2686e72e745fc8b5f03421daa1adc6630ee10a4e28c85131831035619a827081931a74243886700921a744cf80bf053e3ef4334865d01aa357c1a886e102da516a037c6b3023e03b2002c1d514b6001457b82ab255e1e4442c804916661ca453d8619052600542688b1a800b0aa40ea8a5b000a2d2c957879110b201245de872914f61864149801506b5001652d81d524821e1c94d8005268e4644105895b002e29ec30c94a2800b0754920878f0fda1e1c35682a9000a29ec06489ad0092186414995eb164a2da45ad91e709520edc03787008193075400280c914f50016920879110b21ca400241e384f2078a08dc11b00550db6365936886b7289c2688bae86b30c0c3b9434d83b207e216cc64320610ab630c81a78142012400a82ad003200ac1108017034e0edc02480a1164a0944a8680b904ea12a418042ad844200ac00c801714be543428281a7076e02845028837148d09d60248a0507e6282200ac5052a1a141a008c0a1009200542fb868d25b21bac2c98195002214143608506802b00640158221002e069c5ae80a100921a749db924f0be21f3403384930801004600c802b0442005c0d383b70092028459285f700221a3496c86eb0b26066412894fb0d8204dc00a8b8a84431134110425194f6297c5088a5314fa0aa436483988443049c41c840307f2028402484030a62104a0d3c5fb201e17d49db8e21009e4b64927836c821b4b640608d530cce09f4374402ba75e069c05086b30d3a0944156802b0bde1a6492793b709862fdca538683044209d2015c04917ee02842268bcf04a200ac34e810d0d66113454882d909fa049a16cc2210d3a0b6419b8e6085b30d640248bf7014211345e7825100561acc1568019044207b41a686690c1e2434782819f06b63c1c19c838b13e20b644f5435b8d3a09d21a6c35b015a2fdc02486b300321a74331888b259e1b9c2c98c7d1d2a14e41d88958805700ac80782030d06555c1cd4251889a1acc02482ad069a17cc34e8697187a013c927835901422f3c110825106b602b41b6c0190a710d3602480a1089a2f3c11086970d2a0d34128c04900fe020c80793b307360944aab435b97ee03042eb85632a990d6635980a117ee1a740578369210e16440c7819912820bf41d4835900a6448a1acc695069b22ac2fc432586d25862156c44d0cca0a0e20f812684eb0cdc90d422180921acc00c95f5220e0d841af93851aa600ec8ec41a7809202842268530821b2fdc35988bb134a372417f89412a061f5205cc04914960fcc52340ab942e052452840a180aa00641ed8ec10d8a0c9419b40678d5e29ec35983071b62019c00086df00ef02d4055405587b61a7402a92cd0ae250f425c888513ba21d41c28add068204dc8e4847324f62254370809480a7014c61e40558032015432e954b23dd015633480550dda0dec76040558032069c3624019809217244ad801900aa266c03b85f925ae521c1568c8280ef0f6c00c405580320f6c00c895b0b9217e496b82ad069a15e411080a1054a52fa00cc5c9003201dc2fc4019821a195c909950f12b601242a88ced04ea00648c7805525ae012425a830708ca2f3c0008e731e56452c89984a501710436024899b00e652fc4b2801f005e043400c40778e9e006613a865712b617240248019133601dc2fc948708be320a03bc0490cae484c13a950f0032266c039861b179e256c2a8918f19da1a741db94bf0506118c9ba914b22660004303807684eb195c909804917da14c200cc0490aa2195c909830712b6463c000950f19da09d453d80670c362f3c00c42758cae484c4ad85c9009209d45e78fc90c3613a213ac95b009215448c7950f19da195c2e486230d6a0c1c7cc80012266452c30382750c9a20d495083592aa610b21acd10d252a39ca1a1ca4b157a2b1455685db157d02fe05d80bf06b2197c1a1434d8092256c187948719060cda19ec3fd0d461a9452d432f8d6655e4282842f0cae40149ee866913b221c2191ca23143a126c4f440138d3a2aa2001c0030025034e00180d2863b000c6c442e980064e32171c00327450b260019236858f000c92c42bb80921882159d12d1c2a44da05bc0b704050046aab801084ef162c53f426180920ccca7184b7022908f634e93328457) (q (ReplayFast.packedGroup 6 0x2040b186f1160a041404886bb109e1e244288b8f00e201040b18b2d06da2a344cd81cb00f101c60408163020a01c40eb80912b660d2408082a3175229344e8857919720e1c9ba8af31e3e0fa4159409182c629aa040c0810ade075c0208097003e00cc2b1810509ae0a8c230809115da11b416784df07c5025e6e480810ac6222ca8483548103020402080af0fa902060eb80810106342a040c9a5028201c60eb866c808f2c3c23040418d6a01040238071259a03bc0a94071808e15cc020803b0b1e164412580810f8610ec031807104f22c9445d8163160a019c9e84081866a3d5472e80551aa6197ca2d92730245015602a86e880f34abc48c8af480ab22546af4047808e368c023868f2829011e01d80470ae6475458586890d0a0eac2ac86eb1abe39d4a2d40478ae6011c02a86490dda1b9c44a868f075602c2023c03b134a058c02085eb087609e443c855900c6011c033c43b151a0f5c5c64055934a00ec0b1804104f205140318b050ae610ec35b884f0f36015454695b3039e0d241548b8d0202369c08280670c8a08d41898b8880cf2b9c567809315c9015621d8063160a1adc427882f0f3617ac02384d90aae30246718b83088a0ac49f9862a808f12e459280468083019c02a869d00820cc41a895fb13ba0384375854b00f206ac46a404180c6183c13c8041164a01c406a802b09b2073c4f7807d8c8a294203bc1cf149501c636686c915ae33741bf406781aa006202ac0d5034d01062b882eb00a900a60248a11005229a402080a1000a010c43080728083294ca978849078d00a60248a7107b223040148a53079a297a014c0a1000a010cab1809c80130ab401480050d1a01042fd86c1001203241ed866d051a4ebc0384041805217c42e4869d0d2a1a34020921327b60014336825308d9010634e921b0052001434685c90d26032436d8333021e2c2c2ac82d7029a4ebc1864029805203240028009275e19b414680712a1900260208049275e0022020c69d280201042e4800a808300142fa80a3001500a60028bf28037005400580052ab60324024801b005200b4059848b016e10047b1806700ee22a4041807d0052006c040807f22e203d4681804080cf001402485fb03aa019c20d8077a2e214c2033c8a9124228e44b889630a1e0542020d0ef22f23d1c882904b231242348bf8fb9018e010413681bb030203940bd40438016032400b80490086075404b40438192002c1838017002a0014aad80490bee29ec10286930d1a172c00086eb061a2f540c9855f00ed0056021800500920054087827080870014005955b07da043ca7180f1019202bc05e85910456404400b813d0296010c2f8846c80870754002955b07da0324024869d0bea0edc99b80670d3227940b480b9008654320a5c00504a619b209ed55b0bf611a4aac410f800a38042fb868d00921b6c34992d90cda0a8412a810f0b2208ba087d2d92a0a0432078c0050d2a17dc6f7814b01e2001496c8199126503c600286950bea052c3b380f105da001434a85f529c60edc2fb81d5009204f426f80430a6103c6002955b021e080c96c80c9063657ac1e48933060e03c40c7813a8297001496c80490d3a02bc90d859281730c1c2988bcf03ea29ea038c27500e23dc405c407187e628a2005c333000a052c00586950d1a429c96c80710dd60d9449940718666012410d400b829603241308017000a01240a783650016005696c8592801700142fa80490192098400b814b0bee053c96c933706ca0edc0ea83330cda0bbc1508aa5129a290c09282a71d8206cc00a800b09420c1c0218070829f00142fa85f7019201240a786ed0dd6197499b8066829f0ccc88c8005029e17dc02491d903be105c66741df832a20a20a5c69d1271010e2828635017100160ef8005008617cc0f08245049a052c33441e1800a010c2f7869d0c7a4d4c33186dd08ce09720efc0430be61b6c12b8472800b001402185f30bde1a740ef81e10d662fdc229823d0ae6331c43193430a7108f619e884f0f12075411e82a7058508f6359869904560e74137846c84571acc19241e184c200120efc00504c2032430c804314f600142f985ef03be078430d860f00921a74115893d14362d7c5c88b4f0b8a06843598a5f01ea0fbc11e82a71de62e044c4857d060a0de440686250ca908f65af8a1b0fee08f45c0422b8c32001406480430be617bc0ef81e103aa4abc3c39211045601245e0869d14be168411e8bb88457186402181d5255e1e1c53d80050be617bc0ef81e100921a741158c670b8a297c354823d2b2e12bc629422b8c32010c0ea92af0f1e204c15580050be617bc0ef81e10c361a740d0878b067208ac11ec573198e55ac15b86b31de508ae0248c4f009203d42d1857b210d03d62828601179d001630c80c900860754024823d000a005c04bc45714220aa451a955d1445001611e80970192001402140978c36010c11e80970092075430786a30d72213c3c480f504565754ad985850f124abc0e78af0845714640934097808617cc04b823d0c32075430d804914d2094411582a904c5094602195d50b0908f632c8251054e00ec19980430c3203240ea861b0092005c534823d045754bc1158a5284a30ccc021861901920c1c2f9861b0092429c1a78017047a094419990a700760c3c78d8531016a) (ReplayFast.packedGroup 6 0x1b5c5598047086e198c20180c7191200046b780071af5011e33186850186011c37440c7807202c4331868506fa1ba2061c2ff01ba35d2055c29b00731a7c058803904f61a6c06684030d3a009433181e5018e0a9496780c3017e34346958c811a6a32a469e82e705c2016c6538ce11a5a4a840bb831c80731a6c06680b108061a7434f80d1009a03540128663018e4b3c5cf8d3d059634346408d35195211f405580391a6e167c9b940d58d3a00940f240d1819a100c36b869d0d0a1a2c13e802503ca031c16582f52a820bf4393812902ba037405940cd81a2033413e827b01aa0386342868b260103461c48c8907020e2436b869d0d161b6434f80d11a5656c40f28dc503fa26fc6569391038a058468240d1835e0e041c480b108061b5c342868b0db21a6c34f80dd1aea261c21b8bfb025e35b46b78d73038a33a417b839701a2038c1748dc70001037634d869f0a0d0336012920c8163100c05880e5019a037422082a301aa0b2c01280ab8d3a1a6c0f28b9f01c232046868137026202aa066c0e501ce03a407280b10d3a1a6c01281e5173e34c407780bd019a1a6c53d933b0e3903be342810c81d30394058869b10be039c012954d26ce4c346498a7a81cf009405b40e58d3e0132066c6d905fe038414e829706a606941c640b18d3e013436b869d0d0a1b6434d80cd004a0a8c55981e5173e4b6437f80b10cca1bacad08d2d023a338469282d31421033606680db19da1b5c23740cd9976217c34280c104fa09fc37440b39a3e352c6c18d37019a09cc05940e18d3a1a6c0f2817c81ab0094063c69b060e1a7434f81e51a5602fe0268b9e817303740d940b78d3a1a6c5d240b3836e4dec8be40ab99c20f9c66140a3814629442ea80ab020a02cca858505077a064431a8a2103aa085c17940ab815602ce0268a7c815739a4051ca51164a29bc51983cd14b9006e04886b50056001400a801b25b2421c1b48932809b0134051843b00c6073a026c011014610ec02680771496289c03180ec814702040518a4d010201340518ba914d5028e0268163067a213c3c4866f0146292cac28a1a814700445d48a2702c60cf442c87b700ee0c5a04ec6610c65013613c801100ee013404e811f067a213c42c87b70092028c513831701562e3416f881481571e9485e81868147004404e832f023e073a04ec0770d6a0244489804d078601f62bb86570cca19a42198431022221c421f82ba809b244c03e8bf700ee55e44378abb04f20134060407d80ee024432b87a90dcd01de357807700ea1a3432b863b0cca1154a6482bb200a07aa03bc6af0d66024453d807d012e01d413c904905a201dc35086850aee0274a008679020e028c7f18a0f15f2190c80c409d8d5e1acc03a807704f20244168807d14f6025c82486a115d2027408280a3077a184c93182a9141e2ca43b68b2e81472cf4622821118b1027603a82790a56364a048c011002d01f6024807480ef01d402486af14a61acc0b18a4c80eb1acc350807500ee004400b8163013a292c35d884f10ae1e24400881300fa2c646058ee50122101460a409d8d6601dc0b18075164a1a8404e84ab278901f603b86b3002201f400b409d8d66004400b809d00fb006403e8072813b1acc008801701222ea462640878d1a1a4404340978b7e171463540918d1a1a3c72686df2829021e9f186e127d5020632b80191c5601ce00c800500e501f635986af10c2010a03bc0770d5e294c52f8a7110923e9a03bc6af0d66284203ac6af0a0d019e4a2820880a70834204404786fa134a008c06701920042020c48f008d004604080630082021c08b80670876014c1a080111f9217e41db802b118a01244b086b71cbe213c3f387c700fa0d0a008c0670022010404080530682021c21d88c50b7a018c024844d00ee2ea4055834280a7020403380110d3a01d4135805309b6044a03ac08700ce004434e8041012201d42f782208123046c03340878102019c008869d00820cc41a88e8f187e068c37440818032019a03cd2b7067901d69db8ad516da231a008c06700920042017c0bd038100460338019008202fc348806700ea0cc41a88c3f1d7e0044113802f02724c8c78d816480eb1a8421d80630d6e213c400806701422c94359868d0082045c477876900ee2ea41a18a470c8a305c2d08b6a80e31bac24a86e880cf01c426b806680e301d403c80870082058c04080e700ce01c42018065160a06a432b8375017e0894319844500aa02c434793270af6414407486b7109e200429f4079933e019e03880670a4a01c476083d1098d019e040843b00ea0104038840300ca1b2c5928067067a032c427878900f220545c68515039d01e638283a080cf020421d8075008201c420180650d96058c58289010122018c03c809700ce38b204bc33527be048c32e8d531abe2d62048c07502c62c140ea80798876018c35b884f0f1201e2040c8b100e101d60408351066201c40208091187e025c03a8155005e089c4588c82812f0104040809100c630fc21d833100e2100c03286cb031206544d2958b1d82058c073806709b102460d8899a81030d44020829f27be085c49f84cd02ce19748de845d1b8a13da038c07103ae5632038c071099a01c404081d7010e02440a0866c81230204043807103ae024429b866729061bb2048d58b00e3)))) (q (q (ReplayFast.packedGroup 6 0x11e0128017067a213c01c803f022e2dfc5d18b7c807f00940064039855600e40ea92af0f1e204c01f8c4f0342376c3c5806506720cec59786b3210e4f742bd8c5b0b46190c3228505052631643138ada807f4abc3c888590612009419e801700e606fa01cca69007e00e4026403f837e01bc28c80648073259c6d692e32bc500c61db83f6805b000c8af4025804a00445344025804600b40ff950b0a0a00e49258e69024e00fc01880250efe00245be403f9496286c0048ce5189900e611b802d802229a4a85852d001200b4011803118623d3c5964031a496002460a402da4962c9473481271656292c0ab8c2e804b0024618400d809a0034359866f06c2421c1af95f5270a197401d895d0b2500360068163141500361658017269a013416580170d6a1d841a481010c42000c2bc86dd269a1cac27394bf0d26554c6df400782b64ff2001c00d000e19a4372803f0dae1a2401880250aba00340038669092a000c016868b0db21a6c1c787270b260664115961b060e35846b580010072344a01fc6d7004a00340038669092a063c32f890308dd009600680070cd2125404180470cbe1b942c880c1007e240c0038031005a009434d80e10356586c1838d731ac235ac6828d6f195a09a40bf84790f5900fe00380030cd200343728083092a011c2c8865f018200b401286850d161b6434d80df071e119421e95412c360c1c6b68d611ad62f24689803f06de14d2023c445001a001c33484950c9219b430780310d3a1a2c36c869b0d3e0134a5f86e508c20ca41668dcf04b229dc53e8b9f099100c600680070d0a01fc0ca8031091a1554a5f907b086100c64498031076e011c10580070d3e183c334864900b60134025405b800e52fa025c69d0d3629f46378a76808f1a1c0068641008e1b940ca804b0db21a2c19380070db209640a2869d0d361a7c02680c480971b6434583270dae1a743448dc51d620562023c0070cd100b601280030806001c36c8669051236eca5e8259005a320469a8d291a6245a46938d2b00b611e413282e705c233846968183059100b634e869b0d3e02fa012c0070d3a1b6434d869f004a19a40168289297a320412c80be805b00940018031086e325c64a80070dae1b6434d869f005a31fc2dd859f008e0e3c1858718808f001c33486e5001900b60038669005a003424886d7031e011c145890308e5011e070800d031e009424880070d0a586cae4807a8063001c336402d8006001c21a866c804b000c003866d086a10dcadc86690062003424884030d3a1a6c34f961d023a33b401682cd004a01ac38b87e1008e141c00395b90006100c012806b0e2e1f8433486d70b2a16ec0cf804b00d232bc6c340698006100c00395b900d61c5c3f0870d24ea19b4307869d0d3602c44b98d491a6a33d4133899112fe0c84034822d2ad22e7a025ccf31a8e3d340368d7e808f000c2018d9f12e63672018c00d0922000c20180070d3a1a6c34f81990cda19a421b961d023a0b340168031024a0b2c02386e50a0e03840594047809601b40704003808e000c0938089082a109c6c740038006022634e869b0e4a188464d4003808e049c0018089083a58a2044c0b7024d000e0018d910d3e1a6c298869f0d3a00342d78d1b011236341d284650a9e03aa044c00d0b5e346c2ca8d8f000e19a46b180cf00b611dc8dd87d901a61b946be40038d3a1a7c36b859d024e003400384111b3e02242d7866901561f046cd8033072a11fc06180031a69030e34e82cc800734740038d672b72016c00686f700061c3438a8d810f721e0c469828b0896344441e8623044e3562055cd1d0d3a1a7c1d284650a9e07ea044c69f024e10441728d9e801b022405580070cda030c06395b9019a33d467b8437087233c40068cee819b031c003866d0186100c0668439026204bc6b68d771ae6344c0c59576819b001c06395b90186100c0558d9f1aea369423d812d0252348466a84a325d654b2063c089015631e41098c968187022405580070cd21b5c34d869f291a030c63c8c97106614c2061c1270dae1a6c34f81e90a6216dc0978cf5082233c205bcd851b0e104464640b1800e359c64382d51ac9022605880070cd21a7405b82cd2c3a079411682890112368464c8d691b2a3534133841108f21e12044c05d030a13ec0038d8f1ac63514044847b04ce0b1a05bc0b1000e19a4324866d0c1e1b5c34e869b0c42100c05b80e514f61aa42df94bf14fa08ec41387bb0c120fc427d8da11ad234e413381d90f0902de34e869b0d3e013453b40b18d361a7c0268a5e81571b5c34d869f0a0a16cc2834089800e56e406b8c8680971b5c39340399ba633a2012c0b7191a012c6404007804a1a740f280b1000e00e4023d1c70dae011caf340398072001c093869d0d361a7c0618d8f0852109c6cb8d910a620094331859503ca366469880ab08fa00f404440c3800e049c34e869b0d3e104401281e5017e34d205bc03f007a34ba058c69b0d3e02fc64040ab800e049c36b80ab196a1044af38cb28157001c36b80b10156036c00381271b1e102c1f48d868163036c0038127082202c41f495348163001c36b80aba38e011e93f846a807300e40038d8a807308b401c869f009a02da01cc0070d3a1a6c3924007800e1b5c98d40078db200e437f80070156081a003c0b10072) (q (ReplayFast.packedGroup 6 0x21148fe87e9009e292c00683bd1fb9013e08d81f11d22289a025c18d0096013c00d802d0171013e025818d003651dc359804f2af203b44a6404f8036063405c804a806f2c9401b404b8cda001408d801b031a013c070866d0c1e012ca5f83670cd201340d98b110c921b9406c811d04b6266410583bf08e504760ea9273099209748b2844517ba08ba010c01f00421fac3b840e186d6197c334404f8096063400d83331ea63d9c0d98b1101b2038412e8ecd03aa082c026800b0236170432186c9009e270c673860f0f31013e82c8b248097006c0c6804f0cd252fc370813f0095013e09f80168037006c14f80c91efd006e00d899f009900de6ed80de8037032408d8335053e19b4334860f0c92006ca2d811d0245006e5a1829f0cd204cc7de8d5f127e006c142803700ee385a00dc0c902360cd414f866d0c1e3ef46af81e702e21e340998cab04ba075402782cd0b860bfc00d411d841604d2006c00d1841046e0068a76812f003404b4029801a00a207ec00d01f903fe00680fe816b003405a4119801a115a08bc00d079d031600680c480a300340284113801a29ea087c00d173d043600683d8821700341684109801a2ba2083c00d05f504160068c4e820700344d540f9801a255a07ac00d165103c60068b1e81df003453840ed801a2302075c00d159103a60068ae281cf003459b40e5801a2a72071c00d1279037e0068a2281af003456940b7801a297a048c00d13f901e60068a3480c700345084061801a294a02ec6b306c2421c1af82b5066653a400580171bfa12dc05b8154809b003453e4041801a00ac574400d801a1ad4026808101d1006e92092af03e500466858439270d003600d80910d660134008800d008215d455d804baaf209e401c8913045e0cdc04684308083006c020804b009a1ad462f8c390266049c0308c5c8097006c026804b00c6024419e884f1002004421d80410d6a2fdc006807912a22d245d685a1000e04cc1d9805d012723a41ae80c080f31acc07640618c42503c049405d85423dfa025c04d01420134008857901bd0106026804120b2038a020c0ef0082049c0b1833d109a1fc4427882f0f12206c08f80e3045a01e42b9804b0da60ee446681db01ae271c1db80e701ca22141078c4700c6040422282c50cea0abc0de805d00c2140c49340e581ce035c0b1833d109e20bc02586d301c6047c466881b138e0edc02081272612076c1dc8789045a2c9449195d101c9039e06b8163067a213c08f881b138e0edc03c878925620404442804c81af012c0b1833d109e1b4407780eb02c60cf4427878901ea4ac4080811f1036012c36980790d66035a025c0f1009601e40778163067a213c3c4811f01c6018c5bb81cf2562303c080844f1452245c07340f182c60cf4781884e8097012c0b1833d109e1f9c02081271fae144403c80ef1036047c3678ad715a21acc08080d680970104093851100f203bc0b1833d109e047c07888150c86012c5a686b304f203b450d40f182c60cf442782d902c60104093851100f203bc0258a3304f2039e359811f01da29ba025c5730096038a03cc0ef0082049c0b1833d109e1e244268007022e01e495780f101f2039c2ec8c6081f303bc08b804d02c603bc031811f14ba2274321895d0ede295a07ac0ef144101e6077811701e22884321807881e3159c003407980f2058a077c0410baa0eea075c67114a103a632b813305f1038e00880e281cf1a9456140d789724b344428cb905220edc15b80d70bc5038e02680e30a81039655c938681c7175400640e1831a276454040df801a00c206ec6cb095e3d74354920681af16f44b540d589ba153a069c52d10e20384a7f8c2b03c603548d981d3024e543433180dd01ae1abc0d683e901a6037c43e8d5281c3543430f8279000e078c06b80d52466037490b92f90b1a162c09380e110e20edc0d6937f16c20fa406f89e713de2a7c18040e183c615d490b85bb26fe19a206fcf051b5e109c20a8f370286445206ec0d52a1a03e41d1935725f10356a86861f0932035206bc1e30012079206ac4fd087a049a069c58d04ed007600f801d0042008c15f84c3007d034628e8e0a819f05dc0ba8de6808304cc026400380060102033c00300cd0336001921a818f000c0b640c380060bc205fc003075902de00182b88167000c10a40b180062502055c0030905022600188f08107000c3e6407f8006068a03dc00314cd01ce0018cfa80df000c31c406d80063422035c003170d01a6001935880cb000c9ba405b8006467a02cc003074d012e00191d4808f000c8e4403f80061a62012c52500b200942bc83d10a4a13943498da702160424af88657089100e600186dc8063000c67e402584523fea011c01f0042174a003c0070092298c012802314d10096026802502c6001c29081c8804b001c0248007037e26dc4ae401780065002003c007002e002453140178046001e0128a2b0072314c003801b004a005c19e884d109e31441408c4d001a190c08c85c10062286a003c03918a60a04012803f024e020432b8c4d037e003430b833d270a286c42783390f121e6c003403f8806019201cca690072011c025803f037e0cf442c87b710ae204c5cb8b6e80970204023c039004a005c023804b001600aa025c025002e0cf44278b7f1752040c5b183151531) (ReplayFast.packedGroup 6 0x1343648109020a563a013c65d0085007e008934d008e526c00f866d007e009c906926d259e4b640d382bd129e00ec0aa822f1d823344681833900a20c1caf58955024d00fe336934d06a230fc74782a31ca2077a013c1a703ca00449068027021e0c1c08c904e804f57ac544401f817e526c9a6801f17423afc33692cf034e253c02c82290ba600fc1188026809300cc78d8d5280671b9c37583651aa5007e019801f008e4d3400881a7009e3a3c375833900a20c1c3608527244e0f8c02440518d860424028404f9d161ba40278033003e0c9c0358cce809f19b4a4d934d006608a436d8331259e11ba023d34d0d660d84883938506be030c36d866d008e57d45fb86b306c201c49a6910706be030406d8033045211ba023c6b306c201c49c28bf7056a080c29e82fd0262010e2218282804f00e4013832d0a9a007201ec04d000e1b2c089811b012e0e7c0858f952821009e1b280bb19a206546f1401d82aa466c07d805a8033043c4ef400fa00a002c1998f548007003c00c86af0012011c0018043003a4e840328048801f006435780470012000c021801d0c3e049c24c80650095000e02a804700321abc00880031e0e2b347b6830c8007006446180190a4e006435780470022010c0079419032e08e40b980af1dc2476490b80030c924f6424c8055000e002436086510cc600f4013875e807b183c09383b700da103c1a58099052a122427180d519a62bb4044807b036a08b42c083e508420b4c01e8de71bda0a3c6f5404380aa011c00c86af0022010a007c0190d5e018436080550ca22b849ec8009001e12f425d8d3f004e035404c402785ba15e4ab58f6b08e60cdc467840d049e53aa007c0610ebe011c00c86af00aa018444480890d821944307833927b212640938007001200441db840f1a7e026408080ab05ba0cdc116807304b6119402782950b02122432486e5019e10841f28027001e06dc01e400f9be61d4c007916d0a76398c90a82c6801f3aa47518e97001e37e201eccb1007a4b94386870f0eb207747ab8c6f088e017a013c48901e60344013844719620b8c55b407380aa006414c866316f10186293801880ab0064a85852700321abca8589010012018430f86bf024e015405680bd27024fc424885d72906125c036854f0b12300202ac0190d5e2404030950b0d7e187c023800900aa195c0018663013e0e4c6af846f08d6022c032c06d07c5018641c801880b747dc01f40498932253a023c573008e012412580190d5e218c004931b00c219a432f8a8503ca019410c80a900b6240c04581ef0cd61b94039855880b7018433480190d5e15cc98d8065043202a4336950b0d7e016c6638009049611cc3ae807d00e61564372809480fb02a48268c3280cb011c19b80cc80c315cc98d80190d5e218c20c80610cc601545bc4061803215cc35780cd008e1b0c032833680b74e8400c404780324e8400c857320ea1abc66380490496218c004931b009e2a1432f80610cda016c060830d011a11bc239825b194a3714023893480b715cc83a86af159a0c4411c81970b22223c2ac805b04b6023c33540618ae64c6c09380cd0d5e2f544318111129a198c12a82390d821b0c09b895480b726fc0e8404f80324f7c334829916f1012e02984fc8093092c00c86af011212e40f68df7003e12fc0048573019a091c1278fd3043d010e4128bef1b4500666dd8011003203bc03080fd016d0066008801900360c1c08c81130af204cc240812700c602dc1f780df00f200a4834833b0e4a188402591248033044c00880430032195c0f2810f00921a3403a863b0266471c39286212182425430390c48093401432b8da327ba066ca5f827d28ee027402a4043822601342e2804302660284392811b021e042479980488087044c2e28011164a01dc06f8149012100a60408043034e186c014807880934abc06f40278e6e286a008c07d01a6024406980490236013c026801103b2190c5e691e9076e1e348dc881f0ef202143e782430c1e528a008c01101a6012408d81d900b6244c2bb804f009a09e401380772af210cc117843101b619b407f860f1909009e13c804f0a42009a008c0d30092046c0ec805b122609e4027802700fa01343598bf7157655e4060822f0116036c33686690c1e192464e84c9054e11149c38011014a01a203fc07f0dd101f606983450f52012c4a9805780ee1baa027c0570cae01240998665068e4014069804e80af40140698077009f55e403e403583ca043c1838f8c804f30ac3d48d92801b41640068027005b0ccc0058f550076371416681c3045200d40478056804f0034026800b0236190c199801b0076001c365802d01c2012c12c825f051a02140138307009e0af494580f70275013e199832d0ec63eb409d4027964a0ce415a832d0daa46ac0a2874d020e05ba006c2db06660034070802d0b520ccc5f6803b0df6009c196400d81c2003408d895b00150036093803b000e00b400d80d9009a044c30985bf009e018416d81d50bce20843f681f1001a0f02027c3390c2616fc02783bd0bc2292c51381a10f160aa41b080f0809f17543658b25108a534c3f483bd009e292a06cc02d0672188c06c40e1843a0134005811b0c86006c10e804d0d9200b419c80ef1d2201e206cc03b000e041400d804d0d92002c82c811b0c86))) (q (ReplayFast.packedGroup 6 0xd9419c80070d96003c00885810e0a072c0bc80230482240c1548883171a144c4c140158002002c30f8127001200140078011002a05e424c824100021abc006800f0dce000c009836500222c442c9401580021abc005861f15220004005861f000a00240f2800d150a3e3435f8581024d0006006800f0052046c00a801300220414006800306c6001c365800f000a002c3078287021e0c1c0f290ad2166000408c8e31209e48340fc8d332141005600980150dca044c007800d000a002c00b8019086a0a1c01a40198016188400bc00f001a00a200ac00f001a00a400a83b700220414005860f0236005c8e6804c802f044c007800d000a195c00c40158022044c007800d000a005c37380750142005400cc1cd1e9233b401a4017801a000c32b819d0cae002c00986e10cba0044006800306ca003c00b811b0c36006c0768127086204642158474802f013400881050baa0014005860f003100560268011020a0014005860f0142007a009c0050016183c0088013264e1bac770801500e9004e009801b001e00140058011002e187c24c94190d7e2b340f28127005e160200bc00f001a0c1a009c017000e003400180050022004c040865727ba07340dc8201242e1a3c34680750db6088c089863b038e111424685930332008401281268043046c2df80210e46039c18280f480270014005860f0022004c03a86af002b02840134013802e003400186e91b8600540cb818f005a019c018802b002604ea018c00b0cc6003c00280110012187c24c833f03ca52bc017c7051caa0684120402d800a0284461802b800a002c3078011004f0134082801e8043046c03181d9055203a43fb80d6802b01c400a40178042005c0ca80451f5a003c00891d91f610086008865727ba1a3445240178036065400e86df002d006e007800d00120c1a00bc00d001e485c183400f80220034001899b000a30fc1a8833100763b0403b807f1d1d0036002800b005600840138663001a0d5c310950b03de04bc007400d8016006c01c8021000a00ac19b8621220e0ad41b0800b00420034002802b17ee1acc00b86bf0a7a026c6fe80b2804f006c00293851b920d8401840238e0a3a4472a4021801a0014015800b0c1e004430f804d0236043c08689de80370034002802b0016183c2b0801b0c3e013400fc0190235006e36d80cd0016001401586210c5e1acc00686db00361afc5e58a91024e2fdc058888906b2012c2348d030255006e002802b0016005e35992310c41003e5fb800b0d7e07da006c00500562fdc359800b0c1e195c33784d71b46089419b8445007215842318549000e3b04006861f024e0fec025400d8d96044c08d810f0b7e270c32380e50e7a03aa002c00d002e001401c800f1b46401432b94bf0632091c246936a800b003400b84d70cde003c6d193dd0336401432b800b000a004436d9607049652fc3a88ec123b2164c05c8bd508aa00bc31f8695049211b41db801b0c3e10e44b48101022d006e093806f12a9005e006801110c2000a007c6b3010e000a006c00b000a183c008800f0d221acc03a86af00060034089804d0036046c04b8333002e53a49028561028a001c05b80ef016a046496380dd02d6200c160881d0f9d003e00f8003001e005c199800b000a004401d8ec100421ba43738365001a007430f8669005a0d945488593225e009c8ed824908da162403480230105009e199831f006e097c04783b48043002c002801f00060ccc760803b001e005c3248663005a09641198123041611a4047846700920ed41538a910c3e00f200fc027003e0084431800b000a046c07685730016183c0198319011a192423985a508dd0086013800b000a007c08d864302261b243078011020a00841db958e8043002c002801100ba183c00f811b004e04144ef81d50042198c3248bf70c4204cc06389cd11220962010c01f004e002c002811b00ba032c0088669051a00fa00fc04100ba18bc005861f000a16740218863003e00cc6638319011a008429c80a700d1010e005862f0c3e00142ce933d06062fdc05881210086023412a85d6808711bc897822e8083017418191b30c5e002c30f8a91024e2fdc00286db019a031c02980378db611a49a4825e804f0174005800500220134013862f0145009e0268b8918be18bc612877f188500560088592801719b49a68027000e002c001828d006e0024015801501924b64089804d0542421c2e2833911d203e4071810306e212bc35495970f5d00de9a680370016000c359801101960a3497e811b009a00fe321807901de2f1c06f4037806e002c01380070646051c062403780164e9400140278016000c3598863004e15c49668033015219b444582a1006100ce359886317ee024a013c00b0006009c9a68011005600cc020810f006d00ce00580030d664d34336828d004e00ac18186c306460134087823f0121009e336800b000657fc00fc2a10d66218c474835d1299002e00f8017001e1994336865d129a0d9400585710b22015a005c01f06663b0400f800f0cca1974336894d004e004408a8365054219249a6800b066601dc024811100660a9c0ef832b0416092401e86c32bd604dc0938a9112a9007e00f801100ea2cec008801f00ea028496c83ff129e00ec00f86af00220edc08980750142046c0938613269a) (q (ReplayFast.packedGroup 2 0x1c365815f13f20d34539400f8016000430f86af152200043578009001a000c0098365002a195c00e800b0cba187c0938363001e1afc00b85270b12340c69f813b120604aa00bc6bf092e049a007c0010016187c09384fd002a0edc000800d0006004c3728657033a002c32e861f024e001400481e506c6) (ReplayFast.packedGroup 0 0xd000600ec002800b0c1e00440008009001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39425 : (runProg 6 (evenMask 217) (s39425,get4 s39425 0) p39425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h20 h26 h28 h30 h64 h68 h76 h78 h84 h90 h102 h104 h107 h115 h120 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s39425 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3735,Z7295,(R u1 Z3 1)⟩,⟨(R Z964 u84 84),(R (R Z5090 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1817 u107 107) u115 115),(R Z5698 u115 115),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨Z2620,(R Z6767 u68 68),Z2620,Z2620⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4131 u20 20) u84 84),Z7470,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),Z5209,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1992 7),(R Z5974 u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2947 57),(R Z6852 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z440,Z4340,(R Z7673 u104 104),Z440⟩,⟨Z1427,Z5439,Z1427,Z1427⟩,⟨Z2210,Z6234,Z2210,Z2210⟩,⟨Z3327,Z6953,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z720 7),Z4564,(R Z7843 u104 104),(R u7 Z720 7)⟩,⟨Z1640,Z5564,Z1640,Z1640⟩,⟨Z2408,(R Z6582 u104 104),Z2408,Z2408⟩,⟨Z3547,(R Z7097 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3782,(R Z7322 u28 28),(R u65 Z23 65)⟩,⟨Z1064,(R (R Z5111 u20 20) u84 84),Z1064,Z1064⟩,⟨Z1833,Z5772,Z1833,Z1833⟩,⟨(R (R Z2716 u84 84) u115 115),(R Z6787 u68 68),(R (R Z2716 u84 84) u115 115),(R (R Z2716 u84 84) u115 115)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4159 u20 20) u84 84),(R Z7512 u28 28),(R u7 Z316 7)⟩,⟨(R u120 Z1224 120),(R Z5238 u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2054 u38 38) u56 56),Z6031,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨Z3018,(R (R Z6874 u68 68) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z525 76),Z4376,(R Z7735 u28 28),(R u76 Z525 76)⟩,⟨Z1485,(R Z5474 u107 107),Z1485,Z1485⟩,⟨(R u76 Z2281 76),Z6338,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3380,Z6988,Z3380,Z3380⟩⟩,⟨⟨(R u14 Z774 14),(R Z4600 u107 107),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨(R u1 Z1675 1),Z5610,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2475 u64 64),(R Z6678 u104 104),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3595,Z7150,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3835,Z7377,(R u1 Z40 1)⟩,⟨(R Z1101 u30 30),(R (R (R Z5133 u20 20) u84 84) u115 115),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z1869 u68 68) u104 104),(R (R Z5802 u107 107) u115 115),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6810 u68 68),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4184 u20 20) u84 84),Z7550,(R u71 Z333 71)⟩,⟨(R u26 Z1296 26),Z5270,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u121 Z2128 121),Z6110,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3118 u128 128),(R Z6891 u28 28),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z4430,(R (R Z7760 u28 28) u104 104),(R u76 (R Z597 u68 68) 76)⟩,⟨Z1564,Z5504,Z1564,Z1564⟩,⟨Z2318,(R Z6410 u28 28),Z2318,Z2318⟩,⟨Z3449,(R Z7028 u104 104),Z3449,Z3449⟩⟩,⟨⟨(R u65 Z840 65),Z4644,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1734 u38 38),Z5636,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u57 Z2512 57),(R Z6727 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3642,(R Z7178 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3874,Z7437,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1128 u118 118),(R (R Z5165 u20 20) u84 84),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1923,Z5841,Z1923,Z1923⟩,⟨(R u127 Z2865 127),(R Z6832 u68 68),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z387,Z4247,(R Z7607 u104 104),Z387⟩,⟨Z1372,Z5294,Z1372,Z1372⟩,⟨Z2177,Z6178,Z2177,Z2177⟩,⟨(R u127 Z3255 127),Z6921,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u14 Z657 14),Z4486,Z7801,(R u14 Z657 14)⟩,⟨(R u127 Z1592 127),(R Z5542 u107 107),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2348,(R Z6494 u28 28),Z2348,Z2348⟩,⟨Z3501,(R Z7063 u104 104),Z3501,Z3501⟩⟩,⟨⟨Z909,Z4687,Z909,Z909⟩,⟨Z1758,(R Z5674 u107 107),Z1758,Z1758⟩,⟨Z2579,(R Z6745 u68 68),Z2579,Z2579⟩,⟨Z3696,Z7241,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3750,Z7300,(R u1 Z7 1)⟩,⟨(R Z969 u115 115),(R (R Z5095 u20 20) u84 84),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1821,(R Z5754 u107 107),Z1821,Z1821⟩,⟨Z2634,(R Z6773 u68 68),Z2634,Z2634⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4136 u20 20) u84 84),(R Z7479 u104 104),(R Z270 u38 38)⟩,⟨(R u71 Z1174 71),Z5214,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1997 7),(R (R Z5990 u28 28) u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2952 121),(R Z6859 u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z470 76),Z4346,(R Z7691 u28 28),(R u76 Z470 76)⟩,⟨Z1447,Z5447,Z1447,Z1447⟩,⟨Z2244,Z6266,Z2244,Z2244⟩,⟨Z3339,Z6958,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z733 71),(R Z4570 u115 115),Z7849,(R u71 Z733 71)⟩,⟨Z1649,Z5573,Z1649,Z1649⟩,⟨Z2431,Z6614,Z2431,Z2431⟩,⟨Z3564,Z7111,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3787,Z7334,(R u65 Z28 65)⟩,⟨Z1073,(R (R (R Z5118 u20 20) u84 84) u107 107),Z1073,Z1073⟩,⟨Z1837,(R Z5779 u115 115),Z1837,Z1837⟩,⟨Z2735,(R Z6791 u68 68),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4164 u20 20) u84 84),Z7520,(R u71 Z320 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5243,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u57 Z2086 57),Z6046,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3032 57),(R Z6878 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4386 u107 107),(R (R Z7743 u28 28) u104 104),(R u76 Z575 76)⟩,⟨(R Z1496 u125 125),(R Z5479 u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2285,Z6358,Z2285,Z2285⟩,⟨Z3386,(R (R Z6996 u28 28) u104 104),Z3386,Z3386⟩⟩,⟨⟨Z794,(R Z4615 u107 107),Z794,Z794⟩,⟨(R u65 Z1695 65),Z5615,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2480 u64 64),(R Z6714 u68 68),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3611,Z7155,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3841,(R Z7388 u104 104),(R u1 Z44 1)⟩,⟨Z1105,(R (R Z5149 u20 20) u84 84),Z1105,Z1105⟩,⟨(R Z1893 u38 38),(R (R Z5809 u107 107) u115 115),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2825,(R Z6814 u68 68),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z337 7),Z4199,(R Z7578 u28 28),(R u7 Z337 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5275,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2145,(R Z6130 u28 28),Z2145,Z2145⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6895,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z625,Z4439,(R Z7764 u28 28),Z625⟩,⟨(R Z1579 u63 63),Z5515,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2323,(R Z6430 u104 104),Z2323,Z2323⟩,⟨Z3455,Z7037,Z3455,Z3455⟩⟩,⟨⟨(R u65 Z849 65),(R Z4654 u115 115),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1741,(R Z5643 u115 115),Z1741,Z1741⟩,⟨(R u121 Z2538 121),(R Z6731 u68 68),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3649,Z7195,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3878,(R Z7446 u28 28),(R (R Z162 u12 12) u20 20)⟩,⟨(R u7 Z1137 7),(R (R Z5170 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u102 Z1968 102),(R Z5855 u115 115),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R Z6839 u28 28) u68 68),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4318,Z7619,(R u1 Z398 1)⟩,⟨Z1376,Z5301,Z1376,Z1376⟩,⟨Z2186,(R Z6194 u28 28),Z2186,Z2186⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z6925,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R u14 Z673 14) u30 30),Z4492,Z7812,(R (R u14 Z673 14) u30 30)⟩,⟨(R u127 Z1598 127),(R Z5546 u115 115),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u62 Z2360 62),Z6522,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3517,Z7073,Z3517,Z3517⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5059 u20 20) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1768,Z5680,Z1768,Z1768⟩,⟨(R Z2585 u58 58),(R Z6749 u68 68),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3710,(R (R Z7252 u28 28) u104 104),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3760,Z7308,(R u1 Z15 1)⟩,⟨Z1044,(R (R Z5100 u20 20) u84 84),Z1044,Z1044⟩,⟨Z1825,(R Z5759 u107 107),Z1825,Z1825⟩,⟨Z2668,(R Z6779 u68 68),Z2668,Z2668⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4142 u20 20) u84 84),Z7489,(R Z294 u78 78)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5218,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u71 Z2021 71),(R Z6003 u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2957 121),(R Z6863 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z512,Z4354,Z7701,Z512⟩,⟨(R Z1470 u30 30),Z5452,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2250,Z6302,Z2250,Z2250⟩,⟨Z3353,(R Z6972 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z742 71),Z4582,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1657 u128 128),Z5582,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u127 Z2443 127),Z6638,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3570,Z7121,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3805,(R Z7353 u28 28),(R u65 Z32 65)⟩,⟨Z1079,(R (R (R Z5122 u20 20) u84 84) u115 115),Z1079,Z1079⟩,⟨Z1843,(R Z5790 u107 107),Z1843,Z1843⟩,⟨Z2745,(R (R Z6796 u28 28) u68 68),Z2745,Z2745⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4170 u20 20) u84 84) u115 115),(R Z7525 u28 28),(R u71 Z325 71)⟩,⟨(R u57 Z1248 57),Z5250,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2097 57),Z6070,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3048 121),(R Z6882 u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z582 76),Z4399,(R (R Z7749 u28 28) u104 104),(R u76 Z582 76)⟩,⟨(R u126 Z1530 126),Z5488,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2289 u107 107),Z6374,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3424,Z7006,Z3424,Z3424⟩⟩,⟨⟨Z804,Z4624,Z804,Z804⟩,⟨(R u65 Z1703 65),(R Z5621 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2493,(R Z6718 u68 68),Z2493,Z2493⟩,⟨Z3615,(R Z7163 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,(R Z7406 u104 104),(R u65 Z68 65)⟩,⟨Z1113,(R (R Z5153 u20 20) u84 84),Z1113,Z1113⟩,⟨(R u102 Z1898 102),Z5819,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z6818 u68 68),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z341 7),Z4208,(R Z7590 u28 28),(R u7 Z341 7)⟩,⟨Z1355,(R Z5281 u107 107),Z1355,Z1355⟩,⟨(R Z2159 u58 58),Z6146,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u62 Z3182 62),Z6899,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z644,Z4448,(R Z7777 u104 104),Z644⟩,⟨(R u127 Z1583 127),Z5522,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2332,(R Z6454 u28 28),Z2332,Z2332⟩,⟨Z3471,Z7054,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z856 65),Z4660,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1749 102),Z5664,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u121 Z2551 121),(R Z6737 u68 68),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3661,Z7208,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3915,(R Z7451 u28 28),(R (R Z166 u12 12) u20 20)⟩,⟨(R u7 Z1145 7),(R (R Z5176 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R u102 Z1975 102) u118 118),Z5939,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u57 Z2939 57),(R (R (R Z6843 u28 28) u68 68) u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4330,Z7636,(R u65 Z421 65)⟩,⟨Z1385,Z5421,Z1385,Z1385⟩,⟨Z2194,Z6206,Z2194,Z2194⟩,⟨Z3318,(R Z6936 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),Z4508,(R Z7823 u104 104),(R (R u14 Z678 14) u30 30)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5552 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2380 126),(R Z6546 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3525,Z7079,Z3525,Z3525⟩⟩,⟨⟨Z928,(R (R (R Z5064 u20 20) u84 84) u107 107),Z928,Z928⟩,⟨Z1782,Z5685,Z1782,Z1782⟩,⟨Z2596,(R Z6756 u68 68),Z2596,Z2596⟩,⟨Z3716,(R Z7273 u104 104),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3775,Z7313,(R u65 Z19 65)⟩,⟨Z1054,(R (R Z5107 u20 20) u84 84),Z1054,Z1054⟩,⟨Z1829,Z5766,Z1829,Z1829⟩,⟨(R u120 Z2703 120),(R (R Z6783 u28 28) u68 68),(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4152 u20 20) u84 84),Z7505,(R u7 Z308 7)⟩,⟨(R u120 Z1212 120),Z5227,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2048,(R Z6018 u68 68),Z2048,Z2048⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6867 u68 68),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z518 u12 12),Z4370,(R Z7718 u104 104),(R Z518 u12 12)⟩,⟨Z1476,Z5467,Z1476,Z1476⟩,⟨Z2259,Z6318,Z2259,Z2259⟩,⟨Z3372,(R Z6977 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z749 71),(R Z4592 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1666 1),Z5592,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2461,Z6650,Z2461,Z2461⟩,⟨Z3589,(R Z7133 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3824,(R Z7361 u28 28),(R u1 Z36 1)⟩,⟨Z1088,(R (R (R Z5129 u20 20) u84 84) u107 107),Z1088,Z1088⟩,⟨Z1858,(R Z5796 u107 107),Z1858,Z1858⟩,⟨Z2764,(R Z6806 u68 68),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4175 u20 20) u84 84),Z7532,(R u71 Z329 71)⟩,⟨(R u121 Z1277 121),Z5254,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2115 121),Z6090,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6887,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z591 76),Z4414,(R Z7753 u28 28),(R u76 Z591 76)⟩,⟨Z1553,(R Z5494 u115 115),Z1553,Z1553⟩,⟨Z2304,Z6390,Z2304,Z2304⟩,⟨Z3430,Z7018,Z3430,Z3430⟩⟩,⟨⟨(R u1 Z817 1),(R Z4630 u115 115),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1715,Z5630,Z1715,Z1715⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z6722 u68 68),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3620,Z7168,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z88,Z3864,(R Z7418 u104 104),Z88⟩,⟨(R Z1124 u118 118),(R (R (R Z5159 u20 20) u84 84) u107 107),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u102 Z1903 102),Z5826,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u120 Z2854 120),(R (R Z6824 u68 68) u104 104),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z362 71),Z4225,(R Z7594 u28 28),(R u71 Z362 71)⟩,⟨(R Z1364 u28 28),Z5288,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2164,Z6162,Z2164,Z2164⟩,⟨(R u126 Z3206 126),(R Z6912 u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z651,Z4474,(R Z7789 u104 104),Z651⟩,⟨(R u127 Z1588 127),Z5526,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2344 u125 125),(R Z6474 u104 104),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3489,Z7059,Z3489,Z3489⟩⟩,⟨⟨(R u26 Z882 26),(R Z4674 u115 115),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1754,Z5668,Z1754,Z1754⟩,⟨Z2567,(R Z6741 u68 68),Z2567,Z2567⟩,⟨Z3689,Z7224,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3955 u115 115),Z7464,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z5183 u20 20) u84 84) u115 115),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1984 7),(R Z5962 u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2943 57),(R (R Z6847 u28 28) u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4335 u107 107),(R Z7646 u28 28),(R u65 Z428 65)⟩,⟨Z1391,Z5429,Z1391,Z1391⟩,⟨Z2204,Z6222,Z2204,Z2204⟩,⟨Z3323,(R Z6941 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z713 7),Z4558,Z7828,(R u7 Z713 7)⟩,⟨Z1633,(R Z5557 u107 107),Z1633,Z1633⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z6562 u28 28),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3531,Z7088,Z3531,Z3531⟩⟩,⟨⟨(R Z940 u20 20),(R (R (R Z5068 u20 20) u84 84) u115 115),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1791,Z5691,Z1791,Z1791⟩,⟨(R Z2611 u118 118),(R Z6761 u68 68),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3725,(R Z7285 u104 104),Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3737,(R Z7297 u28 28),(R u1 Z4 1)⟩,⟨(R (R Z966 u84 84) u115 115),(R (R Z5092 u20 20) u84 84),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨Z1818,(R Z5700 u115 115),Z1818,Z1818⟩,⟨Z2623,(R (R Z6769 u28 28) u68 68),Z2623,Z2623⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4132 u20 20) u84 84),Z7471,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),Z5210,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1993 7),(R Z5978 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6854 u68 68),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),Z4342,Z7674,(R u26 (R u14 Z446 14) 26)⟩,⟨(R u76 Z1430 76),Z5441,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2213,Z6238,Z2213,Z2213⟩,⟨Z3328,(R Z6954 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z722 7),Z4566,(R Z7844 u104 104),(R u7 Z722 7)⟩,⟨Z1643,Z5566,Z1643,Z1643⟩,⟨Z2423,Z6586,Z2423,Z2423⟩,⟨Z3550,Z7100,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3783,Z7325,(R u65 Z25 65)⟩,⟨Z1067,(R (R Z5113 u20 20) u84 84),Z1067,Z1067⟩,⟨Z1834,(R Z5774 u115 115),Z1834,Z1834⟩,⟨Z2719,(R (R Z6788 u68 68) u104 104),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4160 u20 20) u84 84),Z7513,(R u7 Z317 7)⟩,⟨(R u120 Z1228 120),Z5239,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2055 u56 56),Z6034,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3020 57),(R (R Z6875 u68 68) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z531,Z4381,(R Z7737 u28 28),Z531⟩,⟨Z1487,(R Z5475 u107 107),Z1487,Z1487⟩,⟨Z2282,Z6346,Z2282,Z2282⟩,⟨Z3382,Z6990,Z3382,Z3382⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4602 u107 107) u115 115),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1689 65),Z5611,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2477 u64 64),(R Z6682 u104 104),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3596,Z7152,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3837,(R Z7378 u104 104),(R u1 Z41 1)⟩,⟨(R Z1102 u30 30),(R (R Z5134 u20 20) u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z5803 u107 107),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u62 Z2777 62),(R Z6811 u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z334,Z4194,(R Z7557 u104 104),Z334⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5271,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2131 u107 107),Z6114,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R Z3119 u128 128),Z6892,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),Z4431,(R (R Z7761 u28 28) u104 104),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1565,Z5511,Z1565,Z1565⟩,⟨Z2319,(R Z6411 u28 28),Z2319,Z2319⟩,⟨Z3451,(R Z7029 u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z843 65),Z4650,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1735 u38 38),(R Z5638 u115 115),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u57 Z2515 57),(R Z6728 u68 68),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3644,Z7181,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3875,(R Z7439 u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1129,(R (R Z5166 u20 20) u84 84),Z1129,Z1129⟩,⟨(R u102 Z1955 102),(R Z5843 u115 115),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u120 Z2911 120),(R Z6833 u68 68),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u1 Z389 1),Z4248,(R Z7613 u104 104),(R u1 Z389 1)⟩,⟨Z1373,Z5296,Z1373,Z1373⟩,⟨Z2180,Z6182,Z2180,Z2180⟩,⟨(R u127 Z3256 127),(R Z6922 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u14 Z659 14),Z4488,(R Z7808 u104 104),(R u14 Z659 14)⟩,⟨(R u127 Z1594 127),Z5543,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u62 Z2351 62),Z6506,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3503,Z7068,Z3503,Z3503⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4702 u115 115),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1762,(R (R Z5675 u107 107) u115 115),Z1762,Z1762⟩,⟨(R Z2581 u58 58),(R Z6746 u68 68),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3703,(R Z7243 u104 104),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,Z7301,(R u1 Z12 1)⟩,⟨Z1023,(R (R Z5096 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1822,(R Z5755 u107 107),Z1822,Z1822⟩,⟨Z2635,(R (R Z6774 u68 68) u104 104),Z2635,Z2635⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4138 u20 20) u84 84),(R Z7481 u104 104),(R u102 Z286 102)⟩,⟨(R u71 Z1175 71),Z5215,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2016 71),(R Z5994 u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2953 121),(R Z6860 u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z481 76),Z4347,(R (R Z7692 u28 28) u104 104),(R u76 Z481 76)⟩,⟨Z1458,Z5448,Z1458,Z1458⟩,⟨Z2245,Z6278,Z2245,Z2245⟩,⟨Z3341,(R Z6961 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z736 71),Z4574,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1654 u128 128),Z5575,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u127 Z2435 127),Z6622,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3566,Z7112,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3789,Z7336,(R u65 Z29 65)⟩,⟨Z1075,(R (R Z5119 u20 20) u84 84),Z1075,Z1075⟩,⟨Z1838,(R Z5781 u115 115),Z1838,Z1838⟩,⟨Z2740,(R Z6792 u68 68),Z2740,Z2740⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4166 u20 20) u84 84),(R Z7522 u28 28),(R u71 Z321 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5245,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u57 Z2089 57),Z6050,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3033 57),(R Z6879 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4387 u107 107),(R Z7744 u28 28),(R u76 Z576 76)⟩,⟨(R Z1497 u125 125),Z5481,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u76 Z2286 76),(R Z6362 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3388,(R Z6997 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z801 76),(R Z4616 u107 107),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u65 Z1698 65),(R Z5618 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2481,(R Z6715 u68 68),Z2481,Z2481⟩,⟨Z3612,Z7156,Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,Z7393,(R u1 Z45 1)⟩,⟨Z1107,(R (R Z5150 u20 20) u84 84),Z1107,Z1107⟩,⟨(R Z1894 u38 38),(R Z5812 u107 107),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2837,(R Z6815 u68 68),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z338 7),Z4200,Z7584,(R u7 Z338 7)⟩,⟨Z1341,(R Z5277 u107 107),Z1341,Z1341⟩,⟨Z2151,Z6134,Z2151,Z2151⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6896 u104 104),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z637,Z4443,(R Z7765 u28 28),Z637⟩,⟨Z1580,(R Z5516 u115 115),Z1580,Z1580⟩,⟨Z2325,Z6434,Z2325,Z2325⟩,⟨Z3456,Z7039,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z851 65),(R Z4656 u115 115),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1743 102),(R Z5645 u115 115),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u121 Z2541 121),(R Z6732 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3651,(R Z7197 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3879,(R Z7447 u28 28),(R Z163 u12 12)⟩,⟨(R u7 Z1139 7),(R (R Z5172 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z5858,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R Z6840 u28 28) u68 68),(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u1 Z402 1),Z4319,(R Z7623 u104 104),(R u1 Z402 1)⟩,⟨Z1377,(R Z5303 u115 115),Z1377,Z1377⟩,⟨Z2187,Z6198,Z2187,Z2187⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z6927 u104 104),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R Z4496 u115 115),Z7813,(R (R u14 Z675 14) u30 30)⟩,⟨Z1600,Z5547,Z1600,Z1600⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6534 u28 28),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3519,Z7074,Z3519,Z3519⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5060 u20 20) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1770,Z5681,Z1770,Z1770⟩,⟨(R Z2586 u58 58),(R Z6752 u68 68),(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3712,(R Z7255 u28 28),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3762,Z7309,(R u1 Z16 1)⟩,⟨Z1046,(R (R Z5102 u20 20) u84 84),Z1046,Z1046⟩,⟨Z1826,Z5761,Z1826,Z1826⟩,⟨Z2669,(R Z6780 u68 68),Z2669,Z2669⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4144 u20 20) u84 84),(R Z7491 u28 28),(R u7 Z302 7)⟩,⟨(R Z1206 u56 56),Z5220,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u71 Z2022 71),(R Z6006 u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2961 121),(R (R Z6864 u68 68) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4356,(R Z7707 u104 104),(R Z514 u12 12)⟩,⟨(R Z1472 u30 30),(R Z5464 u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2253,(R Z6310 u28 28),Z2253,Z2253⟩,⟨Z3355,Z6973,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z745 71),Z4583,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1658 u128 128),Z5588,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2449 u107 107),Z6639,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3572,(R Z7123 u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3806,(R Z7355 u28 28),(R u65 Z33 65)⟩,⟨Z1082,(R (R Z5123 u20 20) u84 84),Z1082,Z1082⟩,⟨Z1846,(R (R Z5791 u107 107) u115 115),Z1846,Z1846⟩,⟨Z2757,(R Z6799 u68 68),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4171 u20 20) u84 84) u115 115),(R (R Z7526 u28 28) u104 104),(R u71 Z326 71)⟩,⟨(R u57 Z1250 57),Z5251,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2100 57),Z6074,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6884,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4402 u115 115),(R Z7750 u28 28),(R u76 Z584 76)⟩,⟨(R u126 Z1535 126),(R Z5489 u115 115),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2295,Z6378,Z2295,Z2295⟩,⟨Z3425,Z7007,Z3425,Z3425⟩⟩,⟨⟨(R Z808 u78 78),Z4626,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u65 Z1704 65),Z5625,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6719 u68 68),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3616,(R Z7164 u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,Z7407,(R u65 Z69 65)⟩,⟨Z1114,(R (R Z5155 u20 20) u84 84),Z1114,Z1114⟩,⟨(R u102 Z1899 102),Z5821,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z6821 u68 68),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z342 7),Z4216,(R Z7591 u28 28),(R u7 Z342 7)⟩,⟨Z1358,(R Z5283 u107 107),Z1358,Z1358⟩,⟨(R Z2160 u58 58),(R Z6150 u104 104),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u62 Z3191 62),Z6900,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z646 u78 78),Z4454,Z7778,(R Z646 u78 78)⟩,⟨Z1584,(R Z5523 u107 107),Z1584,Z1584⟩,⟨Z2334,Z6462,Z2334,Z2334⟩,⟨Z3472,Z7055,Z3472,Z3472⟩⟩,⟨⟨Z859,Z4666,Z859,Z859⟩,⟨(R u102 Z1750 102),Z5665,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2556 u115 115),(R (R Z6738 u28 28) u68 68),(R Z2556 u115 115),(R Z2556 u115 115)⟩,⟨Z3663,(R Z7210 u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z194,Z3923,Z7454,Z194⟩,⟨(R u7 Z1146 7),(R (R (R Z5178 u20 20) u84 84) u115 115),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R Z5954 u68 68),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u57 Z2940 57),(R (R Z6844 u28 28) u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4331,Z7639,(R u65 Z422 65)⟩,⟨Z1388,Z5424,Z1388,Z1388⟩,⟨Z2196,Z6210,Z2196,Z2196⟩,⟨Z3319,Z6937,Z3319,Z3319⟩⟩,⟨⟨Z705,(R Z4554 u107 107),(R Z7824 u104 104),Z705⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5553 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R (R Z6550 u28 28) u104 104),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3527,Z7080,Z3527,Z3527⟩⟩,⟨⟨Z932,(R (R Z5065 u20 20) u84 84),Z932,Z932⟩,⟨Z1787,Z5687,Z1787,Z1787⟩,⟨Z2602,(R Z6757 u68 68),Z2602,Z2602⟩,⟨Z3718,Z7274,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3776,Z7314,(R u65 Z20 65)⟩,⟨Z1056,(R (R Z5108 u20 20) u84 84),Z1056,Z1056⟩,⟨Z1830,Z5768,Z1830,Z1830⟩,⟨(R u120 Z2704 120),(R Z6784 u68 68),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4154 u20 20) u84 84) u107 107),Z7506,(R u7 Z309 7)⟩,⟨(R u120 Z1217 120),Z5228,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R Z2051 u38 38) u56 56),(R Z6022 u68 68),(R (R Z2051 u38 38) u56 56),(R (R Z2051 u38 38) u56 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6868 u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z519,Z4371,(R Z7723 u104 104),Z519⟩,⟨Z1478,(R Z5468 u115 115),Z1478,Z1478⟩,⟨(R Z2264 u12 12),Z6322,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3373,Z6978,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z751 71),(R Z4594 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1668 1),Z5594,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2463,(R Z6654 u104 104),Z2463,Z2463⟩,⟨Z3591,(R Z7140 u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3825,Z7367,(R u1 Z37 1)⟩,⟨Z1089,(R (R Z5130 u20 20) u84 84),Z1089,Z1089⟩,⟨(R Z1865 u104 104),(R (R Z5797 u107 107) u115 115),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6807 u68 68),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4176 u20 20) u84 84),Z7537,(R u71 Z330 71)⟩,⟨(R u121 Z1279 121),Z5256,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2117 121),Z6098,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6888,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z4415,(R (R Z7754 u28 28) u104 104),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1554,Z5495,Z1554,Z1554⟩,⟨Z2310,Z6394,Z2310,Z2310⟩,⟨Z3443,Z7019,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z823 1),Z4635,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1720,Z5632,Z1720,Z1720⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z6723 u68 68),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3632,Z7173,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3866,Z7419,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1125 u118 118),(R (R (R (R Z5160 u20 20) u84 84) u107 107) u115 115),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u102 Z1905 102),Z5833,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u120 Z2855 120),(R Z6825 u68 68),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z363 71),Z4227,(R Z7595 u28 28),(R u71 Z363 71)⟩,⟨(R Z1365 u28 28),Z5290,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2166,Z6166,Z2166,Z2166⟩,⟨(R u126 Z3209 126),Z6918,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u14 Z653 14),(R Z4478 u107 107),(R Z7798 u104 104),(R u14 Z653 14)⟩,⟨(R u127 Z1589 127),(R Z5527 u115 115),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2345 u125 125),Z6478,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3491,Z7060,Z3491,Z3491⟩⟩,⟨⟨(R u26 Z884 26),Z4679,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u102 Z1755 102),Z5670,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2570,(R Z6742 u68 68),Z2570,Z2570⟩,⟨Z3690,Z7225,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4123 u20 20) u84 84),Z7465,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5185 u20 20) u84 84) u115 115),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1986 7),(R Z5963 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2944 57),(R Z6848 u68 68),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4336 u107 107),(R (R Z7647 u28 28) u104 104),(R u65 Z430 65)⟩,⟨Z1392,Z5433,Z1392,Z1392⟩,⟨Z2207,Z6226,Z2207,Z2207⟩,⟨Z3324,Z6947,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z714 7),Z4559,Z7830,(R u7 Z714 7)⟩,⟨Z1634,Z5559,Z1634,Z1634⟩,⟨Z2401,(R Z6566 u28 28),Z2401,Z2401⟩,⟨Z3534,(R Z7090 u104 104),Z3534,Z3534⟩⟩,⟨⟨(R Z941 u20 20),(R (R Z5069 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1813 u107 107),(R Z5693 u115 115),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2612 u118 118),(R Z6762 u68 68),(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3729,Z7290,Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3739,Z7298,(R u1 Z5 1)⟩,⟨(R (R Z967 u84 84) u115 115),(R (R (R Z5093 u20 20) u84 84) u107 107),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨Z1819,Z5703,Z1819,Z1819⟩,⟨Z2629,(R Z6771 u68 68),Z2629,Z2629⟩⟩,⟨⟨Z247,(R (R Z4134 u20 20) u84 84),Z7472,Z247⟩,⟨(R u71 Z1171 71),Z5212,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1995 7),(R Z5982 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2949 121),(R Z6856 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u14 Z458 14),Z4343,Z7683,(R u14 Z458 14)⟩,⟨(R u76 Z1439 76),(R Z5445 u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2242,(R Z6254 u28 28),Z2242,Z2242⟩,⟨Z3333,Z6955,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z723 7),Z4567,(R Z7845 u104 104),(R u7 Z723 7)⟩,⟨Z1644,(R Z5567 u115 115),Z1644,Z1644⟩,⟨Z2429,Z6602,Z2429,Z2429⟩,⟨Z3551,(R Z7102 u104 104),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3784,Z7332,(R u65 Z26 65)⟩,⟨Z1070,(R (R Z5115 u20 20) u84 84),Z1070,Z1070⟩,⟨Z1835,Z5775,Z1835,Z1835⟩,⟨Z2722,(R Z6789 u68 68),Z2722,Z2722⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4162 u20 20) u84 84),(R Z7517 u104 104),(R u71 Z318 71)⟩,⟨(R Z1229 u84 84),Z5241,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2056 u38 38) u56 56),Z6038,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u57 Z3021 57),(R (R Z6876 u68 68) u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z545 u107 107),Z4383,(R Z7739 u28 28),(R Z545 u107 107)⟩,⟨Z1490,(R (R Z5476 u107 107) u115 115),Z1490,Z1490⟩,⟨(R u76 Z2283 76),Z6350,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3384,(R Z6992 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u76 Z790 76),(R Z4608 u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1692 65),(R Z5612 u115 115),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2478 u64 64),Z6690,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3609,(R Z7153 u104 104),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3839,Z7380,(R u1 Z42 1)⟩,⟨Z1103,(R (R Z5136 u20 20) u84 84),Z1103,Z1103⟩,⟨Z1871,(R Z5805 u107 107),Z1871,Z1871⟩,⟨(R u62 Z2781 62),(R Z6812 u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4195,Z7566,(R u7 Z335 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5272 u115 115),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2136,Z6118,Z2136,Z2136⟩,⟨(R Z3120 u128 128),Z6893,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z599,(R Z4434 u107 107),(R (R Z7762 u28 28) u104 104),Z599⟩,⟨(R Z1576 u63 63),Z5513,(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨Z2320,Z6422,Z2320,Z2320⟩,⟨Z3452,(R Z7030 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z845 65),Z4651,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1737 u38 38),Z5639,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u57 Z2518 57),(R Z6729 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3645,(R Z7183 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3876,(R Z7444 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5167 u20 20) u84 84) u115 115),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u102 Z1957 102),(R Z5845 u115 115),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R Z6834 u68 68) u104 104),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4314,Z7614,(R u1 Z392 1)⟩,⟨Z1374,(R Z5298 u115 115),Z1374,Z1374⟩,⟨Z2183,Z6183,Z2183,Z2183⟩,⟨(R u127 Z3257 127),Z6923,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u14 Z663 14),Z4489,(R Z7809 u104 104),(R u14 Z663 14)⟩,⟨(R u127 Z1595 127),Z5544,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u62 Z2354 62),Z6510,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3505,Z7070,Z3505,Z3505⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4716,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1765,(R Z5676 u107 107),Z1765,Z1765⟩,⟨(R Z2582 u58 58),(R Z6747 u68 68),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3707,Z7244,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3758,(R Z7302 u104 104),(R u1 Z13 1)⟩,⟨Z1032,(R (R (R Z5097 u20 20) u84 84) u115 115),Z1032,Z1032⟩,⟨Z1823,(R (R Z5756 u107 107) u115 115),Z1823,Z1823⟩,⟨Z2637,(R Z6775 u68 68),Z2637,Z2637⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z4139 u20 20) u84 84),Z7484,(R u102 Z289 102)⟩,⟨Z1182,Z5216,Z1182,Z1182⟩,⟨(R u71 Z2018 71),(R Z5998 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2955 121),(R Z6861 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4348,(R Z7693 u28 28),(R (R Z491 u78 78) u90 90)⟩,⟨Z1461,(R Z5449 u115 115),Z1461,Z1461⟩,⟨Z2247,Z6294,Z2247,Z2247⟩,⟨Z3351,(R Z6966 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z739 71),Z4575,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1655 u128 128),(R Z5577 u115 115),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u127 Z2437 127),Z6630,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3568,(R Z7113 u104 104),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3801,Z7337,(R u65 Z30 65)⟩,⟨Z1076,(R (R Z5120 u20 20) u84 84),Z1076,Z1076⟩,⟨Z1839,Z5784,Z1839,Z1839⟩,⟨Z2741,(R Z6794 u68 68),Z2741,Z2741⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4167 u20 20) u84 84),(R Z7523 u28 28),(R u71 Z322 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5248,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u57 Z2093 57),(R Z6062 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3034 57),(R Z6880 u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z578 76),Z4390,(R Z7746 u28 28),(R u76 Z578 76)⟩,⟨(R Z1498 u125 125),Z5482,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u76 Z2287 76),Z6366,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3390,(R Z6999 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u76 Z802 76),Z4622,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u65 Z1700 65),(R Z5619 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2484,(R Z6716 u68 68),Z2484,Z2484⟩,⟨Z3613,Z7157,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3858,Z7399,(R u65 Z66 65)⟩,⟨Z1108,(R (R Z5151 u20 20) u84 84),Z1108,Z1108⟩,⟨(R Z1895 u38 38),Z5817,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R (R Z2847 u56 56) u63 63),(R Z6816 u68 68),(R (R Z2847 u56 56) u63 63),(R (R Z2847 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z339 7),Z4202,(R Z7588 u28 28),(R u7 Z339 7)⟩,⟨Z1352,(R Z5278 u107 107),Z1352,Z1352⟩,⟨Z2154,Z6138,Z2154,Z2154⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6897,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z638,Z4446,(R Z7766 u28 28),Z638⟩,⟨Z1581,Z5517,Z1581,Z1581⟩,⟨Z2328,Z6438,Z2328,Z2328⟩,⟨Z3458,Z7046,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z853 65),Z4658,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1744 102),Z5648,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u121 Z2542 121),(R Z6733 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3656,Z7203,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3881,(R (R Z7448 u28 28) u104 104),(R Z164 u20 20)⟩,⟨(R u7 Z1141 7),(R (R (R Z5173 u20 20) u84 84) u115 115),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z5864 u115 115),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R Z6841 u28 28) u68 68),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4322,(R Z7624 u104 104),(R u65 Z415 65)⟩,⟨Z1379,Z5308,Z1379,Z1379⟩,⟨Z2188,Z6199,Z2188,Z2188⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6932,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z4498,(R Z7818 u104 104),(R (R u14 Z676 14) u30 30)⟩,⟨Z1606,Z5549,Z1606,Z1606⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z6538 u28 28),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3521,Z7075,Z3521,Z3521⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5061 u20 20) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1771,(R Z5682 u115 115),Z1771,Z1771⟩,⟨Z2589,(R Z6753 u68 68),Z2589,Z2589⟩,⟨Z3713,(R Z7256 u28 28),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3763,(R Z7310 u28 28),(R u1 Z17 1)⟩,⟨Z1049,(R (R Z5103 u20 20) u84 84),Z1049,Z1049⟩,⟨Z1827,Z5762,Z1827,Z1827⟩,⟨Z2674,(R Z6781 u68 68),Z2674,Z2674⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4150 u20 20) u84 84),Z7499,(R u7 Z304 7)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5223,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u71 Z2023 71),(R (R Z6010 u68 68) u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2962 121),(R Z6865 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z515 u12 12),Z4362,(R Z7713 u104 104),(R Z515 u12 12)⟩,⟨Z1474,Z5465,Z1474,Z1474⟩,⟨Z2254,(R Z6311 u28 28),Z2254,Z2254⟩,⟨Z3357,Z6975,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z746 71),Z4584,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1659,(R Z5589 u107 107),Z1659,Z1659⟩,⟨Z2454,Z6642,Z2454,Z2454⟩,⟨Z3574,(R Z7130 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3821,(R Z7356 u28 28),(R u65 Z34 65)⟩,⟨Z1083,(R (R Z5125 u20 20) u84 84),Z1083,Z1083⟩,⟨Z1847,(R Z5792 u107 107),Z1847,Z1847⟩,⟨Z2758,(R (R Z6801 u68 68) u104 104),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4172 u20 20) u84 84) u115 115),(R Z7527 u28 28),(R u71 Z327 71)⟩,⟨(R u121 Z1274 121),Z5252,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2102 57),(R Z6082 u104 104),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3071,Z6885,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z585 76),Z4406,(R Z7751 u28 28),(R u76 Z585 76)⟩,⟨(R u126 Z1541 126),Z5490,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2300,(R Z6382 u104 104),Z2300,Z2300⟩,⟨Z3427,(R Z7011 u104 104),Z3427,Z3427⟩⟩,⟨⟨Z811,Z4627,Z811,Z811⟩,⟨Z1706,Z5626,Z1706,Z1706⟩,⟨(R Z2503 u128 128),(R Z6720 u68 68),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3618,(R Z7165 u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3862,(R Z7413 u28 28),(R u65 Z70 65)⟩,⟨Z1116,(R (R (R Z5157 u20 20) u84 84) u107 107),Z1116,Z1116⟩,⟨(R u102 Z1900 102),(R Z5823 u115 115),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2851 u63 63),(R Z6822 u68 68),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4220 u107 107),(R (R Z7592 u28 28) u104 104),(R u7 Z343 7)⟩,⟨Z1359,Z5285,Z1359,Z1359⟩,⟨(R Z2161 u58 58),Z6154,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6901,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R Z647 u78 78),Z4462,Z7780,(R Z647 u78 78)⟩,⟨Z1585,Z5524,Z1585,Z1585⟩,⟨Z2336,Z6466,Z2336,Z2336⟩,⟨Z3473,Z7056,Z3473,Z3473⟩⟩,⟨⟨Z864,Z4667,Z864,Z864⟩,⟨(R u102 Z1751 102),Z5666,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2560,(R Z6739 u68 68),Z2560,Z2560⟩,⟨Z3665,(R Z7217 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3939 u107 107),Z7461,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5179 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1977,(R Z5958 u68 68),Z1977,Z1977⟩,⟨(R u57 Z2941 57),(R (R Z6845 u28 28) u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4332,Z7641,(R u65 Z424 65)⟩,⟨Z1389,Z5425,Z1389,Z1389⟩,⟨Z2198,(R Z6214 u104 104),Z2198,Z2198⟩,⟨Z3321,Z6938,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z707 7),(R Z4555 u107 107),(R Z7825 u104 104),(R u7 Z707 7)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5554 u107 107) u115 115),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u126 Z2386 126),(R Z6554 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3528,(R Z7085 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z935,(R (R Z5066 u20 20) u84 84),Z935,Z935⟩,⟨Z1788,(R Z5688 u115 115),Z1788,Z1788⟩,⟨(R Z2607 u118 118),(R (R Z6759 u68 68) u104 104),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3719,Z7275,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3778,Z7316,(R u65 Z21 65)⟩,⟨Z1058,(R (R Z5109 u20 20) u84 84),Z1058,Z1058⟩,⟨Z1831,(R Z5769 u115 115),Z1831,Z1831⟩,⟨Z2706,(R Z6785 u68 68),Z2706,Z2706⟩⟩,⟨⟨(R u7 Z312 7),(R (R (R Z4156 u20 20) u84 84) u107 107),Z7508,(R u7 Z312 7)⟩,⟨Z1222,Z5233,Z1222,Z1222⟩,⟨(R Z2052 u38 38),(R Z6026 u68 68),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6869 u68 68) u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z520 76),Z4374,(R Z7725 u104 104),(R u76 Z520 76)⟩,⟨Z1481,Z5469,Z1481,Z1481⟩,⟨Z2279,(R Z6330 u104 104),Z2279,Z2279⟩,⟨Z3375,Z6979,Z3375,Z3375⟩⟩,⟨⟨Z754,(R Z4595 u107 107),Z754,Z754⟩,⟨(R u1 Z1669 1),Z5596,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2469,Z6658,Z2469,Z2469⟩,⟨Z3593,Z7145,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,Z7370,(R u1 Z38 1)⟩,⟨Z1095,(R (R Z5131 u20 20) u84 84),Z1095,Z1095⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5798 u107 107),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R Z6808 u28 28) u68 68),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4182 u20 20) u84 84),(R Z7547 u104 104),(R u71 Z331 71)⟩,⟨(R u121 Z1280 121),(R Z5268 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2119 121),Z6102,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6889,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),Z4416,(R Z7758 u28 28),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1558,Z5497,Z1558,Z1558⟩,⟨Z2313,Z6398,Z2313,Z2313⟩,⟨Z3445,Z7023,Z3445,Z3445⟩⟩,⟨⟨(R u1 Z825 1),Z4636,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1726,(R Z5633 u115 115),Z1726,Z1726⟩,⟨Z2507,(R Z6724 u68 68),Z2507,Z2507⟩,⟨Z3633,Z7174,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3868,Z7427,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1126 u118 118),(R (R (R Z5161 u20 20) u84 84) u107 107),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1911,(R Z5838 u115 115),Z1911,Z1911⟩,⟨(R u127 (R u120 Z2859 120) 127),(R (R Z6829 u28 28) u68 68),(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨(R u71 Z368 71),Z4239,(R Z7596 u28 28),(R u71 Z368 71)⟩,⟨Z1369,Z5292,Z1369,Z1369⟩,⟨Z2171,Z6170,Z2171,Z2171⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z6919,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u14 Z654 14),Z4482,Z7799,(R u14 Z654 14)⟩,⟨Z1590,Z5528,Z1590,Z1590⟩,⟨(R Z2346 u125 125),Z6486,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3495,Z7061,Z3495,Z3495⟩⟩,⟨⟨(R Z887 u20 20),Z4680,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1756 102),(R Z5672 u107 107),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2572,(R (R Z6743 u68 68) u104 104),Z2572,Z2572⟩,⟨Z3691,(R Z7228 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4124 u20 20) u84 84),Z7466,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5188 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1987 7),(R Z5966 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2945 57),(R Z6849 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4338,Z7667,(R u65 Z431 65)⟩,⟨Z1393,Z5436,Z1393,Z1393⟩,⟨Z2208,Z6230,Z2208,Z2208⟩,⟨Z3325,(R Z6949 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z716 7),Z4560,(R Z7834 u104 104),(R u7 Z716 7)⟩,⟨Z1637,Z5560,Z1637,Z1637⟩,⟨Z2402,Z6574,Z2402,Z2402⟩,⟨Z3545,Z7091,Z3545,Z3545⟩⟩,⟨⟨(R Z942 u20 20),(R (R Z5071 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1815 u107 107) u115 115),Z5694,(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,⟨Z2616,(R Z6764 u68 68),Z2616,Z2616⟩,⟨Z3732,Z7293,Z3732,Z3732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3741,Z7299,(R u1 Z6 1)⟩,⟨(R (R Z968 u84 84) u115 115),(R (R Z5094 u20 20) u84 84),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨Z1820,(R Z5753 u107 107),Z1820,Z1820⟩,⟨Z2632,(R Z6772 u68 68),Z2632,Z2632⟩⟩,⟨⟨(R u14 Z261 14),(R (R Z4135 u20 20) u84 84),(R Z7474 u104 104),(R u14 Z261 14)⟩,⟨(R u71 Z1172 71),(R Z5213 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1996 7),(R Z5986 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2951 121),(R (R Z6858 u68 68) u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),Z4344,(R Z7690 u28 28),(R u26 (R u14 Z459 14) 26)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5446,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2243,Z6262,Z2243,Z2243⟩,⟨Z3337,Z6957,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z725 7),Z4568,(R Z7846 u104 104),(R u7 Z725 7)⟩,⟨Z1646,Z5568,Z1646,Z1646⟩,⟨(R u127 Z2430 127),(R Z6610 u104 104),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3563,Z7109,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3786,(R Z7333 u28 28),(R u65 Z27 65)⟩,⟨Z1072,(R (R Z5117 u20 20) u84 84),Z1072,Z1072⟩,⟨Z1836,Z5777,Z1836,Z1836⟩,⟨Z2725,(R Z6790 u68 68),Z2725,Z2725⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4163 u20 20) u84 84),Z7518,(R u71 Z319 71)⟩,⟨Z1235,(R Z5242 u115 115),Z1235,Z1235⟩,⟨Z2083,Z6042,Z2083,Z2083⟩,⟨(R u57 Z3022 57),(R (R Z6877 u68 68) u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4385 u107 107),(R Z7741 u28 28),(R u76 Z573 76)⟩,⟨(R Z1495 u125 125),(R Z5477 u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u76 Z2284 76),Z6354,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3385,(R Z6994 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z791 76),(R Z4614 u107 107),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1694 65),Z5613,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2479 u64 64),(R Z6713 u68 68),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3610,Z7154,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3840,(R Z7383 u104 104),(R u1 Z43 1)⟩,⟨Z1104,(R (R (R Z5148 u20 20) u84 84) u107 107),Z1104,Z1104⟩,⟨Z1885,(R (R Z5807 u107 107) u115 115),Z1885,Z1885⟩,⟨(R u62 Z2790 62),(R (R Z6813 u68 68) u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4196,(R Z7568 u28 28),(R u7 Z336 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5273,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2141,Z6122,Z2141,Z2141⟩,⟨(R Z3123 u128 128),Z6894,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u14 Z609 14),Z4438,(R Z7763 u28 28),(R u14 Z609 14)⟩,⟨(R Z1577 u63 63),Z5514,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2321,Z6426,Z2321,Z2321⟩,⟨Z3454,Z7032,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z847 65),Z4652,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1739 102),Z5641,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u57 Z2522 57),(R Z6730 u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3647,Z7184,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3877,(R Z7445 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5168 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u102 Z1959 102),Z5848,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z6835 u68 68),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u1 Z396 1),Z4315,(R Z7618 u104 104),(R u1 Z396 1)⟩,⟨Z1375,Z5299,Z1375,Z1375⟩,⟨Z2185,Z6186,Z2185,Z2185⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z6924,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u14 Z665 14),Z4491,(R Z7810 u104 104),(R u14 Z665 14)⟩,⟨(R u127 Z1597 127),Z5545,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6514 u104 104),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3506,(R Z7072 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5058 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1767,(R Z5678 u107 107),Z1767,Z1767⟩,⟨(R Z2584 u58 58),(R Z6748 u68 68),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3708,(R Z7250 u28 28),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3759,Z7307,(R u1 Z14 1)⟩,⟨Z1041,(R (R Z5098 u20 20) u84 84),Z1041,Z1041⟩,⟨Z1824,(R Z5757 u107 107),Z1824,Z1824⟩,⟨Z2666,(R Z6776 u68 68),Z2666,Z2666⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4140 u20 20) u84 84),Z7486,(R u102 Z292 102)⟩,⟨(R Z1203 u20 20),(R Z5217 u115 115),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2019 71),(R Z6002 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2956 121),(R Z6862 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z493,(R Z4350 u115 115),Z7698,Z493⟩,⟨(R Z1469 u30 30),Z5450,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2248,Z6298,Z2248,Z2248⟩,⟨Z3352,Z6971,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z740 71),Z4576,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1656 u128 128),(R Z5579 u115 115),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u127 Z2441 127),(R Z6634 u104 104),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3569,Z7114,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3803,Z7346,(R u65 Z31 65)⟩,⟨Z1077,(R (R Z5121 u20 20) u84 84),Z1077,Z1077⟩,⟨Z1842,(R Z5789 u107 107),Z1842,Z1842⟩,⟨Z2744,(R Z6795 u68 68),Z2744,Z2744⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4168 u20 20) u84 84),(R Z7524 u28 28),(R u71 Z324 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5249 u107 107),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u57 Z2095 57),Z6066,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z6881 u68 68),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u76 Z579 76),Z4391,(R Z7748 u28 28),(R u76 Z579 76)⟩,⟨(R Z1499 u125 125),Z5486,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u76 Z2288 76),Z6370,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3422,(R Z7004 u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u76 Z803 76),Z4623,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u65 Z1701 65),(R (R Z5620 u107 107) u115 115),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2487,(R Z6717 u68 68),Z2487,Z2487⟩,⟨Z3614,(R Z7158 u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3859,(R Z7401 u28 28),(R u65 Z67 65)⟩,⟨Z1110,(R (R (R Z5152 u20 20) u84 84) u115 115),Z1110,Z1110⟩,⟨Z1897,(R Z5818 u115 115),Z1897,Z1897⟩,⟨(R Z2848 u56 56),(R Z6817 u68 68),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z340 7),Z4205,(R Z7589 u28 28),(R u7 Z340 7)⟩,⟨Z1353,(R Z5279 u107 107),Z1353,Z1353⟩,⟨(R Z2157 u58 58),Z6142,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u62 Z3181 62),Z6898,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z641,Z4447,(R Z7768 u28 28),Z641⟩,⟨Z1582,Z5519,Z1582,Z1582⟩,⟨Z2330,Z6446,Z2330,Z2330⟩,⟨Z3469,(R Z7048 u104 104),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z854 65),Z4659,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1746,(R Z5663 u107 107),Z1746,Z1746⟩,⟨(R u121 Z2550 121),(R Z6735 u68 68),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3658,(R Z7205 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z3903 u20 20) u84 84),(R Z7449 u28 28),(R (R Z165 u12 12) u20 20)⟩,⟨(R u7 Z1143 7),(R (R Z5174 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z5883,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u57 Z2938 57),(R (R Z6842 u28 28) u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4329,Z7628,(R u65 Z418 65)⟩,⟨Z1384,Z5419,Z1384,Z1384⟩,⟨Z2191,Z6202,Z2191,Z2191⟩,⟨Z3317,Z6934,Z3317,Z3317⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4506,Z7820,(R (R u14 Z677 14) u30 30)⟩,⟨Z1614,(R Z5551 u107 107),Z1614,Z1614⟩,⟨(R u126 Z2377 126),(R Z6542 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3524,(R Z7077 u104 104),Z3524,Z3524⟩⟩,⟨⟨Z917,(R (R Z5063 u20 20) u84 84),Z917,Z917⟩,⟨Z1773,Z5683,Z1773,Z1773⟩,⟨Z2590,(R (R Z6754 u28 28) u68 68),Z2590,Z2590⟩,⟨Z3715,(R Z7267 u104 104),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3764,Z7311,(R u1 Z18 1)⟩,⟨Z1051,(R (R Z5105 u20 20) u84 84),Z1051,Z1051⟩,⟨Z1828,Z5764,Z1828,Z1828⟩,⟨Z2680,(R Z6782 u68 68),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4151 u20 20) u84 84),Z7503,(R u7 Z305 7)⟩,⟨Z1210,Z5225,Z1210,Z1210⟩,⟨Z2035,(R Z6014 u68 68),Z2035,Z2035⟩,⟨(R u121 Z2963 121),(R Z6866 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z517 u12 12),Z4364,Z7714,(R Z517 u12 12)⟩,⟨Z1475,Z5466,Z1475,Z1475⟩,⟨Z2256,Z6314,Z2256,Z2256⟩,⟨Z3359,Z6976,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z748 71),(R Z4590 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1663 1),Z5591,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2459,Z6646,Z2459,Z2459⟩,⟨Z3579,(R (R Z7132 u28 28) u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z35,Z3823,(R (R Z7357 u28 28) u104 104),Z35⟩,⟨Z1086,(R (R Z5128 u20 20) u84 84),Z1086,Z1086⟩,⟨Z1852,(R Z5794 u107 107),Z1852,Z1852⟩,⟨Z2761,(R Z6802 u68 68),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4174 u20 20) u84 84),(R Z7530 u28 28),(R u71 Z328 71)⟩,⟨(R u121 Z1276 121),(R Z5253 u115 115),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2105,Z6086,Z2105,Z2105⟩,⟨(R (R Z3092 u58 58) u64 64),Z6886,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z588 76),Z4407,(R Z7752 u28 28),(R u76 Z588 76)⟩,⟨(R (R Z1547 u78 78) u90 90),Z5492,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2302,Z6386,Z2302,Z2302⟩,⟨Z3428,(R Z7017 u104 104),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z814 1),Z4628,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,Z5628,Z1712,Z1712⟩,⟨(R (R Z2504 u104 104) u128 128),(R (R Z6721 u28 28) u68 68),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3619,(R Z7166 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3863,Z7416,(R u65 Z71 65)⟩,⟨Z1119,(R (R (R Z5158 u20 20) u84 84) u107 107),Z1119,Z1119⟩,⟨(R u102 Z1902 102),Z5824,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u127 (R u120 Z2853 120) 127),(R Z6823 u68 68),(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩⟩,⟨⟨(R u7 Z344 7),Z4223,(R Z7593 u28 28),(R u7 Z344 7)⟩,⟨(R Z1363 u28 28),Z5286,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2162 u58 58),Z6158,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u126 Z3205 126),Z6905,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z649 u78 78),Z4464,(R Z7787 u104 104),(R Z649 u78 78)⟩,⟨(R u127 Z1586 127),Z5525,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2342 u125 125),Z6471,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3488,(R Z7058 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u26 Z873 26),Z4668,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1752,(R Z5667 u115 115),Z1752,Z1752⟩,⟨Z2564,(R Z6740 u68 68),Z2564,Z2564⟩,⟨Z3670,(R Z7222 u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3947,(R Z7463 u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5181 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1981 7),(R Z5959 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2942 57),(R (R Z6846 u28 28) u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4334 u107 107),(R Z7645 u28 28),(R u65 Z427 65)⟩,⟨Z1390,(R Z5426 u115 115),Z1390,Z1390⟩,⟨Z2202,Z6218,Z2202,Z2202⟩,⟨Z3322,Z6939,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z710 7),(R Z4556 u107 107),Z7827,(R u7 Z710 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5555 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z6558 u28 28),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3530,Z7087,Z3530,Z3530⟩⟩,⟨⟨(R Z938 u20 20),(R (R Z5067 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1790,Z5689,Z1790,Z1790⟩,⟨(R Z2608 u118 118),(R Z6760 u68 68),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3722,(R Z7283 u104 104),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3780,Z7320,(R u65 Z22 65)⟩,⟨Z1060,(R (R (R Z5110 u20 20) u84 84) u115 115),Z1060,Z1060⟩,⟨Z1832,Z5770,Z1832,Z1832⟩,⟨(R u120 Z2709 120),(R Z6786 u68 68),(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4158 u20 20) u84 84),Z7510,(R u7 Z314 7)⟩,⟨(R u120 Z1223 120),Z5237,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R Z2053 u38 38) u56 56),Z6030,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6870 u68 68),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z522 76),Z4375,(R Z7734 u28 28),(R u76 Z522 76)⟩,⟨Z1484,Z5471,Z1484,Z1484⟩,⟨Z2280,Z6334,Z2280,Z2280⟩,⟨Z3378,Z6980,Z3378,Z3378⟩⟩,⟨⟨Z758,(R Z4598 u107 107),Z758,Z758⟩,⟨(R u1 Z1672 1),(R Z5608 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2472,(R Z6674 u104 104),Z2472,Z2472⟩,⟨Z3594,(R Z7147 u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3833,Z7375,(R u1 Z39 1)⟩,⟨(R Z1098 u30 30),(R (R Z5132 u20 20) u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z5800 u107 107),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6809 u68 68),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4183 u20 20) u84 84),Z7548,(R u71 Z332 71)⟩,⟨(R Z1282 u90 90),Z5269,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 Z2126 121),Z6106,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3117,Z6890,Z3117,Z3117⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z4422,(R (R Z7759 u28 28) u104 104),(R u76 (R Z596 u68 68) 76)⟩,⟨Z1559,(R Z5501 u115 115),Z1559,Z1559⟩,⟨Z2316,Z6402,Z2316,Z2316⟩,⟨Z3446,(R Z7027 u104 104),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z827 1),Z4642,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1732,Z5634,Z1732,Z1732⟩,⟨(R u57 Z2509 57),(R (R Z6726 u68 68) u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3641,Z7176,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3873,Z7428,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1127 u118 118),(R (R (R Z5163 u20 20) u84 84) u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1914,Z5839,Z1914,Z1914⟩,⟨(R u127 (R u120 Z2860 120) 127),(R Z6831 u68 68),(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),Z4246,Z7601,(R (R Z386 u68 68) u104 104)⟩,⟨Z1370,(R Z5293 u115 115),Z1370,Z1370⟩,⟨Z2173,Z6174,Z2173,Z2173⟩,⟨(R u127 Z3254 127),Z6920,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u14 Z656 14),Z4484,Z7800,(R u14 Z656 14)⟩,⟨Z1591,Z5530,Z1591,Z1591⟩,⟨(R Z2347 u125 125),Z6490,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3498,Z7062,Z3498,Z3498⟩⟩,⟨⟨Z897,Z4686,Z897,Z897⟩,⟨(R u102 Z1757 102),(R Z5673 u107 107),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2576,(R Z6744 u68 68),Z2576,Z2576⟩,⟨Z3694,Z7232,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4130 u20 20) u84 84),(R Z7469 u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),Z5208,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1990 7),(R Z5970 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2946 57),(R (R Z6851 u68 68) u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z436,Z4339,(R Z7668 u104 104),Z436⟩,⟨(R u76 Z1426 76),Z5437,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2209,Z6231,Z2209,Z2209⟩,⟨Z3326,Z6950,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z719 7),Z4562,Z7838,(R u7 Z719 7)⟩,⟨Z1638,Z5562,Z1638,Z1638⟩,⟨Z2406,Z6578,Z2406,Z2406⟩,⟨Z3546,Z7092,Z3546,Z3546⟩⟩,⟨⟨Z943,(R (R Z5089 u20 20) u84 84),Z943,Z943⟩,⟨(R (R Z1816 u107 107) u115 115),Z5696,(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,⟨Z2619,(R Z6766 u68 68),Z2619,Z2619⟩,⟨Z3733,Z7294,Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39425 ok39425)
