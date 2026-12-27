import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s21480 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12214681654) (lf 155653) (lf 155653)) (node (lf 11611234445) (lf 134701583564842) (lf 11611234445) (lf 11611234445)) (lf 1843353) (lf 3326251)) (node (node (lf 109960357789828) (lf 136354475212896) (lf 109960357789828) (lf 109960357789828)) (node (lf 1564735) (lf 882806691161735176) (lf 1564735) (lf 1564735)) (lf 193520556818524) (lf 3391859)) (node (node (lf 954846693886673028) (lf 1144034160576118874) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 125908377247941) (lf 101166210482214) (lf 125908377247941) (lf 125908377247941)) (lf 1007735) (lf 774702701744554008)) (node (node (lf 15101075615) (lf 1130496975025029142) (lf 15101075615) (lf 15101075615)) (lf 112713499443340) (lf 1810621) (lf 954875276826345512))) (node (node (node (lf 1335431) (lf 8486484158687564480566) (lf 1335431) (lf 1335431)) (node (lf 1564847) (lf 16845832302) (lf 1564847) (lf 1564847)) (lf 122610379350219) (lf 3195205)) (node (node (lf 112711552835717) (lf 981890278997311552) (lf 112711552835717) (lf 112711552835717)) (node (lf 1144019871287591070) (lf 7231790286609372577804) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 1876069) (lf 3506557)) (node (node (lf 1253401) (lf 1130511267736879112) (lf 1253401) (lf 1253401)) (lf 13893181639) (lf 2023651) (lf 125354526933016)) (node (node (lf 15235063971) (lf 1130494776270176282) (lf 15235063971) (lf 15235063971)) (lf 14966972619) (lf 3252619) (lf 7822239236948668891180))) (node (node (node (lf 4630618117) (lf 139650862661696) (lf 4630618117) (lf 4630618117)) (node (lf 169328146415636) (lf 1130514570432561222) (lf 169328146415636) (lf 169328146415636)) (lf 6241820749) (lf 3277139)) (node (node (lf 1695879) (lf 9372062992111659581512) (lf 1695879) (lf 1695879)) (node (lf 1597507) (lf 828753600833699860) (lf 1597507) (lf 1597507)) (lf 15504007367) (lf 918828887084204043)) (node (node (lf 12416393353) (lf 1103473177566429196) (lf 12416393353) (lf 12416393353)) (lf 13490495625) (lf 8121147447) (lf 9150593950447406153752)) (node (node (lf 125905692565667) (lf 1103489671851704356) (lf 125905692565667) (lf 125905692565667)) (lf 14698586323) (lf 3326221) (lf 7527172396562072010796))) (node (node (node (lf 188423) (lf 139651667968076) (lf 188423) (lf 188423)) (node (lf 105015642742935) (lf 138003608354910) (lf 105015642742935) (lf 105015642742935)) (lf 12913288357382577569822) (lf 3375461)) (node (node (lf 12013723795) (lf 9372062994310682837068) (lf 12013723795) (lf 12013723795)) (node (lf 8338874188302428700867) (lf 101165136740374) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 61030211084331) (lf 1138794)) (node (node (lf 2080595991) (lf 1130485979774369812) (lf 2080595991) (lf 2080595991)) (lf 981896882577490058) (lf 25233924214) (lf 1035927976698888232)) (node (node (lf 1035927981531652230) (lf 1130512369261789222) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 9003002017000365523092) (lf 3195163) (lf 8412724198492798189612)))) (node (node (node (node (lf 286731) (lf 864791191127326774) (lf 286731) (lf 286731)) (node (lf 12684992653) (lf 138000118693930) (lf 12684992653) (lf 12684992653)) (lf 15101239449) (lf 3473717)) (node (node (lf 106507) (lf 139653278580836) (lf 106507) (lf 106507)) (node (lf 11732417495893667069982) (lf 999900281473581064) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 1843423) (lf 3424633)) (node (node (lf 84022336846697872777953286) (lf 1144050653250650218) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8412670172896167502018) (lf 882809992917844030) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1007715) (lf 1026904284635398168)) (node (node (lf 123158188507288) (lf 1103489670912180246) (lf 123158188507288) (lf 123158188507288)) (lf 1695823) (lf 69826438225983) (lf 981901273039798312))) (node (node (node (lf 1597579) (lf 9371972910223507357750) (lf 1597579) (lf 1597579)) (node (lf 1433773) (lf 138001460625470) (lf 1433773) (lf 1433773)) (lf 9224371956933029675162) (lf 3260743)) (node (node (lf 112161729912970) (lf 918844282260521032) (lf 112161729912970) (lf 112161729912970)) (node (lf 21475369022) (lf 8191020978444014092300) (lf 21475369022) (lf 21475369022)) (lf 1603336999258325028) (lf 3408255)) (node (node (lf 10268893333) (lf 134699301863432) (lf 10268893333) (lf 10268893333)) (lf 44535120453701) (lf 2056403) (lf 7822284261949826400280)) (node (node (lf 12013887651) (lf 1130507970409906202) (lf 12013887651) (lf 12013887651)) (lf 53331750412361) (lf 3350935) (lf 9150404810258172526636))) (node (node (node (lf 10000343173) (lf 123158724870216) (lf 10000343173) (lf 10000343173)) (node (lf 34638307680279) (lf 134703462858822) (lf 34638307680279) (lf 34638307680279)) (lf 14832853205) (lf 3490133)) (node (node (lf 927837191354269830) (lf 954875278302806092) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 5033746499) (lf 101165002522644) (lf 5033746499) (lf 5033746499)) (lf 15503777959) (lf 1008906381149601846)) (node (node (lf 6107127827) (lf 1130507969470382092) (lf 6107127827) (lf 6107127827)) (lf 58829979623499) (lf 17114800375) (lf 819749693805658152)) (node (node (lf 1026915284114751620) (lf 1130514568150859812) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 14698569923) (lf 3260687) (lf 7822338316140471222316))) (node (node (node (lf 1237127) (lf 14227947604) (lf 1237127) (lf 1237127)) (node (lf 9076626847213796245654) (lf 7231790284410349322248) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 17114603743) (lf 3506533)) (node (node (lf 7748434236364146507923) (lf 9150566961834990714964) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 46734412161093) (lf 101165405175834) (lf 46734412161093) (lf 46734412161093)) (lf 109412288167125515646877738) (lf 1008911878707740736)) (node (node (lf 6375596055) (lf 134702523645972) (lf 6375596055) (lf 6375596055)) (lf 44535388921869) (lf 1040507) (lf 13690830888)) (node (node (lf 1400875) (lf 137999850012710) (lf 1400875) (lf 1400875)) (lf 1826967) (lf 3195173) (lf 9150611975841031946284)))) (node (node (node (node (lf 548899) (lf 8265060179407863906358) (lf 548899) (lf 548899)) (node (lf 3154468903) (lf 134703463465030) (lf 3154468903) (lf 3154468903)) (lf 1794139) (lf 3277119)) (node (node (lf 1155211) (lf 16643981418) (lf 1155211) (lf 1155211)) (node (lf 140200686117047) (lf 74774173319176) (lf 140200686117047) (lf 140200686117047)) (lf 7181475939) (lf 3539321)) (node (node (lf 10256632915856606773254) (lf 1130488177992351752) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8412670172895966150788) (lf 891820490707484740) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 811059) (lf 100065759117336)) (node (node (lf 2885984291) (lf 1130514567211335702) (lf 2885984291) (lf 2885984291)) (lf 7449747535) (lf 140204310257855) (lf 119853881704488))) (node (node (node (lf 7158066364012550996100) (lf 109964048269376) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466419) (lf 1103490773510832196) (lf 1466419) (lf 1466419)) (lf 1810525) (lf 3244363)) (node (node (lf 385055) (lf 9150566955237920948296) (lf 385055) (lf 385055)) (node (lf 12953575613) (lf 7453223273088327909388) (lf 12953575613) (lf 12953575613)) (lf 15369789605) (lf 112159246352395)) (node (node (lf 1253527) (lf 137997836992520) (lf 1253527) (lf 1253527)) (lf 13490512069) (lf 1728691) (lf 9150485864056349065240)) (node (node (lf 6778298403) (lf 137999044706330) (lf 6778298403) (lf 6778298403)) (lf 12396576851988690042896) (lf 3178761) (lf 112161729380396))) (node (node (node (lf 11074117765) (lf 136352864600136) (lf 11074117765) (lf 11074117765)) (node (lf 65424633159703) (lf 1130525565817438282) (lf 65424633159703) (lf 65424633159703)) (lf 14832804045) (lf 3162463)) (node (node (lf 1204243) (lf 8412724216084984234060) (lf 1204243) (lf 1204243)) (node (lf 13624713411) (lf 7453367392674450538516) (lf 13624713411) (lf 13624713411)) (lf 1892581) (lf 13691347020)) (node (node (lf 981871590588432522) (lf 1103492968776024076) (lf 981871590588432522) (lf 981871590588432522)) (lf 99740291179273090748661770) (lf 2089207) (lf 1008900880973791272)) (node (node (lf 56628540153895) (lf 134701181157412) (lf 56628540153895) (lf 56628540153895)) (lf 1531274456545771588) (lf 3211543) (lf 8486421102795223040044))) (node (node (node (lf 22541666230281) (lf 125358956118106) (lf 22541666230281) (lf 22541666230281)) (node (lf 105565532897432) (lf 828744803935240200) (lf 105565532897432) (lf 105565532897432)) (lf 17114587355) (lf 3457387)) (node (node (lf 5704458261) (lf 9371972926716181774420) (lf 5704458261) (lf 5704458261)) (node (lf 97926090784102505085681668) (lf 909828290805055524) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 7315693645) (lf 1117004867103031372)) (node (node (lf 1564831) (lf 1130512368053829652) (lf 1564831) (lf 1564831)) (lf 44535388872717) (lf 2056411) (lf 15301640232)) (node (node (lf 10994736874783047434250) (lf 137999850258470) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 14966907031) (lf 3309863) (lf 105565330604086)))) (node (node (node (node (lf 1204357) (lf 9371864823832450269238) (lf 1204357) (lf 1204357)) (node (lf 7449468967) (lf 16845832272) (lf 7449468967) (lf 7449468967)) (lf 52232909905947) (lf 3440961)) (node (node (lf 1155085) (lf 9150503900445091135552) (lf 1155085) (lf 1155085)) (node (lf 140200551833759) (lf 6124985642184786214924) (lf 140200551833759) (lf 140200551833759)) (lf 15369789635) (lf 3391869)) (node (node (lf 12282175639) (lf 134702523547656) (lf 12282175639) (lf 12282175639)) (node (lf 12027628456416746422278) (lf 999907981276201030) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 2007267) (lf 112160387203096)) (node (node (lf 6644129827) (lf 134700241633302) (lf 6644129827) (lf 6644129827)) (lf 6375989319) (lf 3162371) (lf 125351439925288))) (node (node (node (lf 2483101701) (lf 123158187999296) (lf 2483101701) (lf 2483101701)) (node (lf 12282388627) (lf 138001863278660) (lf 12282388627) (lf 12282388627)) (lf 761947) (lf 3178833)) (node (node (lf 1433739) (lf 1026930673317609544) (lf 1433739) (lf 1433739)) (node (lf 12953559225) (lf 909828289194442764) (lf 12953559225) (lf 12953559225)) (lf 65428391780423) (lf 125353654517800)) (node (node (lf 12416393365) (lf 1130485979237498892) (lf 12416393365) (lf 12416393365)) (lf 13490512009) (lf 2007253) (lf 8486457120597125791768)) (node (node (lf 6778331173) (lf 1103475378200330276) (lf 6778331173) (lf 6778331173)) (lf 6107603027) (lf 3326217) (lf 125355869110316))) (node (node (node (lf 13221798021) (lf 125358016593996) (lf 13221798021) (lf 13221798021)) (node (lf 105015777091751) (lf 138003608223824) (lf 105015777091751) (lf 105015777091751)) (lf 69825498701855) (lf 3408225)) (node (node (lf 1812127763) (lf 9150611993433217990732) (lf 1812127763) (lf 1812127763)) (node (lf 14161600707) (lf 828752501456273430) (lf 14161600707) (lf 14161600707)) (lf 1876169) (lf 15033524320)) (node (node (lf 1812111373) (lf 1103503963892465676) (lf 1812111373) (lf 1812111373)) (lf 120410282221763) (lf 2023607) (lf 1144008871808172072)) (node (node (lf 88859811120685952352403462) (lf 101166210834470) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 14295916741) (lf 3326231) (lf 8265096202707324796972))) (node (node (node (lf 79790579942186610048679940) (lf 139652607492186) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1116998273120780440) (lf 828752500516749320) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 17114587295) (lf 3309935)) (node (node (lf 117108257235077) (lf 9372062998708729348180) (lf 117108257235077) (lf 117108257235077)) (node (lf 125908377182403) (lf 855785095410728998) (lf 125908377182403) (lf 125908377182403)) (lf 69826438291535) (lf 1117015861950873696)) (node (node (lf 14966579355) (lf 1103472078725873686) (lf 14966579355) (lf 14966579355)) (lf 112713566560397) (lf 2056413) (lf 981890277923356712)) (node (node (lf 1417261) (lf 1103489672254357546) (lf 1417261) (lf 1417261)) (lf 2040021) (lf 3195179) (lf 119858981978166))))) (node (node (node (node (node (lf 286725) (lf 136351656640566) (lf 286725) (lf 286725)) (node (lf 95119232770189) (lf 138000118448170) (lf 95119232770189) (lf 95119232770189)) (lf 1646745) (lf 3375413)) (node (node (lf 900803497552822404) (lf 139653010145376) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 69823350956087) (lf 891813890416492552) (lf 69823350956087) (lf 69823350956087)) (lf 193520556802128) (lf 3252619)) (node (node (lf 116558232961156) (lf 9150621011627589025888) (lf 116558232961156) (lf 116558232961156)) (node (lf 117111747289221) (lf 999900283486847014) (lf 117111747289221) (lf 117111747289221)) (lf 974947) (lf 10200875032)) (node (node (lf 12886196376) (lf 134702523662358) (lf 12886196376) (lf 12886196376)) (lf 120960038027404) (lf 137455329837244) (lf 1008918473160097832))) (node (node (node (lf 1597575) (lf 9371927874227233570870) (lf 1597575) (lf 1597575)) (node (lf 11745452199) (lf 1130511271360757822) (lf 11745452199) (lf 11745452199)) (lf 122610245066907) (lf 3162439)) (node (node (lf 94567463469188) (lf 9150593972437638709312) (lf 94567463469188) (lf 94567463469188)) (node (lf 9371810785588483047582) (lf 7305577262904345001996) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 59930162274341) (lf 3539325)) (node (node (lf 13745439023113) (lf 1103490769484300296) (lf 13745439023113) (lf 13745439023113)) (lf 15503843527) (lf 2023635) (lf 10201415704)) (node (node (lf 11476983971) (lf 1130496975293464602) (lf 11476983971) (lf 11476983971)) (lf 14966972615) (lf 3260675) (lf 8264961094718503436332))) (node (node (node (lf 2483200005) (lf 112163608428616) (lf 2483200005) (lf 2483200005)) (node (lf 20669825044) (lf 134703462613062) (lf 20669825044) (lf 20669825044)) (lf 761941) (lf 3375445)) (node (node (lf 1433759) (lf 8043735291414593568844) (lf 1433759) (lf 1433759)) (node (lf 4765294659) (lf 855785094202769428) (lf 4765294659) (lf 4765294659)) (lf 15504007335) (lf 12214255623)) (node (node (lf 1253513) (lf 1130494775330652172) (lf 1253513) (lf 1253513)) (lf 1646729) (lf 8523800679) (lf 1026904285038542872)) (node (node (lf 125905692565637) (lf 1103490771363348516) (lf 125905692565637) (lf 125905692565637)) (lf 1794259) (lf 3162383) (lf 8265042159511796252716))) (node (node (node (lf 319495) (lf 119860995244116) (lf 319495) (lf 319495)) (node (lf 7010591510958326464662) (lf 5460866824533992112136) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15101321435) (lf 3391845)) (node (node (lf 14161207443) (lf 8265123246295321624660) (lf 14161207443) (lf 14161207443)) (node (lf 1613893) (lf 999900282413105174) (lf 1613893) (lf 1613893)) (lf 61030076801067) (lf 16643981323)) (node (node (lf 4228112411) (lf 1130488178797658132) (lf 4228112411) (lf 4228112411)) (lf 981897982089117834) (lf 3080313) (lf 100062672109608)) (node (node (lf 8486322024707295297670) (lf 1103492970520854566) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1827027) (lf 3277083) (lf 1008900881645305900)))) (node (node (node (node (lf 548875) (lf 8412616117599299239990) (lf 548875) (lf 548875)) (node (lf 103915460010125) (lf 134702926594110) (lf 103915460010125) (lf 103915460010125)) (lf 15101141145) (lf 3506485)) (node (node (lf 221195) (lf 15435907174) (lf 221195) (lf 221195)) (node (lf 11732696719620923834398) (lf 101164197462024) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 1843421) (lf 3449251)) (node (node (lf 10256524826167014998022) (lf 1130480481410842632) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 7822338331541218279556) (lf 891817192172601406) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1007699) (lf 94568200896536)) (node (node (lf 15033958552) (lf 1130511268676403222) (lf 15033958552) (lf 15033958552)) (lf 5436465227) (lf 14093884496544902529118) (lf 1026937269984591912))) (node (node (node (lf 1335443) (lf 1035927976967716918) (lf 1335443) (lf 1335443)) (node (lf 1581231) (lf 1130525565012131902) (lf 1581231) (lf 1581231)) (lf 9224371956933029609626) (lf 3293511)) (node (node (lf 139275) (lf 954873079279550536) (lf 139275) (lf 139275)) (node (lf 21475369022) (lf 666609718046916620) (lf 21475369022) (lf 21475369022)) (lf 13134568224772871192612) (lf 3506559)) (node (node (lf 10268893333) (lf 137997836746760) (lf 10268893333) (lf 10268893333)) (lf 40136939708425) (lf 2056371) (lf 9371810764144247308312)) (node (node (lf 15235113123) (lf 1130511268944838682) (lf 15235113123) (lf 15235113123)) (lf 53331750395977) (lf 3449251) (lf 9371765739143089799212))) (node (node (node (lf 11074084997) (lf 125357748158536) (lf 11074084997) (lf 11074084997)) (node (lf 34638307581975) (lf 138001997742150) (lf 34638307581975) (lf 34638307581975)) (lf 14832853197) (lf 3539285)) (node (node (lf 1140957193) (lf 9371900864724097204300) (lf 1140957193) (lf 1140957193)) (node (lf 5570617411) (lf 999900282278887444) (lf 5570617411) (lf 5570617411)) (lf 127008828350631) (lf 1144014369366392843)) (node (node (lf 50029859659795) (lf 1103489670241091596) (lf 50029859659795) (lf 50029859659795)) (lf 58829979639883) (lf 2040055) (lf 11543085096)) (node (node (lf 125355399856260) (lf 134701180911652) (lf 125355399856260) (lf 125355399856260)) (lf 1744981) (lf 3293455) (lf 8043699245025388494892))) (node (node (node (lf 1368199) (lf 136353669906516) (lf 1368199) (lf 1368199)) (node (lf 9076653869361651826838) (lf 7305577260705321746440) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 140202833862863) (lf 3539301)) (node (node (lf 1220629) (lf 9150593983432754987092) (lf 1220629) (lf 1220629)) (node (lf 55530505183301) (lf 828753601907441700) (lf 55530505183301) (lf 55530505183301)) (lf 7315742821) (lf 109960491778120)) (node (node (lf 6375858207) (lf 101165002874900) (lf 6375858207) (lf 6375858207)) (lf 42336231399437) (lf 1007723) (lf 14227767336)) (node (node (lf 10994466657705893576714) (lf 1103503965637296166) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 2023623) (lf 3162407) (lf 9371972904725949218860)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8486421108292781178934) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228243499) (lf 138001998348358) (lf 4228243499) (lf 4228243499)) (lf 52233044189211) (lf 3309887)) (node (node (lf 1269899) (lf 17046683754) (lf 1269899) (lf 1269899)) (node (lf 140200686117039) (lf 5534689831825006821388) (lf 140200686117039) (lf 140200686117039)) (lf 6778806339) (lf 3187075)) (node (node (lf 87421443301523) (lf 1130493675550572552) (lf 87421443301523) (lf 87421443301523)) (node (lf 8412670172896167501956) (lf 909834889216999492) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 679987) (lf 7822239225953552613400)) (node (node (lf 3422855203) (lf 134700241387542) (lf 3422855203) (lf 3422855203)) (lf 5302214727) (lf 140204511772894) (lf 1117012562409111592))) (node (node (node (lf 1089541) (lf 112163071557696) (lf 1089541) (lf 1089541)) (node (lf 450611) (lf 1130512371275055172) (lf 450611) (lf 450611)) (lf 6510321755) (lf 3293515)) (node (node (lf 647199) (lf 9371927884122838220872) (lf 647199) (lf 647199)) (node (lf 12953575609) (lf 8191093036038052151308) (lf 12953575609) (lf 12953575609)) (lf 15369543845) (lf 954846692946640920)) (node (node (lf 101715094462601) (lf 1103463281961631756) (lf 101715094462601) (lf 101715094462601)) (lf 13490512069) (lf 9224480056518695862450) (lf 9371846792941266337816)) (node (node (lf 3020234789) (lf 1130525562596212762) (lf 3020234789) (lf 3020234789)) (lf 12396644407632502292496) (lf 3211529) (lf 116559775957036))) (node (node (node (lf 13221601413) (lf 116561923440716) (lf 13221601413) (lf 13221601413)) (node (lf 11437512784544503578662) (lf 134703731294282) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1008927827197329612) (lf 3277151)) (node (node (lf 1543675923) (lf 1008918473831350348) (lf 1543675923) (lf 1543675923)) (node (lf 14161584323) (lf 882786896194338836) (lf 14161584323) (lf 14161584323)) (lf 2040039) (lf 14227767303)) (node (node (lf 119857371897994) (lf 1130514566540247052) (lf 119857371897994) (lf 119857371897994)) (lf 99740291233317385855918090) (lf 17114783927) (lf 1026915279751708712)) (node (node (lf 88858040197222780681601030) (lf 137999716040740) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1531274456545771540) (lf 3227927) (lf 918828889097732140))) (node (node (node (lf 40133852274697) (lf 126458467762266) (lf 40133852274697) (lf 40133852274697)) (node (lf 136352328261814) (lf 7231799291609604079624) (lf 136352328261814) (lf 136352328261814)) (lf 14967070879) (lf 3162479)) (node (node (lf 5704458261) (lf 9150621005030519259220) (lf 5704458261) (lf 5704458261)) (node (lf 97926681079912863791333380) (lf 101166076264484) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7315693613) (lf 1026943869403299936)) (node (node (lf 1826975) (lf 1130514567077117972) (lf 1826975) (lf 1826975)) (lf 59928820162573) (lf 1007725) (lf 868392)) (node (node (lf 95669055742090) (lf 134702523826218) (lf 95669055742090) (lf 95669055742090)) (lf 1108007568218308758) (lf 3326247) (lf 109963377180726)))) (node (node (node (node (lf 1335429) (lf 8486457137089800208438) (lf 1335429) (lf 1335429)) (node (lf 7449600047) (lf 134705074077790) (lf 7449600047) (lf 7449600047)) (lf 52232909840411) (lf 3522881)) (node (node (lf 24740152582149) (lf 954868681233039424) (lf 24740152582149) (lf 24740152582149)) (node (lf 864796144030826654) (lf 6272559594774731063308) (lf 864796144030826654) (lf 864796144030826654)) (lf 15369789603) (lf 3416479)) (node (node (lf 12282159251) (lf 138001058430984) (lf 12282159251) (lf 12282159251)) (node (lf 98531217785703672605851654) (lf 111063023091786) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2007251) (lf 116558433779736)) (node (node (lf 11208532131) (lf 137998776516630) (lf 11208532131) (lf 11208532131)) (lf 7449731143) (lf 3187075) (lf 1117018059967332392))) (node (node (node (lf 4630585349) (lf 126456722931776) (lf 4630585349) (lf 4630585349)) (node (lf 100067571941522) (lf 1103503967650562116) (lf 100067571941522) (lf 100067571941522)) (lf 6510321749) (lf 3211601)) (node (node (lf 1695883) (lf 9150611991234194735176) (lf 1695883) (lf 1695883)) (node (lf 12953559225) (lf 101164465651724) (lf 12953559225) (lf 12953559225)) (lf 61029808136231) (lf 9329000488)) (node (node (lf 1253525) (lf 1130488178260787212) (lf 1253525) (lf 1253525)) (lf 13490512009) (lf 2023543) (lf 954846691000483864)) (node (node (lf 6778363941) (lf 134702523777060) (lf 6778363941) (lf 6778363941)) (lf 5704933395) (lf 3178765) (lf 11543593004))) (node (node (node (lf 7231862348606289805445) (lf 126457528238156) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 105015777091735) (lf 16442572880) (lf 105015777091735) (lf 105015777091735)) (lf 69825364451407) (lf 3440993)) (node (node (lf 10134659219) (lf 9371972922318135263308) (lf 10134659219) (lf 10134659219)) (node (lf 15235342531) (lf 828753600967917590) (lf 15235342531) (lf 15235342531)) (lf 2040009) (lf 15301959780)) (node (node (lf 156136825372692) (lf 1130525561656688652) (lf 156136825372692) (lf 156136825372692)) (lf 8043708269824413548682) (lf 2039929) (lf 12214255656)) (node (node (lf 819750800901554310) (lf 138001058676774) (lf 819750800901554310) (lf 819750800901554310)) (lf 14832804037) (lf 3408153) (lf 8412670155297269645356))) (node (node (node (lf 79791760533807327459983364) (lf 125359358771296) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 136352328261784) (lf 828753600028393480) (lf 136352328261784) (lf 136352328261784)) (lf 9371954918371161129118) (lf 3342703)) (node (node (lf 83572884127876) (lf 9150593986731289870426) (lf 83572884127876) (lf 83572884127876)) (node (lf 117111747322053) (lf 882806693175001126) (lf 117111747322053) (lf 117111747322053)) (lf 13503516619794991923246) (lf 1117015862219309152)) (node (node (lf 12819095703) (lf 1130493676490096662) (lf 12819095703) (lf 12819095703)) (lf 121509793849485) (lf 2056381) (lf 1026926274868150312)) (node (node (lf 24741897609229) (lf 1130511270018580522) (lf 24741897609229) (lf 24741897609229)) (lf 1745049) (lf 3244331) (lf 123157516910646))))) (node (node (node (node (node (lf 548869) (lf 139650191573046) (lf 548869) (lf 548869)) (node (lf 12684992677) (lf 1130525563669954602) (lf 12684992677) (lf 12684992677)) (lf 2039961) (lf 3391797)) (node (node (lf 109961364447366) (lf 15301689444) (lf 109961364447366) (lf 109961364447366)) (node (lf 69823350956079) (lf 909828288926007304) (lf 69823350956079) (lf 69823350956079)) (lf 15101321437) (lf 3375481)) (node (node (lf 116558434312324) (lf 1117018059967381604) (lf 116558434312324) (lf 116558434312324)) (node (lf 125907840311429) (lf 101166210727974) (lf 125907840311429) (lf 125907840311429)) (lf 974931) (lf 918817891967893528)) (node (node (lf 15033680024) (lf 138001058545686) (lf 15033680024) (lf 15033680024)) (lf 990904631520952460) (lf 2089087) (lf 1026932871938015272))) (node (node (node (lf 1204363) (lf 9150593966940080570422) (lf 1204363) (lf 1204363)) (node (lf 12819226795) (lf 1130512370872401982) (lf 12819226795) (lf 12819226795)) (lf 122610245001371) (lf 3211591)) (node (node (lf 112159649513604) (lf 8265060189303468556360) (lf 112159649513604) (lf 112159649513604)) (node (lf 1144019320927797406) (lf 7453151215494289850380) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 1603340847750594628) (lf 3359103)) (node (node (lf 153933305790484) (lf 1130512367248523272) (lf 153933305790484) (lf 153933305790484)) (lf 8486430125394151096454) (lf 2023603) (lf 136349643374616)) (node (node (lf 12013854883) (lf 134702523695130) (lf 12013854883) (lf 12013854883)) (lf 122059683872966) (lf 3293443) (lf 8412535047308448284716))) (node (node (node (lf 4630814725) (lf 116561655005256) (lf 4630814725) (lf 4630814725)) (node (lf 1499191) (lf 138001997496390) (lf 1499191) (lf 1499191)) (lf 761933) (lf 3391829)) (node (node (lf 1695903) (lf 8265096220299510841420) (lf 1695903) (lf 1695903)) (node (lf 5033730115) (lf 882806691967041556) (lf 5033730115) (lf 5033730115)) (lf 16577781959) (lf 12214951990)) (node (node (lf 1515673) (lf 1130496974353940492) (lf 1515673) (lf 1515673)) (lf 1663051) (lf 8523800631) (lf 9150620972045170425880)) (node (node (lf 94569074278532) (lf 1130512369127571492) (lf 94569074278532) (lf 94569074278532)) (lf 1728707) (lf 3211535) (lf 8412616112101741101100))) (node (node (node (lf 581639) (lf 123159530176596) (lf 581639) (lf 581639)) (node (lf 9076653869361651925158) (lf 828739306377019400) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 123710025195727) (lf 3424613)) (node (node (lf 12013756563) (lf 8412697198885266473044) (lf 12013756563) (lf 12013756563)) (node (lf 55530236715075) (lf 828752501724708890) (lf 55530236715075) (lf 55530236715075)) (lf 61030076604459) (lf 16644137080)) (node (node (lf 6375596059) (lf 1103472078591655956) (lf 6375596059) (lf 6375596059)) (lf 1679437) (lf 2039993) (lf 1116992771199516712)) (node (node (lf 22542605918217) (lf 1130514568285077542) (lf 22542605918217) (lf 22542605918217)) (lf 1728711) (lf 3391773) (lf 9150593961442522431532)))) (node (node (node (node (lf 286739) (lf 9150485880549023481910) (lf 286739) (lf 286739)) (node (lf 846771849111306380) (lf 138001461477438) (lf 846771849111306380) (lf 846771849111306380)) (lf 16711950489) (lf 3522869)) (node (node (lf 352267) (lf 136354877866086) (lf 352267) (lf 352267)) (node (lf 11732696719070564040734) (lf 8191237149027105013768) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 1859683) (lf 3473785)) (node (node (lf 10256632912558071889926) (lf 1103464381204840456) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 8412634141899923931268) (lf 909831590682116158) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1007667) (lf 7822194189957278826520)) (node (node (lf 1335331) (lf 1103490770423824406) (lf 1335331) (lf 1335331)) (lf 5436465223) (lf 14093884496544902529086) (lf 116555346772008))) (node (node (node (lf 1597587) (lf 9371981917422762115126) (lf 1597587) (lf 1597587)) (node (lf 1581229) (lf 134702925987902) (lf 1581229) (lf 1581229)) (lf 9224362949183415074970) (lf 3342663)) (node (node (lf 253969) (lf 9371900862525073948744) (lf 253969) (lf 253969)) (node (lf 2621505) (lf 6051225687487578062860) (lf 2621505) (lf 2621505)) (lf 1603340847750348836) (lf 100064618266635)) (node (node (lf 10268893321) (lf 1130525561388253192) (lf 10268893321) (lf 10268893321)) (lf 44535120453641) (lf 1859795) (lf 7822320290746845429784)) (node (node (lf 1351717) (lf 1130512368456482842) (lf 1351717) (lf 1351717)) (lf 53331750363153) (lf 3514795) (lf 105564659515436))) (node (node (node (lf 13221568645) (lf 126457259802696) (lf 13221568645) (lf 13221568645)) (node (lf 65425170161703) (lf 134703731048522) (lf 65425170161703) (lf 65425170161703)) (lf 15101305045) (lf 3359067)) (node (node (lf 5435957261) (lf 9150566957436944203852) (lf 5435957261) (lf 5435957261)) (node (lf 6644359235) (lf 101165002768404) (lf 6644359235) (lf 6644359235)) (lf 135805189808295) (lf 12886040640)) (node (node (lf 10404368998033136959498) (lf 1103490769752735756) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 58829979607107) (lf 16712130743) (lf 864785690750451752)) (node (node (lf 125355869642884) (lf 1103503965503078436) (lf 125355869642884) (lf 125355869642884)) (lf 51132995625029) (lf 3326223) (lf 8265060173910305767468))) (node (node (node (lf 1630343) (lf 139652204838996) (lf 1630343) (lf 1630343)) (node (lf 9076653868811560468630) (lf 7453151213295266594824) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 140202833862815) (lf 3457383)) (node (node (lf 172051) (lf 9371954912317672259668) (lf 172051) (lf 172051)) (node (lf 55531042054213) (lf 855785095276511268) (lf 55531042054213) (lf 55531042054213)) (lf 7315742797) (lf 1117002667811340360)) (node (node (lf 1302683) (lf 138001058529300) (lf 1302683) (lf 1302683)) (lf 51132727140421) (lf 1007707) (lf 14630469672)) (node (node (lf 90068884478223274941366282) (lf 1130525563401519142) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1630359) (lf 3227943) (lf 1116987273641803820)))) (node (node (node (node (lf 1106053) (lf 918834386655871030) (lf 1106053) (lf 1106053)) (node (lf 7449468971) (lf 138002266783818) (lf 7449468971) (lf 7449468971)) (lf 51133398278219) (lf 3350935)) (node (node (lf 1400971) (lf 139654620758136) (lf 1400971) (lf 1400971)) (node (lf 140200686117023) (lf 5682263784414951669772) (lf 140200686117023) (lf 140200686117023)) (lf 7181492323) (lf 3219847)) (node (node (lf 100615582834835) (lf 1130494775062216712) (lf 100615582834835) (lf 100615582834835)) (node (lf 1630279) (lf 107764488208452) (lf 1630279) (lf 1630279)) (lf 13651140118577370775602) (lf 105563317338136)) (node (node (lf 2886000675) (lf 137998776270870) (lf 2886000675) (lf 2886000675)) (lf 6375989323) (lf 140204511772862) (lf 1026943867054456872))) (node (node (node (lf 872488965) (lf 116561118134336) (lf 872488965) (lf 872488965)) (node (lf 417811) (lf 1103492972534120516) (lf 417811) (lf 417811)) (lf 6241869909) (lf 3342667)) (node (node (lf 81605370723245044590002182) (lf 8412724213885960978504) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953575609) (lf 828753600296828940) (lf 12953575609) (lf 12953575609)) (lf 1099004218327990436) (lf 1138728)) (node (node (lf 10268893321) (lf 666609718919331852) (lf 10268893321) (lf 10268893321)) (lf 110514274869385) (lf 2040053) (lf 8043735262827291246616)) (node (node (lf 55528357437477) (lf 137999044952090) (lf 55528357437477) (lf 55528357437477)) (lf 12396644407632502259728) (lf 3227913) (lf 119858310889516))) (node (node (node (lf 11074183301) (lf 119860458373196) (lf 11074183301) (lf 11074183301)) (node (lf 11437512780695877238806) (lf 138002266177610) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1826911) (lf 3318163)) (node (node (lf 1812111379) (lf 9150593979034708475980) (lf 1812111379) (lf 1812111379)) (node (lf 15235326147) (lf 891794095449096212) (lf 15235326147) (lf 15235326147)) (lf 1892553) (lf 14228217940)) (node (node (lf 119857170497674) (lf 134699570298892) (lf 119857170497674) (lf 119857170497674)) (lf 99740291233317385788735498) (lf 2023655) (lf 94565113888808)) (node (node (lf 88859811084653856798556166) (lf 1130496976098770982) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 12544200348022960848916) (lf 3277079) (lf 9150503889449974857772))) (node (node (node (lf 40134926016521) (lf 14630600794) (lf 40134926016521) (lf 40134926016521)) (node (lf 1116998273120780440) (lf 828747002958528520) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 140202699612367) (lf 3211631)) (node (node (lf 696341) (lf 1117009263874359380) (lf 696341) (lf 696341)) (node (lf 97926681115943860034904068) (lf 101166076510244) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 7315497005) (lf 1035951068658057312)) (node (node (lf 10671579287) (lf 137998642298900) (lf 10671579287) (lf 10671579287)) (lf 100344827939109294114897932) (lf 893021) (lf 16643981352)) (node (node (lf 94569476931722) (lf 138001058709546) (lf 94569476931722) (lf 94569476931722)) (lf 1843413) (lf 3457321) (lf 112162400469046)))) (node (node (node (node (lf 1597573) (lf 954863183674900534) (lf 1597573) (lf 1597573)) (node (lf 1433771) (lf 138003608961118) (lf 1433771) (lf 1433771)) (lf 50033349713947) (lf 3547567)) (node (node (lf 5167751181) (lf 9371900858127027437632) (lf 5167751181) (lf 5167751181)) (node (lf 1144019871287656622) (lf 828743704692031500) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 15504007331) (lf 3441021)) (node (node (lf 12282224791) (lf 1130507969201946632) (lf 12282224791) (lf 12282224791)) (node (lf 12027736546106405347334) (lf 909834882237677636) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 2007219) (lf 119856968712216)) (node (node (lf 11476967587) (lf 1103472078994309146) (lf 11476967587) (lf 11476967587)) (lf 7449862223) (lf 3195139) (lf 1144039658134208552))) (node (node (node (lf 1409392645) (lf 12885770304) (lf 1409392645) (lf 1409392645)) (node (lf 20669939748) (lf 134703328641092) (lf 20669939748) (lf 20669939748)) (lf 6510321741) (lf 3244369)) (node (node (lf 1302663) (lf 9150620998433449492552) (lf 1302663) (lf 1302663)) (node (lf 1581245) (lf 828744804740546580) (lf 1581245) (lf 1581245)) (lf 13208400242012121219142) (lf 136348770959400)) (node (node (lf 10268876937) (lf 1103472078054785036) (lf 10268876937) (lf 10268876937)) (lf 1646789) (lf 8523817079) (lf 9150539907251877609496)) (node (node (lf 6778298373) (lf 1103486373316771876) (lf 6778298373) (lf 6778298373)) (lf 12470404363979179180050) (lf 3195149) (lf 136350985551916))) (node (node (node (lf 1105927) (lf 13691076684) (lf 1105927) (lf 1105927)) (node (lf 101717107859607) (lf 16845226064) (lf 101717107859607) (lf 101717107859607)) (lf 12913153249393756454942) (lf 3490145)) (node (node (lf 10403094675) (lf 1117004865827848268) (lf 10403094675) (lf 10403094675)) (node (lf 14161633475) (lf 855785094336987158) (lf 14161633475) (lf 14161633475)) (lf 136354878750920) (lf 15436177510)) (node (node (lf 156136825323532) (lf 134699570544652) (lf 156136825323532) (lf 156136825323532)) (lf 927853687049044106) (lf 25233924214) (lf 918834384642424872)) (node (node (lf 1035923583015338118) (lf 1130507971215212582) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 14832803989) (lf 3490073) (lf 954857686116761644))) (node (node (node (lf 79791760605864921497911300) (lf 126458870415456) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12953559213) (lf 7231871349203642138632) (lf 12953559213) (lf 12953559213)) (lf 1843297) (lf 3482023)) (node (node (lf 954846693886673028) (lf 9150612001129799385178) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 112713432342661) (lf 891813892429758502) (lf 112713432342661) (lf 112713432342661)) (lf 13503584176538449985582) (lf 1144037459715145824)) (node (node (lf 14966841503) (lf 1103473178237517846) (lf 14966841503) (lf 14966841503)) (lf 121509793800333) (lf 2007261) (lf 109958276907048)) (node (node (lf 11611234469) (lf 1130512369530224682) (lf 11611234469) (lf 11611234469)) (lf 1843401) (lf 3260715) (lf 125356540198966))))) (node (node (node (node (node (lf 155659) (lf 7822284278442500816950) (lf 155659) (lf 155659)) (node (lf 11611185293) (lf 134701583810602) (lf 11611185293) (lf 11611185293)) (lf 15101239497) (lf 3424565)) (node (node (lf 1138699) (lf 136354743648356) (lf 1138699) (lf 1138699)) (node (lf 69823350956063) (lf 101164197216264) (lf 69823350956063) (lf 69823350956063)) (lf 15101321437) (lf 3408249)) (node (node (lf 1237015) (lf 1144039658134257764) (lf 1237015) (lf 1237015)) (node (lf 125908377182341) (lf 101166478917674) (lf 125908377182341) (lf 125908377182341)) (lf 974899) (lf 954846689523728408)) (node (node (lf 15033958558) (lf 1130507970141470742) (lf 15033958558) (lf 15033958558)) (lf 120960037978252) (lf 69826975227967) (lf 112157300195368))) (node (node (node (lf 1335435) (lf 9371954895824997842998) (lf 1335435) (lf 1335435)) (node (lf 12819226791) (lf 1130514569895690302) (lf 12819226791) (lf 12819226791)) (lf 9224371956933029675210) (lf 3227975)) (node (node (lf 918828891447050372) (lf 8412634141893413404744) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1581121) (lf 666609716033650700) (lf 1581121) (lf 1581121)) (lf 1603340847750594596) (lf 3383707)) (node (node (lf 153933305774088) (lf 1130514566271811592) (lf 153933305774088) (lf 153933305774088)) (lf 1646665) (lf 2056419) (lf 139648178307096)) (node (node (lf 15235080355) (lf 138001058578458) (lf 15235080355) (lf 15235080355)) (lf 44535523156041) (lf 3318163) (lf 819749697295401004))) (node (node (node (lf 9463472261) (lf 119860189937736) (lf 9463472261) (lf 9463472261)) (node (lf 34638307680295) (lf 1130525565549002822) (lf 34638307680295) (lf 34638307680295)) (lf 15101305051) (lf 3424597)) (node (node (lf 1695919) (lf 8412670172889455689804) (lf 1695919) (lf 1695919)) (node (lf 5570601027) (lf 891813891221798932) (lf 5570601027) (lf 5570601027)) (lf 16577781927) (lf 864791188308672523)) (node (node (lf 6107160603) (lf 134702523580428) (lf 6107160603) (lf 6107160603)) (lf 50032947060803) (lf 7986798647) (lf 1143997876692402200)) (node (node (lf 125355869642914) (lf 1103492970386636836) (lf 125355869642914) (lf 125355869642914)) (lf 1728659) (lf 3244303) (lf 900814490588217388))) (node (node (node (lf 1122439) (lf 125358553464916) (lf 1122439) (lf 1122439)) (node (lf 9076653869361651925142) (lf 828743704423596040) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 140202833862875) (lf 3457381)) (node (node (lf 14161240211) (lf 981901274113589332) (lf 14161240211) (lf 14161240211)) (node (lf 55530505150531) (lf 828753601236353050) (lf 55530505150531) (lf 55530505150531)) (lf 109412288176133265261609034) (lf 17046790270)) (node (node (lf 4228112407) (lf 1130496974890811412) (lf 4228112407) (lf 4228112407)) (lf 44535388921925) (lf 2056315) (lf 13422362664)) (node (node (lf 162730472685576) (lf 134701315129382) (lf 162730472685576) (lf 162730472685576)) (lf 1827015) (lf 3522845) (lf 1026915280154820652)))) (node (node (node (node (lf 548883) (lf 7822338321638029361206) (lf 548883) (lf 548883)) (node (lf 1433647) (lf 134703329247300) (lf 1433647) (lf 1433647)) (lf 1117015867118911640) (lf 3359031)) (node (node (lf 614411) (lf 139653412798566) (lf 614411) (lf 614411)) (node (lf 106115691372703) (lf 882780301137838088) (lf 106115691372703) (lf 106115691372703)) (lf 6913040483) (lf 3506553)) (node (node (lf 10256632915856673923078) (lf 1130485978969063432) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 8412670170696942895236) (lf 104465953325118) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 811091) (lf 8412490000317058220056)) (node (node (lf 2617548835) (lf 1130512368188047382) (lf 2617548835) (lf 2617548835)) (lf 6376005711) (lf 14093884496544902398014) (lf 1117009263874179112))) (node (node (node (lf 1597603) (lf 1144014369366818870) (lf 1597603) (lf 1597603)) (node (lf 12886327468) (lf 138001460871230) (lf 12886327468) (lf 12886327468)) (lf 9224371956382669815962) (lf 3195211)) (node (node (lf 647185) (lf 8265123239698251857992) (lf 647185) (lf 647185)) (node (lf 12953575613) (lf 828752500785184780) (lf 12953575613) (lf 12953575613)) (lf 15369789637) (lf 1138695)) (node (node (lf 12416393367) (lf 134699302109192) (lf 12416393367) (lf 12416393367)) (lf 44535120437257) (lf 1859763) (lf 8265042148516679974936)) (node (node (lf 2751766563) (lf 1130514567479771162) (lf 2751766563) (lf 2751766563)) (lf 101553310987325458780586000) (lf 3383707) (lf 109962706092076))) (node (node (node (lf 10000375941) (lf 13422641224) (lf 10000375941) (lf 10000375941)) (node (lf 65425170161687) (lf 138002265931850) (lf 65425170161687) (lf 65425170161687)) (lf 15101305037) (lf 3440987)) (node (node (lf 5435957257) (lf 9371927886321861476428) (lf 5435957257) (lf 5435957257)) (node (lf 13356277955) (lf 7305793440084505690132) (lf 13356277955) (lf 13356277955)) (lf 1108012517094375590) (lf 13422878792)) (node (node (lf 86871821664394) (lf 1130512367516958732) (lf 86871821664394) (lf 86871821664394)) (lf 99739700883462732043010058) (lf 17114783975) (lf 918828887084204072)) (node (node (lf 30239724216359) (lf 1130525563267301412) (lf 30239724216359) (lf 30239724216359)) (lf 46734814781461) (lf 3162391) (lf 8412634126500250615852))) (node (node (node (lf 1122313) (lf 123159932829786) (lf 1122313) (lf 1122313)) (node (lf 106115288719513) (lf 666607517010395144) (lf 106115288719513) (lf 106115288719513)) (lf 14967070927) (lf 3391851)) (node (node (lf 204821) (lf 1026937270387376212) (lf 204821) (lf 204821)) (node (lf 55531042086981) (lf 891813892295540772) (lf 55531042086981) (lf 55531042086981)) (lf 7315742765) (lf 112159515033676)) (node (node (lf 1302679) (lf 1130507970007253012) (lf 1302679) (lf 1302679)) (lf 59928820162629) (lf 2089211) (lf 15033172008)) (node (node (lf 10994736874783114616842) (lf 134701315375142) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 14967005383) (lf 3260711) (lf 1144008871808679980)))) (node (node (node (node (lf 1138821) (lf 9150503894947532996662) (lf 1138821) (lf 1138821)) (node (lf 4228243495) (lf 16443179088) (lf 4228243495) (lf 4228243495)) (lf 51133398212635) (lf 3408193)) (node (node (lf 1663115) (lf 7822338327135587500096) (lf 1663115) (lf 1663115)) (node (lf 140200551833775) (lf 6051198665889813790732) (lf 140200551833775) (lf 140200551833775)) (lf 15504023779) (lf 3375485)) (node (node (lf 10268893331) (lf 1130496974085505032) (lf 10268893331) (lf 10268893331)) (node (lf 56629748359235) (lf 108863999836230) (lf 56629748359235) (lf 56629748359235)) (lf 2023669) (lf 109961363914776)) (node (node (lf 3422904355) (lf 1130525562327777302) (lf 3422904355) (lf 3422904355)) (lf 7449731147) (lf 1148555360443547838) (lf 1117015860944044072))) (node (node (node (lf 1409359877) (lf 119859653066816) (lf 1409359877) (lf 1409359877)) (node (lf 12282388643) (lf 134703328395332) (lf 12282388643) (lf 12282388643)) (lf 6241869901) (lf 3391821)) (node (node (lf 1302667) (lf 8486511190180933402696) (lf 1302667) (lf 1302667)) (node (lf 1581247) (lf 882806691430170636) (lf 1581247) (lf 1581247)) (lf 1892455) (lf 116553870016523)) (node (node (lf 12416393367) (lf 1130484879725854732) (lf 12416393367) (lf 12416393367)) (lf 1646791) (lf 2007269) (lf 8412670144302153367576)) (node (node (lf 2751766533) (lf 1103473179177041956) (lf 2751766533) (lf 2751766533)) (lf 1728595) (lf 3260681) (lf 123156845821996))) (node (node (node (lf 13221666949) (lf 123158993305676) (lf 13221666949) (lf 13221666949)) (node (lf 101717107957927) (lf 134705073340496) (lf 101717107957927) (lf 101717107957927)) (lf 69825498701915) (lf 3342687)) (node (node (lf 5570207763) (lf 1026932872340865100) (lf 5570207763) (lf 5570207763)) (node (lf 13624729795) (lf 909808493958610964) (lf 13624729795) (lf 13624729795)) (lf 2040037) (lf 14630871130)) (node (node (lf 981871590588432522) (lf 137998105182220) (lf 981871590588432522) (lf 981871590588432522)) (lf 120410416455883) (lf 16577781943) (lf 1116987273641295912)) (node (node (lf 88859811120682653817520134) (lf 134702523793446) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1531274456545656852) (lf 3293463) (lf 9371864818334892130348))) (node (node (node (lf 40134926082057) (lf 136354072559706) (lf 40134926082057) (lf 40134926082057)) (node (lf 136351858475160) (lf 7231817306008113594376) (lf 136351858475160) (lf 136351858475160)) (lf 17114587343) (lf 3285391)) (node (node (lf 117108257235091) (lf 1144030862041235540) (lf 117108257235091) (lf 117108257235091)) (node (lf 125907840311491) (lf 828755801064947750) (lf 125907840311491) (lf 125907840311491)) (lf 69826438324327) (lf 123154362876000)) (node (node (lf 12819095707) (lf 1130488178931875862) (lf 12819095707) (lf 12819095707)) (lf 121509793849541) (lf 208915397443676) (lf 17046683688)) (node (node (lf 95668988559498) (lf 1130507971483648042) (lf 95668988559498) (lf 95668988559498)) (lf 1745097) (lf 3162411) (lf 116560447045686)))) (node (node (node (node (lf 1204359) (lf 9150539923744552026166) (lf 1204359) (lf 1204359)) (node (lf 1433767) (lf 16443179118) (lf 1433767) (lf 1433767)) (lf 104576584825608357357961290) (lf 3178821)) (node (node (lf 81000834017446539126980612) (lf 8265123235300205346880) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1144019871287656606) (lf 7010429357724455305228) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 1035953273856082082) (lf 3473789)) (node (node (lf 6715326495144419672198) (lf 1103489669972656136) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12027736546106338197510) (lf 2056439) (lf 123155503644696)) (node (node (lf 12013838499) (lf 1130493676758532122) (lf 12013838499) (lf 12013838499)) (lf 13893198023) (lf 3227907) (lf 7527091331768779194412))) (node (node (node (lf 2483134469) (lf 136352327729216) (lf 2483134469) (lf 2483134469)) (node (lf 20669939732) (lf 138001863524420) (lf 20669939732) (lf 20669939732)) (lf 794717) (lf 3342673)) (node (node (lf 1433735) (lf 1117002666804592712) (lf 1433735) (lf 1433735)) (node (lf 1581241) (lf 828752501322055700) (lf 1581241) (lf 1581241)) (lf 13208400242012120989734) (lf 11543863340)) (node (node (lf 12416393365) (lf 1130493675819008012) (lf 12416393365) (lf 12416393365)) (lf 13490495625) (lf 8121147495) (lf 9371900836136794882072)) (node (node (lf 88255274378863047984037892) (lf 1130507971080994852) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1745107) (lf 3244301) (lf 8412580083304722071596))) (node (node (node (lf 73735) (lf 136353133035596) (lf 73735) (lf 73735)) (node (lf 135802102669479) (lf 134705073471582) (lf 135802102669479) (lf 135802102669479)) (lf 105785658228184424664121374) (lf 3514795)) (node (node (lf 10403111059) (lf 1144026463994724428) (lf 10403111059) (lf 10403111059)) (node (lf 15235375299) (lf 891813891356016662) (lf 15235375299) (lf 15235375299)) (lf 61030211084363) (lf 868359)) (node (node (lf 1302559) (lf 137998105427980) (lf 1302559) (lf 1302559)) (lf 981897982156300426) (lf 25233924214) (lf 1026920777309929512)) (node (node (lf 1035927981061849222) (lf 1103489671985922086) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 14295802005) (lf 3522841) (lf 9371900847131911159852))) (node (node (node (lf 83572078723204) (lf 15033253984) (lf 83572078723204) (lf 83572078723204)) (node (lf 12886450348) (lf 855785093397463048) (lf 12886450348) (lf 12886450348)) (lf 1585320401457348688) (lf 3359091)) (node (node (lf 116558434312338) (lf 1117012562409242714) (lf 116558434312338) (lf 116558434312338)) (node (lf 125908377215173) (lf 909828290939273254) (lf 125908377215173) (lf 125908377215173)) (lf 13503584176538181550126) (lf 1144040757645852683)) (node (node (lf 15100797081) (lf 1130494776001740822) (lf 15100797081) (lf 15100797081)) (lf 120960038027460) (lf 2007229) (lf 1117002666804314152)) (node (node (lf 12684992683) (lf 1130514568553513002) (lf 12684992683) (lf 12684992683)) (lf 2040033) (lf 3309867) (lf 126456051843126))))))
set_option maxRecDepth 524288 in
private def p21480 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa2430986550b9602d45c1c39d170507d60ce81f48c5b18543164c47812208040f94c4586ca0292621cbc5016930fe2e280b4986b0afc13d4c33812a30c20fac09503fa07d260ec159129130662da85be977b01ac344496384420a82302c08d03d504a6608812882a71a6c302412b843a07da094cc3312c604a40338049027a01fa094c9110256306409581530a56147c09482bf04cd04a661989630252036c3b98c1d1342079461f412b82a62ea40958121177a3074295851f186a099260ec15304ba269a5dec773175204ac03881211352017c60e821f045e07e45de8182988318fc30a85c0977b25dc0b3851f0a5202dc0b98bbd1366268c5e1821307e6054c122857116ba26bc1ca80b50b8a171c34a86830bf2174c0f6800d022104ae619896302a614ac28f8723027e04ac1334c3f933e015407d4c3d933e30ee103822e986730cc0a289a69873033c4d84b9d8122081c5ce4c37984e186261ac56504f530ce07787229863068c11181f6985f1a1c3074c2d81de03d439d4c2b843e076a614c55f173f15dc343869b0d3117d633e85f49723147c294813107e52e1e05a8b8700f52dfe11f860d0c3a1a443074689843e2dfa0a9c689182e20f40a982bf134d1a2634489a902a715c437081528d131b845c8868912c603bc07a872307f621a25c8cb9f134e15bc5c84c2189920782344c5711841158630c868b0d121582613c68b0d1130962e580b4984726a40e6898682a705b40a94bf197e208fa610c17702a5191634d8644983f07dc4fb4c17982e2ce260ec9a1135214ac28f897704da306e125880098330acc4d34c178506200260aca27072e28ba609c177054930460b68b8e839b05d40e64c0f812615c401b896f01ba0552606c9a309ca26ba605c12d00fd2cbe597891097a701845028bd302d204425e4c56f02f6096c1524b9f81ba2e7a27ccbc900c617242f780b509f20762604c1ed180f02d45d585f88bef1a4c2fb4c058ae227fc5ae89fc9807065425d81d898031a0c2f64bff9302259c48b8bfd82460422099c13300fd16d634185b497f701840854bf989ca27925e3c061178d2fde168838697eb15c45f9cb5d14892fc65b8855e8c0b181411e4ba58ade14ac28f8171174a09a41524bef93ca12ec52045bd8d2a16f25f6c571134226bc25d8b5d13591a5e28a85770d2e19fa5cbca4507e22962330c4a70a2a2e5c3304beb8d2a17e25f4c06317bd2f162e186930b752f060488bc08b3700d42d3807d03aa16c4008859b0c460c6a2f5c397073629022d4c62d016a16a42e645a78bd617c42cd85a70b6218ac5e245a18b422f9e2e380b497cb02d42e185c70b3616842d88627178b2f1403e4be38d06189a5f0c06300ca27825efc19503a92f7625d8bdb85920c7a5ecc02b03ed073604981cc97af2d745234bd58ba604225e9c0d101b22e7c4d14bd1979a02d25e5cbcb01692f3e34185d2979b174c34185c6979717245e4cb5302112f1e05a85c70b42174c0884bc5800a0c6a5e1c08b011a268a5c2c0911709173e34985ce9783011c0514ba380c22e8a5dfc079016a2e1e5c385b08bc719dc2f1479983761e625dec1a303ed2eee2b782b304b20a725dcc34301012e665cc85ea976f089c1344bb58d2617aa5d9c6950bc12cce1b285710ade2d741bc8a4b147e2974032838d05860ca45d78a61074211ec23e8b3297631a4c3114baf871a01940b280b50b8e2eb62d0862706312eae34a85c4975305c42b78221174f0adc1504ba58ade05c415a82a0974703645d0c0b50b8e16842e9810a973f05dc5bd4b9d80a2028a5cdc5d50cee17ba5ccc6930b612e5e353867e9697025c5a54b958b4e17c25c9cb5d07e51aa6354866f8d3619ba5c4c5f1016a169c2e541cd8ae22e220e3c1c7003607325c8c2b505392e3e2b88b8d8126054a5c5c0931713037c0ab4b878d26170a5c2c04f01452e0e2b88399072a2e065258b5d14a92dfe0cd81da8107019c0414b7d803a00bc0e24b7b8ae22c960498156853f14f4592429d853e030c14e4b79818a0a825b4c43516d11a960d281a70a6516b61e986490ac216b4347458f8a7a163c2d7c5af0d492dde21f848096eb04641344b738a7e15722c7c53d0b1d2dc63438b6f8d3618122d7c5af0d0a15825b6c0eb047d183e29e85608c0f1a9c307458f8ad2163a2d5c607055616ac30c41a1847e15dc0d0860696d708cc11f4b6987720f4a5b3c23303a2094a323c68b0c8d17762d685dc96cb1a2c3034b638456032232dc6890d16196a1f7c3f107de03a25b0c0670686020a5afc27d0f612cc616b8b3096bb025c1cf82d706c52d6e09480db01f52d662b78b5784fa160a5aac0c503092d4e33b85d4898b01b41cf84c1864a1304262853296a312b45a7c5770cca0686345869c833f067c0d08532969b025c4968b4b87420d8a5a4c565028a103a5a3c16f025a060a5a2c44f07052d0e0b7812d03092d06033814100fd2cfe09d840e8ca31a4c3284b3d889e0e1a59dc0bd030d2ce62b78892966f019c0404b3580ce0d061a0808096670c641d786230d2618e2598c097073e0d6a597c927083624b2596c173030a121c2c142a98aee0aa434c869b0c2d193620f85770c9a1a5e35386969657157c2538b298d0e198e34d8662964f113c2c14b258abe1634591c68516431a9c352415181ce054258fc5410ac1) (ReplayFast.packedGroup 6 0xbc0c6819d0432272405a81e50072170c3658693096e25845f740798836293c0678a5517060594045813900be15bc06083a5062a01e44ff8215016a172433b8611184231bc62ec2a105662852610c41b14aa08540b28589051a0914610875b82ca08543ad4079818202ec20d8a5517060594045813900be15bc61881f713ca00ac0c6819d0432272405a81e50072170c2e386930d0616c42f6807903a60484122811f054a31dc1258a26943b0e2c02f82c91439316e02f8a1d865a0c6a4e7c2b3143905260a480128493017c61881f713da067410b8249139d2ce60b2808b00be033c1c78b39016a28cc2e1832f18a71a4c31c83b098930e3c5ebc05f065a0c725d7c00f06312ce604580cf065a2eba124c0b503ca00e42e385b500f904e66088249019e26c412480cf0ae205cc5eb8bf5167204e46248a5102fe2982624c139167209240678bd717ea05c42b8856f10ea21e4624858918b531261248be5819e297209cc1390492033c6198a0296732f5c12480cf17ea293c20d8249019e05cc52c4249982215c45eb8249135a2d74624424997ae304409c8c331786057c02f824902de05c40b98c5318ba02d42e285c90d2a19dc2f085f90c5e194c2b88c7916ba31ec63e8be5167131f65f2899a98f727dc6028a051142282263cc98f17cb03640a64b39930e26445fb83548b9b2eec4fa45878b9a02d2124cbd7182204e46198bc302be031406180bd016e017c2b8816f02e205cc6378c5318da317405a85c50b921a5433b85e10bf218bc3088be516ba31d463b85670872065c52884190b122ce4124828c832f10e42b3856f09ca10745fb889303de07c41a88587032d31de4cb841b132131d6530841b17012f962b88a4b148e106c2c48a41051a0d8c1228be498a731d41098c5298eb30cc61d89f698e71a0c2cf4c599876316262ec5711706291c62e8b88970315c45c04c6f8ae228945158b5d0836289a636cc050836281262dc4e5144d31664fb8c53842a28ba230c58908c1092627084e30491313e0f0822f048a0a9c1444c4d80be02d42e486770c22171c34186270b8a1a542fc832b05860c6c25b81dd03c2063412281eb18a60a22624c1391866304461ec129181a26d21aac4e506a930ee1098c5a9873115460fc3151813147c29483f2833316d431e41978332065c27a869697ef084c0078011029a0d340f84be5805e076a5ebc3150a3e14a40b7817307e52f5602f8be4974b16a418e4b9386320cac51f4249849e092434b4b8996ba29424c5c68317a917ae2f58a4b072629524c2c5c3016904e60b7813892ff25fc10c821b13b925fe4f88217145d25ee5eb8a5092c316c463c48a18b12106c2304779897631623adc5710ace15bc2c48879051a224c20d84190826138c27089e50d8f0934123869682ff139443a413982e605fc608815f018602dc02f897712fe265c04586c7189a04e44c081f7005e06744bd81e5133608643ad86cb0196313a3adc0c5017a12dc25d898f066e0c92365cb8903a904e60bf899b02fe25fc0b98997189a30444bb80c30ae215bc09c8991083613944808589174a261a09cc6c7182225dc04580c5016e017c2b88b5d06be0d8c4c78365005a007416082d10976262c01d832b0636188c31286930d2a187c2ce82f100260f2c06a8961130a04e407e46c7818602dc0c6819503ee26020bfcb930d961de412581070a56147c140826d0eb6092c10b8c1102be017c0bf8c3d134e0afc61c86c7189105fe125821702e605fc63682bf14391de65c981071822030c0b98c6f18e626a4045877903ca283415f8bf68ef331cc5c98107018605cc63786cb141a0afc5178c111352022c60f815f0186017c2b88219073a1de40ea85f10caa172c31580b518ee032c51389490836311c45084e513ed1de62b884bb144a2d74513841b0ef12fde0af80c300be307c4df822f03ea30ec5fb81f913ee2524517821101960e7460446cb820e1b2c295851f18e609b463a4c79864a0c9c03e4c75941a0a9c63a4c77818a02dc2b88b5d06c628941608399063d31d60a2856504e91a0634d86810a2931ce08380c3174931c62f886550bae0442637cba514551b2e1538b93020e3044295851f0502092c13686cb187a05cc3ad8c6d8116085c0af80c300be07944e7822f03ea30ec0fc8a0512b6298452c819501960e4460381ea98af06540fc81ea987b05cc4d946cb982e092c62b8217054e30440bf86cb0b1226d2365c56f0d9611540838c1102be017c2bc85710a3e14a41f98b5d135e0e541a4881918ce02d45e385c7001a1a0c2f681d3187a0e0a633cc11187105fe62b80d90116057c2b7880508b6115c5e387fb02fe0ff438880730fe52e4e0838c11018615c4295851f0a5226845d2817304da27744f68c67172631ae2b8856f18ae0a0c43c4c698ae220da633c17313da041c60889a10ae2147c2948c67172620da633c2bf13b52e4e20d8b9313c9319609f80fa98c7017c0f2803900f1307e06180b7031a065460f4c6187ce289262fca0903ea274a61ecc110186079461e4c5d872e298262dc21b14113166195831a98af15c43fc4c558cee18425fbc1f513ee031406180b70af215c461d8a2f09ca289c1af8bf706c5314e1538c5183f208ba627cc47127131362b88395073226445ae898e9757004c05a8bab0b39312e32a85fe9893)) (q (ReplayFast.packedGroup 6 0x254045805f016a01c410e81f509c607cc0fb81f9031a1de41f38a410b8a1a542ce85c30d2616ec045805f138a253c01c80788ef3022c02f80b50b8a1a542ce8779007224fc4f282c9029124fe02f84bb03ca1b2a3bcc5c50d2a1674045805f139224fc164803502910a2e10d808b02c6017c05a85c70d06189c4ff89d50ef227f41f8828a8ef3017c5ee477780e20a04295851f1412295404a8c3113e21ddc2f5834b07e209b460d899a8eef282404a8c3113e20a044bf81630116017c05a85c70d06189c3bb8a4b07e209244cd4777859217b62f6832d14b917b602f8318868f171c34185ed0b861a4c2d88a09012a30c44f8828112fe04e402f8c5f043a07940c78c6303ee074c090802100560914125811f13350a2e4c0824981b2092c5e3407180e20a2c124875b068e28aa3adc75b0116058c2b88b5d0eee2984523839b042a017c05a85c30d26171c34186270ef201ac2e486770c22171434a85f90c72087c52c89cf18b612dc0ee81e1031a09140f884f70519273e04b857105822f523bcca61148e0e6c02f89ed09760c72124c07114c215c41458b5d148e0e6c0458a050ef22ea4515816304911de60388a05043a274a3bbc57116ba1ddc52342498ae22d745238097043a09243bbc32d14b10a2e038828b0eb7033c52c45a18976222a271c21d188d0a2e0388a51051628ac0388347827215bc11089cf05410a2e0388a61072e022c02f8163043602d42e286950bc217e4317828b1866065c502428b80e229841cb808b02c6017c10d80b50b8a1a542fc89ed05162814272819503e10a2e0388a61072e022c0b1805f043602d404a85c50d2a16742e186930b7601c4045805f043a311c0f981f712b607e40c6803500f325841a3814880e301e4271828b00e22f945c1808b02ca138c03c828b00e21b9c10a805f016a171c34186270b861a4c31c875b0ae22d745e9809700be16823adca29177628622e5c0b50b861a4c31c85c70d06189c04b85a18ae20cb41d8836506320b041b0407182ca022c10f85a1019e29742c480cf0ade1ddc0388727028a28622d0c2131706017c05a85cb0caa19e42e486770c2201ac2d08589051a09143bc84fe8b432e0c02f80b50b9219dc30885c70d06189c2e186930c7201ac2b88b5d149629742d0828d048a1d6c3bcc4b703c11d6e02f80b50b8e1a0c3138c48851701e4145875b0ef2033c1108a288ef301e4145875b012e15c4063836305a20b041078b8302ca022c02f80b50b8e1a0c31382210dce017c63789dd0ef2288a3adc0970ae2031c1b182d105820d7c1b2820f0a3e2d7429384cf17060594045805f0ade1d6c05a80cf17ea29742c4888f167312ec4f4475b841e147c29384cf02ca15bc2e486770c221d6c2c4828d111e2ce43bb81d113d11d6e2e386830c4e2e0c02f8b9314950a2e145875b17cb033c5c8cba914511d6e5c1808b02ca138c14586e7042a017c05a85c70d0617b431385c30d2618e428f857100f22d7429384cf0ade1d6c5c8888f17922f4e5d48a24979312ec5d489dc972315c45ae81390ade1684509ca2505420acc509475b8eb62912517cbc913b91d6e10a813900be15bc4f48a29032a12ec152824503b10a2e28f857100f22d7429384cf09c60594045856f04262f4c2c4888f0516033c517428b8b122e0c02f80b50b86172434986770c721844146828b054e16242b7851f0ae22d7429384cf111e2e0c3ad84bb172227a23adc56f0eb627825c8c139065a0ed423e8b9103112f4e5f289f10426147c2b88b5d0a4e133c5c1805f016a170c2e385c90d261a0c33b86390c4e18442b88b5d14962e0c5e98a5d0b43017c19685a097a715bc447828d0eb707443bb45a1812e15c422b8319075e0b041b2836089c715c403c8b5d0272147c2b7852909c6168461989f7044e0a9413083f28b43168410e85a109c61b9c03c81390ade274c3ad897f04322f2615082b313b51d6e2b8809703ee00bc1b08365033a07cc0fc8b5d17060594045805f016a170c34985bb0eb528be4f484bb14891b9e5d48a2e8b43138c5c181650116017c50489d513ee08645e489d30b421b9a5e4c4e3044227da373c5d3027215bc152824517a626045e489f489c7138c10f84e3043a1b9a62ec4bb08251b9e3738a0889c701e44e984e3186631b46198a03065a2e0c045816500be30ec05a85c70d06189c2e186930c722f5c25b806b012e15c40ee802f17ab0d84599c3650761274e06580cf1406311c4ab44e3850225fc2b8807916ba025c5c181650116017c05a85c30d2616ec27186e703e607dc0fc802f033a0d841b2875b988e1d6c4b0c035013d1d6e4ab8943129e24fc19684bb03ca2f52373c5890a3e15c403c8b5d0a4e133c2b78c6d13aa12ec44744e3812e022c09c8571141207cc0fb81f9005e06741b089d306ca2ccc01c809f12bd10660978182882702d42e586550cf213fa03cc41b17060594045805f149e033c03c820f016a172433b8611043a27fc2098221144d104e10f841b0eb6295203cc41b149e033c52a841308322e0c0b2808b0272017c03c896113fe085405a85c50b921a5433b85f90c22138c03586e718432ea451346e794aa15bc2c486e70191138e09c856f09c61b1e62e8a2689c727940ca821502ca022c2b3858903d607c414684ef09c61b1a4b0c05f012a30c40fb89e50042) (q (ReplayFast.packedGroup 6 0xe8c1d080710216290405389c5069d042e045816300be02d42e386830c4e171434a85e100e22ebc0a6407980e2022c02f85710b9a28bc0a3807914562774512816500da2d74513897f0dce02d42e185c50b8e1a4c34a86830b6218bc2e989490582003c0088a23064e0c9425b83ed0d96261c03b810a828f15c41c7838b12f501e651785cd00e225fc50c857116ba022c0b1805f016a171434a862f00e215bc0a38079066221e44678163011601c42e286950bc20fb463e43318b9219dc32985c50d2a18bc0b180710116117c1a340798116058c02f80b50b8a1a542f0807100f1051e2b88b5d0b8a1a5431785e10b861a4c2d8816300e2022c02f856f028e0cc443c814d000201ec09088b3119f0d5446748b3827228cc51043318ae22d7403685c50d2a18bc038808b027215bc1a3895b0b1222cc5d28c05069e0cc41b389fa828f171434a85e1028d2e9610e8095019128be2e680710116017c2b88389145e28ac512816516ba289c4bf86e7016a171434a85e10c5e01e44a4c355069e27dc1b484e31291288e2b88b5d144e017c2bc82c1000a0b1403e8a2303ca26fc19984b300b22e741c1830c919f1624528445f8af215c42b7895b0b12117c1d5834f119e3014271838292b72944502834f09c60da44ad4a2f8b9a017c03883890116058c4bf80b5167228bc2e486770ca62e940b18389049211841f689969673171434a85f90bc2058c0458b81068e2fdc59c4ba582c60e244f6846113e12ce62e286950c5e0e2405d807101162e041a7836506ce0da451f895f00a60292519c2bf030528be0388a198ae215bc5238a4b1427162443c49cf93fa138c0f9894f03f2027a053c2170176022c1b2836706d228cc4a784e300a627f462b80a6938b058c045805f000a2fdc03e89fd03ca07d44e245cd8116017c1c6832d0b9a25fc5098a2b02ca273a509c5cd12fe0cb41c6808b00be058c4e7c0b50b8e1a0c313895692872754271894292af0c5418c831d05820b2450c8bef14a91736196838d0116017c2e68a2b13ba0594373897f09762e92430c94909c627da2e6c38d062a022c02f816312fe0e9405a85c70d06189c2e186930c7216c405d832d071a04e402f857106320b04002836100f60d9409083af08fa06120a3c16300e2022c03cc00f029901c603c8be51752051c038807918c1051e03c8b91028e04e42e689d300f2308402f85cd00e215c42b7813908f611f4196838d10c1051e03c85cd0dce0e6c04589571426017c32686270d06171c0a380b48c9b0e6c18a805f139e0b041648a1917de193418e4a198ae2285604b8362942708644f449cf8736017c59c831e92af01e43738bc900be173403885710ade04e423d847d00f21b9c196839b10b60c72430c2c90632216e31186930c720ed22e6c1390ade031c03c80710746284c09c856f018e01e42e68a2905420acc50c46c7865a017c42d45cd80f201c41d086c70b9a289c5dd8a148b9b1b1c03c86e70b9a08541968389018e0304045805f0592139443081dd031a07c45d685fa90c30cb426a884e90b70b2418c46c780f201c42e683a1018e04e42b786c700e2147c1d18527099e01e437380c7027215bc272888b097628ba2e6c07910b630cc2e689f690b701e403886e707420e8c06380bb0272149c28f84cf10b602bc43084e3175227da430c07917522522057c57901320da41c180ae90b715bc4ff8a2703e608b415040af8ade217443084f710b501e6038813900f2032c067828b12ae0244057877709c22fd44e74b978496139440049cf85021154295851f149e2e5c49f89e904da092c40084e514b91dde1d18a44815f01c409c85710ade02bc3bb44e180d6273a057c071074202ba145c95709c6280a0cbca0909c6257a057c079019e032c057805f14ba293c4ab82c909c6280c27281490d2a189418c80750ee505262f085f90c5e065a03cc4e100f205242b88b5d068a2e041c88a44829301e41cd838d14b901e62b88071027213841d0809706c60b4416080790426058c045805f016a171c3418627051605244e9877894730cbc1d749d3812e15c41b18023139f087c064414989c2025c2b8807107420d8c1688b5d058201e4109808b02c6017c05a85c70d06189c1458a330076171434a859d032a0522145c05f05160c641958a3889c301c427089cf13a601c427089cf07162e4e1f38a44939f0c542f544e180f2084c0b180710116017c05a85c50d2a17842fc862f09c2273c0cb89d387ce29024e7c4e100e20f9c525493f972e2652124c163011609222f6c3a31495138603c82130116058c02f80b50b8e1a0c31385c50d2a18bc2fc85e100e211542b385ed032e193427083188c9b0cb452744e18bf2022c00882cb03e210e4270864c832f084c0b1808b032d1dde244847a8bdb295403c82130116058c02f80b50b8e1a0c31385c50d2a17e42f08bf70bd90a2e02f828a80f301c42b88079012e0e841b1802f0eee04ac1a28c05071a280a3bbc5710742025c1b1802f025615c42b78139074211ec23e809706c60b44160835f06ca0d1460289fb127e0cac31186930c720ebc501407980e201e41f385ea80f31ddc10d816300e2022c02f80b50b8e1a0c3138079186627fc4e483e713f9272661982c9127f017c501828b865a0c6203cc7770436058c038807905151de61f389e080f3) (ReplayFast.packedGroup 6 0x91c1dd8660839b04e44bf8b8f062a17ac000805f136a26844d7807909760b240fa831f133e18ac0c781e50caa17c40ea4079800230f2037c00100f20d54145806f186630ec0608c3306a607342b880bb0272055c01580d1071230ac12285a9132a280c0468bc686a700044d8406f800201e41aa828b018e02ec09c857112fe0d4c4d881cd02ae00ac06880dd03ee2fcc2d4806e86ab031c05d8001025204e42b88a5d074226c4527815709ca00ac0fb8a0286a7147c18a8079000214a42e640798712031c06080bb000204e402f8571019e01e41aa828b06a630cc61d859b039a055c01580d101ba07741d2834516ba30144c78971011a048c05a8c2b0b8e09144c543a589920e921a9c00100f20d54145897f06a50d5606380bb000204a42f683e707420d542728a4086a7033c1c480c7017604e402f85710b3607340ab802b01a203740fb806f068a2d7460289e1131e25c4046824b02462f2a037c389000204a402f806f011a02d42e386830ba60d4c27289e5132218444b9435380be266c4ba861113e101be1c480c70176017c037835313aa2604047824b016a2f345ff459b819e0e2406380bb000204a402f8571135a26d45ae8c0d135e07d427181f3011e267c49d81f9016a00e41b48bc5013d01e606380c10176000409481390ae2166c0e68157005603740fb8c3b00f2077425b85f9074218bc19680cf0712031c05d805f00e20d4c4c88973011a00dc0918b868bf317e42cd4079818e02ec2b8813902ae00ac0fb80dd01a2073400081290a56147c13685f9074201e4317c1671336264427cc4e5130101e661d80cf07120004094805f09f2172c04680b50b8e1a0c2e9807900be12ec4cd89750c23092c5fe44f9862a147c29384cf019e0e2406380bb00be15bc0388a5513ca0d4c4c88973032a023427c45f9839a307a27cc24b024613e441645cb941212ec4ea459b819e0e24000812900be26d410d859b18662f0c60683a10516172a2cdc001136a086c19680cf071204a44d084bb0b3630341d085f88b37000402f81f509c6267c49d81e50b3517e600089b5134212ec18a851f0a4e133c10d80cf0712017c2b7828b1366162437f85e1816a171c341862717ad17364d881cd07e5170e10b89d48b5300046334461976216c21a3c001027215c44d489f701260d1a1aac001027215c44d6834713f90d4e00081390ae226bc4ff834797b2055a145c16702d6265c0e689b281fb02d462985c280e3017c04785a9143900065d4813900e2000406580cf0ae2149c28f856f14522974145810b10ea21e452c84e509ee293c4398b5d074203f426742fb98d631a203ccbf913e1000609c8079186600041a982fb170601c45c9817e85f70d4c1c4839301fb274c5274001800203f40b18b9081fb2ea407e800100f2087c619806b00e204e417d877714ba28a40bf810b8ae215bc50940fd975201e410f8347000201e4619808b00be042c62c80b51452171434a862f000201e46198071011603f41aa83a114ba0354527410b800228a400080710ae215bc085417f8ae2291c5028a6116ba05fc528435580e2022c5308a050eb603545284001800201e410f834780d601c409c82fb8ae21b5c06440019752000206ac2c906a9000600080d502c6029c1d18a2481ab000403c8c3300e215c406a89f7144a1b9c5ae817f144d035603c8c3318b2022c02f80b50b9219dc329800100e215c42b78b3908c2035443a887909ca13dc43984c9148e0e8452040d5940a0e8c4fe400180f201c4045805f065a00040b18161014e1b9c4c383a1144e0b244a486310d06189c06a400180f230cc62c80710116017c05a80010b8a1a5431782fb14561b9c1d08a270592252217dc07918663164045805f016a172433b86110b8e1a0c31385c50d2a17e42f08001043e01ac03880fd029a003c0068c5b03d612dc0fc8c4e81fb30cc50283a10b8e1a0c3138c33139227fa000c32d00f2022c02f80b50b8e1a0c3138001187203562e68a0c8003022c02f80b50b8a1a542f085c30d2616c418a8455074a0cb405d8079043e01ac03885710ade0d1c43c8c4d108e05342c48a3f01a2000406a82d100f625d41b0812100ae0bec07e43478b9219dc329807108c20d1a2e6c21f00d609740f084b70639029e0b18165145501e65d48079145201e403880a70b9a2e4c1cd8a5c8b9b15c45c18a6107360e5c5c48a18814f058c03c808b00be1734053897f016a171c341862714ba19343bc85cd00f2029c0b1808b00be25fc05a85c70d06189c52e864d08aa092449f40a780e215c4293851f074629743bb89e9099e029a2e6c1630116017c03c897f016a172433b865314ba29640b1807108c1042e5098a5c814f12ec439407986a6029c4ee8079027215c42b785cd08f611f4630832d10b6042a2e6c07101160e8c1d08a250dce289c25d82c9143a2524312845f8d2a18ba053c0a706a70e341c8838b1701029e03c80a712fe0f9c045816300be02d42e386830c4e042c4f0824907d2263a198c09706bd042e02f832d12ad029e0b180790116017c1d183a112fe02d42e386830c4e029c4f086c713c9029e045816300be02d42e286950c5e17e42e186930b760e841d180c7017601c4085832d0bda29040538353069e139400289ce8217022c0b1805f016a171434a862f0bf217842e186930b62)))) (q (q (ReplayFast.packedGroup 6 0x2f1c088845b0bae02d4146413382e612240c2412b87ba0412094c47b078610b205ac6550c2502be30a863480ff2ea4019cc11006501be000891a806700cc6198c3d00de2834037803300022474035814100fe01240238c1d12dd01be019806b1866316409480af0af601bc05a820d008e2ee205ac21f00d614ac28f822f02720afc00d8c2b03ba099c09684d5010902be0b18c33178600042b8892712620e5c05784e510ea05241f38695124a171433a82c9016a000449580cd121624c427286e1072e087c035812b045e07e40f784fb0bfe12dc32a81dd0c66006c622835080df01bc0994139857e087c035852b0a3e302c13380a703c104d60b780c8826701ac295851f00961a2460582668257000415f891a825300cc6198001122e04a4024804712ce05644a24129800230cc48b806b00fe05044fa40b58bd602d403286df09ca292a040c06700960202085c41d082e1a5a057c001165e042c49640a789aa020204dc5c9016901be0258b40806700cc05b80c302be01bc4d489af1342023c0318217187a26d40fa84e303e60e5c4cf893b03f200fc04d8079019a26c204dc369136101be019806f02de14ac28f826d000224745068141057e09c2037c0330a56147c04d89e500de09b44c8824b14aa15bc402858902e6294204dc03302e614ac28f806f04da026c18a8033018602dc05381f7015e00042b8856f122a243c4988b2f125a092c09c40a7825205fc0534129941227544c0824b0399029e2b888010ff2139463a409b806605cc604806f82de00ce0008033012a08740fb806f122202bc019806f136a26844d789a909c615e429585270a3e133c4d684bb013609b44bb824b0706055a04dc06f000224440198095043a07dc05389a680df00cc04a821d03ee0004037891d015e00cc0f4806f10c207d44df803f13ba018c60a86e7144e022c04a821d03ee063451282c90976026c4c380d90026167434a862517b5026e28f8001123a00cc04a821d03ee00ac010852b025101be0458033012a08740f981f909c607d40b1806f013502be010801b0676020204dc0010136249a037c033012a08740fb802100de006c06483210101026e0008931072e2454031809a80df058c045897f0066138c295851f0bd604d4136806f13ca26445278953019a0922037c57909c60e0c04a81f5043a07cc0fc81f70116058c095851f0a4e133c5f0818d03d204cc0cb80af00de276a057c24b132a02bc49c419789c607a42b7815703d6250c0cb89e882af15c40ab882083d715bc25d8a45129e065e1b4881509ee20620abc82b0692204a099c08b133629740cb8c5f14960364099412b8bd62f8409541358a3e17ac5f08033012a08740fb802b004207cc0fc84e303ea14ac094812a82670b2401f8369019a027c0098c730b7d04ae000809b124d04a60538265026a047a053c021003604ca04dc001122a24ac489890b042e00fc1b480cd00f3310c04f40338a4e147c0198c3d02c605840538a2713ba27dc373898707e2139426785a1144900ce5e18001025230f4095815700662474506806f857e05040c140338a56147c13680790ade00cc4f2899114aa018c0ca80d90496201440084f718e20762019c52b0a3e09b403c85710066026c43a806f09ca092c4f8409b80660f9c04d417f813605fc17d810b057e288204dc41b18ee092c4f640338ae21b0c36287f910020d2c03784e5069a03644f88195049204442ea86770b4617f400981eb0066026c0fc80a312bd055e095851f0a4e133c1608157144d0b0628f8527099e14ac094826d058227944c88a5517de092c3ff42c1825614ac28f812904da302416082f300ce15c42b7847b08020ff404242f3858215c419a82f30ff10cd628f8527099e0cd44f884e5182e276c15f883c866b092c4c7899b00de1682179c0c10af220041a487f507060dfc02383408583000448a890f172e24c2095cc3d0a56147c094826d00f227dc4ff89d513022824125839702560924000891700ce15e450180cd128a011c160837f066a0202160c047014b024405241cd8ae215bc5028c6d02731624411412b8a4e147c4fe84cf0b961ffa094c12902722d1c09680690a56147c095415793ba289437384bb09ca222a09cc0010ae2149c28f8915124e24c42728875165e0fc426785a1124904ae15f8265023e0064605412980d201e45e18001122e27fc4ea806314120e5c096812b025202d2095c9ff14120e5c4ea80630b8e172434186770c4e194c0958139140904ae4ff8a09072e04ac4d141298252280a09cc3f113fa0b242e5831e825722844fb4129819a2514023807e80f301e4109821113b901e62e189f680032ea4000406f89f2266a000c001025204e402f857100de26a461186e70126055c607802d01ba25bc0918079011a08542728a2716ba0d8c5128389074216a45148a2b065a05a45c3407980de0d1c10e89f680df04e4037812b18662e3c03c809709c104ae0378001027215c409581cd012e2d741b189ad005a055a0e6c12b00de04e45c78001027226b403c806d174904ae4bf806f000204e402f8571039a0d1404b835f06c60d94017802d05820b445bd89ab136a26845f6803b06560e6c18f86230c4a18ac34986950caa187c2ce85f105e60bc40958001025213ac248805f0ace2f0c4d1819517be300c00981e5049a) (q (ReplayFast.packedGroup 6 0x5c437343cf8a1e0f3c25542a585060aaa0fdca7b15f60cac57e41cf95ee2bfc2728b04814f10fc6144087890e1afc36289110172024400b802703b61ad40fd81cf03a21b7405384d10db607240da8a79155e032c56c809315ca025c57886af0d8a02e405b808704962bb415281610b0a104c57a41fb8d7e025c0488017012a009c57b8ab515fe07ec57581c909660e045808afb06ce1b4249fc54f07491d6e3ad84809277113c498492d8b2e0f42487c42f0d0e158a36cc23f0daf167c3488b1e8dab024400b8095004e072c10646b98aee1822243c487045a1afa324c23301de08fa243c5650dca24b43628649090e1b6421f8b1f0d0e10bc2b586e08c9313bc3704487812e24ec48786d50576121c32486d6890f1ae435a81f9002e009c2c1844f0da202740e281b3012e02440498aad1562106c2438ab28d73005c01385370cba1ae407a8964927714e4226861c88270e5c20949398a2a309235cc1b303761ae2498c09701220e0a496c0b9016e025c2b782a5006524ae1e98927847e24962cf864a92431974106491d885a15dc252491b892e14ca48bc20d122b005c01381ca9227025c04983c308e20cea488c025016e04c408f490f804a005c081490b87860d32467c03500f630642e448b38d460f42450c137023d222e11181a303b921ce10f8872835706a40d5853290e7066c0ee43f180c6063c1f8461f859e187a430c2bf045d0c7625d831c90b70d7450a844b0cfd0e5604783950b4920f60b880c8905705cc064482395920cbc5624821961605c411082b70535012e025808290332ca42af481386d20d9c55047ff85d60d2458e47f9973e2c7a3bcc05502011dde110822e8eb7166422d46ff819e0e2c36f44fd89ca13f2373c095044a032236fc06117411b2e25981ca8d4f0e7c353410f97a2043a363c177044a0a6a361c48f094d1aae2cc86aa820b11342c140ff820a006407f46a785ae0c92189c56908590c26184801d06251a8e2cb845a8d43115c21984808cef13ac33b469f87820d0234ec30106811a6e08c86998ab20fca34bc55904cd1a56180834681bb03740a746938a2608fa327c64f0c8e0f4a344c689047d1a2e24d849900611a26283855c8d070f041a5467f87860d5233ec229019119ee61b82aa8cf312d4280855c8cef023c04684e9892213a233ac225182519ce04880c88ce300640e2466d88960d32333c053014919961988a1505a22cf2330c31b08c201f232fc5cf0b75197629b81ca8caf00ec195831b08c201ea32ac01f1649108e0ba80df029d054621181508ca715441d2464d82ce092c08446498786111c231834a8c8305b40a74041819a01041b8809e8c7f0d0c59b4637809e029408284510a72189a31ac0c303050b6e104858285b30b6c16c85328c5f113c1bf4627857a160a311c16f0305188619c80828c3f0ccc192461d8572160a30dc55108d20d7a20cc16f057e106230ac2090145184e219842a826b01a409a4611842a2f9a306c4510b0517fe1618318867f0cfc04145f996a6109a105c20b0b0517c601081c4856b16d403e4271856a09c22f6c55106c5036e06d811e8bd7058406c8bfa8bd30b3c199830e8bcf014410580a28bcb12cc18745df859e0c3a16ac5a105550b4e16a82d30a65175e2a8846906c514962f78b53022109ae2ac826c84c7098c292826a8bab036408840b582d602d203cc08900f1174e03186ca898301b42604071872601c22d3c0650b4d131616b84c48b9b033c51c40d5811e0352124c2170491029e03380a68b970e3462d45c9811225822e3c05503890a7e2b4829e8b8b15c45a6407d80be01f203dc05f00f513a62b584e889cf15ac273441f8ada107a0e9c06303a5027e044809e83db02340f6414d8116053218dc06506350d4604783508633019418c431f80ca0c7a18ec0650639075e03181d683b3018c0ec41d580c60752088c06102210436030810c821f0184087410980c204221a7c08f069d07c604681f08b1715a42c5458d8ad216322e1c68b0cc910be34d842e8b7f1a6c31b45a98d36179220ec68308391696349898487e31a4c1f845a38d2619ca2d0c61d0c35167e30e860c8b3b18742f3459b8c3a177a2ccc65f0cb9165e32f86488b2b19f433845938cfa19b22bbc67d0ccd10a635384288acf185433d452b8c2a195a28fc6150c7d145632a8678877b19dc1de44178d2a105a27cc6950c41138e34a85e8896b1a8c2bb445b8d4215da217c6990aed10b634f857688571a742bb44298cfe14521dec6410779004e2d28012884f168c009441d8b3e004a20bc59d00250fc62cc801287c3011c5b043bb80d630aa1adc09706b5076e03581da86bb025c1ae4361812e0d820f1c06b03c5077e03581de83bb01ac0ee41e180d607820fbc09503ed07ce04a81f2874b15bc2ca43638ade164a1afc56f0b2d0d562b8842886a715c4215434d8ae210b21a5c571084d0c960368324823f01a408f408580ce0212051c091014502a604880a8868f14dc25a43418a720f820a8c09302a1053e049814e82ab024c0aa433b8ae210ba19ac34500fd051e1c681468517058c14542fb809a2cd2179c00112610b06000892c83df000449541eb8002249a0f4c001124107360008916832f000448a417f8002244a0abc0011215052600089108283000448e413980d205bc097811e816b) (ReplayFast.packedGroup 6 0x60c0108067002a04fc091832700de24644d186268043261400ac10f027e019c00a802104062a1c1948a8100ba00f40218a650caa29e202ec33504a2019c1018327027e01a453880d3150e043c1c68329150203040b486150ba201ac53d805d091a179453c818f082e0b24542837914ca03344c886de891b02f41fa83fb03090cd60338203064e2a1c08783291502246403780bd0046005418583db0c4e2cec204818284a3080c033810f150e0ca454080890d6229941b283348183080c033810f150e0ca4540806b14f601b40348a89091203044b986f904a21b2413182810b1e1bf42c88a8b04d212ec29784cf0de909464b986f900ce2a240348a7100d629ec036824b04a229fc2c7855d0dfa1a1c2c88663151612ec37a848d099d18561018067021e2a1c1948a81027e01a453880d300d629ec036864d14fe1b2c5448489018225cc37c858f0dfa164454584bb0dea133c297848d04d215dc364868d04a21572101c2030196043c196806700de0c9c0368015132e285c55d869d0c2a160a34ec023002a0df44e74203821e0cb4036806b0406265c5808c630d3a2bca101c6ad040604fc087832d017a007c4d68335104126b605e801f06f2208655d8159029e2ba2101c13f021e0cb40348ae101a601ac58085b30b6200dc193805d0046005458d808f05920fc44d68af3160e179425983db061a080c1c146e981a62fea365c16917f51ab6087832b065a2c52087c06d138a2754087898b162d043e09f806900da275456f89c5024601ac57e801500422c5c067810f0b62318c3658aee821f27544e2813f00d201b456f812301a62c5c067810f09122c640b4838f0d5a0a042e78109048a2082087c9d5138a04fc034806d15be048c0698b17019e043c58c8169071e1ab405e82b7030d1ab6034806d15be01ac57e805d04c62c2c10b824b0d5a2f2a087c9d500da01a456f8b1700d62bf422a8973021e1be437482810496098c36446e980da2c2c15b89110dd1275615f856513a7051413d49cf87b60c2a32ec06d002a008432e89c28be300542f849c580ce01b44e28a828407005410180a2935b02340ca84169357161415149a38046005422689ac931f14b41a0494f88a20efc1a0413f827e253c4d589a3131d26ae09f894f132b01b403389ab1505263e033898f14dd04fe4ca832f027e01b458b89a315a927262aa83f2932b01b44a7813f1622268c567452b88ba14ac2ec413f865a0cac4a7806d15a604fc4ca494f929e271605e814514650ece1b283b2937f161c28f83b2936b063c0e949818b3e090a4a7c06d00ce253c1ef8a67158e0cb4564494f929e2604564494f936a019c196894f14cd26d6036894f158d260609d898093670cbc51849b1832a174a4d7c21117d126b6227830a866b005405241eb866a07aa4c0c3df130126ae5408329150d26a60f28af2827f04fc4cb46f78d0e2dbc5b546f38aba10a4342448d85c6123425786f30dee13ac25249a7892213ac25349a3827e26524cfcb6f0485265e58b896f86562c522f2c023002a17924a7c01f002a040a087c32712e601b403380c1021e2a0c4c5894f158e0f7c59f494f821e01b406080671506262c58c806915be01ac57e83ad017a048c069896f0b62173c326894f161525be033806d150601a456f812300d62bf46318aef0d3b12cc4b746558966081c0e4447b8a6e160a16dc37d05b50ea61df84510d390b062b1868f0b322dda087c14512e10306194832d07520eb406080bd00ce007c0878a81151a19544cb847b05821614033806914e601ac53e805d01160584547821918b9265e00f8015078211246328340932b007c00a80fa869f0b241a742c1964a29da087c32d07520eac1d6832712e601ac0348067132a103c090810f132e29ec5448a710d62264423882c114ea05845d14997932a19561938b48858302f432a410f80ce043c5a48a88821f25cc0118015061e14dc18582c1018202fc05e847b0896160c08782b10541043e2078121169201ac034806700ba29ec53886b114fe26440b3824b021d26564ca82c1818202f4033856f0ae211ec160499587b626544cb899e9343054c343499f92e6266e1fd827a932f14e430e44ad837613cc256499586520cb429c80bd00ce007c00a806f15020f7c1ed8a67132a160c13e80a3029e29940ac8a74932b02f41fd81888d63019c044808f0d6229941bc8a8493230864545466193162a0a001c011000619824c7c06d131e0cb41978ace931f01b40338a6b065229a24c5c32d065e2c4232bc2c30cad261e35c823c930b04844b845258a4a07624c0c01f002a04024bfc12315c125ee5448ae302462b2a4bbcb6f047d25d60fe822e8d6703bc3594973880a25c605e818492df005401081ca924315fc4904967868602122d3c5b70c520cb418c8005800a01ea0eac5a703a925860c7895f8432075215ac2b50c79256e0238082867f013419f4957818a04c40c4495385a20d6a4a7c2b70912061a4a4c553074918ce1a884fb0a2a18ca2eac1610ba9251603081691849250e10881d8927307b4300856709f524ae49c84fa922319ec2b146e781de03d439b46b381ea1aca36ec06b03ba009c064454f8a9e0d8a36dc5590a65121e27884868d8b012404146bf85da1ad624884a48a0b1414283892a8d5f0f0c1a586a707e5121e17584a48827))) (q (ReplayFast.packedGroup 6 0x1d6a129c25304aa059c5fd435b87420d6a595c4450de92ca60b88ba6964b1a940ef4b1d82d21ba258dc39305920c62088c169022116be22485ae963303d45b54b15846611aa588c3c308e20fca2d3c38d0b4d0a360b1828c89cf13ac2734b078ade11ea471c44311c51ad627586b4959f111c5674acb8ad22b2a05ac06101692bd6197803b00f529a62178a6888d703bc5f8429588d60d8a149c29505260322578c04d01052bbe048809707092ba6049809706992b9608d8268932b02fc4ca4ae38a621a5a519c4351465261605c898495bf05f41504ad995f2079453f4a19893628621e2c55907892b56106822903ed2b3e231867e959b0c041c34acb8ad6224a42ec4f509de2172558c09715611b6e2b886da95770994135827a8db702fc1a941f3843a07ca1a9c3c30db504a609483529567031c1174175818608ba08fc17501be047a338c02b0ce12ac616880309433006c0178a1883db13940f64aaf85ba0d6a556c4f50f0504de132813704d92a3e1d183248aaf155c05f853294fb29f441f463389ca18ca4cac559132920b64168c28817f08dc547406980d602fc0344a8f847200c2546c43d15170eac24146fd8dfa21fa544c559078e08e42994a858ab22dd2541c11904c51a6e34d840e85a708ec169410180ae040253ec2831005240e11987fa8f2f1e5c0e8890280d301a405e82a104c529760dd8a5c89cf124427342a384420a8a47bc5690ad623da53bc4690a9d20a63fc86f51051261e4c384a68b8713cc2e14a2f892213ac51745c3837610ac2e18b65048608f4075851114ee0d023f6c4f309d61fb2379c5410de528ae0dd8a2a87a710ac0d0864707a529de17184aa948b15ac522413f85da04fa3e9c24316de176a16fc2df0fa529d61d08330878b0f1429949098ad215ac484491b87420d72480c191083a17ec30247dd920213d427687dc9203232427787c884d70464135430b803600bc18548d38a6e246a3f1c56b120119e633c859f047a14342838c288f9b1f8c27684ef0f991f8e46984f50fc5239e2b6856b11cd206e2a0853f103529c6119854104a520b629e85410a7e20b237fc08f0dfd19e634886788fdf1fbc27684ef0fad1fbe3f784f511bd144e28984ed09de1f52289c7ed09ea23721dbc3b70a2629c2539c1b3047929c65b6834094df06e43aa49018ad215b44804a6b83662882519c56d146529a630b82ac94cb0b441b04a618a7a150441749ad935a14042868bf094bb289c30749878a0e261a47dc9970ac523560dd81b90ea1233607785aa886f233421b843311a9233647d843d119912762ab849d0a6529660dd81b90ead295621f843911f5294603b81268f2b06cc3ca4a4f888a10fc46a48d1887e11144684a4b80b201541a04a4789da13ac463405d86c208b402e48e3887210fc47146c9887e1b2240cc4eb10321ad2354c7e70d5228e2496c4f3085d19a649686688e9b06ec0dc874c948b2d3c35a4a4183b6133a51fc059061d28e627b85430b1528ce1dc88b28de708cc3794a2f836a2caa493c44314090f5e49383d6945706e43ac43bb80360eea514c2330a8e10a2513c68716de08f42888b2a9237156448d46358c6a08ba4d0c9a1163d28962a48362944706ec510c233047926064c084b491af06ec12142df89d60b7a02ec02f003a01723f3c49509ee139a3e9c7e709e613c43e947e78fce13d446b42df89de13b43e7405d85be0b4402e4a19868e136418548c5888610fc22288c4942701440524a0d888a23222d5c2830b55282616f849e8d8706e436146938d260f52502c0f513a91a8e35183d693ab14144ea4a0385ae0e7c1ae49ff837227f62b5849109d62d3c25349a1846626824fdc14504d127c62b789f093ef265c2ae49f58462273a4f8c5510a651bb600a86ec93db0a0c33d49e982ee0a82274c4eb09d1279613d89ba8b1b1514141858c93c3155426749dd82ea2e2a4eac55d0d0e1be65b786450df10f4e28983d2939f26842b145ab8b562daa4e2cc270ac526b6217842b0d0e2d9434449ab880a03fa411c82314cd268e301823c932f267c3434995878e14ca2b0c5610559264629a85828cb7196c2b14985817e00c216ac2d50c951bde37b8b1e8db308cc07a86d88cf719ec58f4305860a070c1a3497f95862b342c48aca92e705b40c1495f82da03224a1c0f5048520f607a83d7124a090a410c16d030d1bf643e84f711051be634983d28deb15a4364c53d185118ce1cb86328b4f033c2d3428d84260a32038c0cf00e11afe27586be863b0e6c18e46b3844220f2358c2130c0903561c980d4833b01640ce45c98286259a2e2c0cb0b91000600085c4891b130c2464047808e2cda0a8c17902a1000e25d80028d5b03ac12142918522252234ec21f03c119560158019039507560cd81de8007000c0ea4615832a250a2f2c4710cfd074e0c7821703a506760fe84b3033a07222d7c3c106a903760bc80dc80f303341c88078818314f4060448d8a421464293852d0d4a0f4610f81dc866b014c05140d9811603640b08baa84a32d5c0c142038976257a087c4510681005600a8971002a0fd4087413f886a0ee41e8410f8d6604fa060c5af0b1500560a2801480cf146c28b83f280bb07141a3402189fe0acc4d54015827e0054033810f00d20084538832d12fd008609f80150246265400a8121017a) (q (ReplayFast.packedGroup 6 0xd944e885c507222f2a07ec0bd127a032c044857f041a017c2be85370a6a14e40fc832709ba272c4e8832f065a0e444e089c30cba0c242648365070626dc2e2839f043216ec5d2815f0b4902f61038395017a03f4193832f0bbe270207ec0bd072a0b9c103820101fa028402989c1137227445018391138e044e16284e281fb02f4036839505ce081c10089b9011a017c2be85370a7208a405283650bd227441bf8391042a0e7c07e815f0ce502f61ca820713860cb41c682e7040226e44e880bd0226271c27282c90cce0d941f883b08227014c29b853903ad02f610382011372274410a839513860cb41c682e7011a0244114822d138200ec16184e3138e044c03580bd136e12ec5dc86568227044c1d0882a89c70d9c09d84e507e318ec22f83508227145c1b189cd02262ca44de411380be14d40b585a50b62044a1cac20713950b9e10380cf1395080e193857d03f207f45e18a37070e27e451e832d042a28c45dd84c9140616ec4ef8a350bee06540f641d785a22e2a0dfc33d0611040e027810282770d9c59a410d94060434526411380f604844f2410d858a0dac31941098a6e15fc33e8ba50122245a058c0b1027614e407f40e9824203fa058c01f004a00ac28b851d0a6a146c114822d021209ec18d8113037e03a44c180b1019205dc1338a0b03b61c4c12589d68163147428d81bf01d2044c086822d0a6a042413d85370caa26ec50b80cf01a200b400c802b0a7208a405841bf82de08b40848182822704341168535021209ec18d81230c46260a084c1090a3a146c089816d01d1042608b80d10a6e1954086801f004a19f431f8389024200b400c85390212272c4b28979006e06fc193807b0b6216e42e7851f0d960ec44e6836507420c444e38367138106fe1c485370a2e14e428d830f13820cbc57a85b90a3e0ec41b389c707420e7c1f941098a3a146c074822d01a214dc0868229003e009433e863f024200b400c802b0a720e54058c1bf061e0e2429b853509ba080c05885b11682318c57a832d13be132451840b18a6a14dc26e84b70712173c2d181d705ce0c8c25b85190a2e29041228109016205a40b384ff0b1e0fc419689b287e314dc29a88bb03721dfa173c4b7147a27bc32b84c91491075e5da85cf03ca19340eb8961135e091451686c7140d080e25b89991312144457a84c90b6225f45da81e512c106fe0868039071203440168019005614dc29c822903f20c9c19b807b0b6216cc2dc85cf176a147c1d88365062213540ee81bf133226344be84bb0a2106fe0df89df0d960d9c4f583a113c506fe271803900be14e40f2818f037e080c51882ef05ce1adc20b42038d96080c51e8a5f06ce0e845294395821a00e40688229003e009433e863f024200b400c802b13261acc2d885cf072a0cdc52186cb14ae0e8426a8a4d03ba023c16483f113cd0e561c4805f0a6e14d429c830f146e137452d84b70cae290c1cf83a30992293452b89e702d208641ca46b3821a00b400c85370a6a14e45a08c63064e279c18784dd099228dc1958a428c7f033c0a28a16863714d413d8968822b03d4383410d803218fc4948019005a14dc29c810d067a0c3a086cbd3045a08a448f8019179a2f4408a802b0a2e14744978391021a13540ee89fa821b00645e68bd1022a2434122812101a214dc29a84dd096e1acc49182c3063618a45a9810c8d67045400f80250a2e1474264826d06461aca5e9c22d00322f345e88115005a14dc28b851d0a6a14e4193830f09ba247c1948923099227ea5e8c53504e624625e6cb6117892f2e62083b0947f14dc2bf8539041a248451f4bc9911621cc1064bc58a6a09ec48c4921805e007449045df80a6177a5e1c57d0a6e14e4184805907060b441874bbb870e252c5188a030b8a0da451a4bb98242060a27ec21509f9193e0078318883f0ee4327841e975f0a0c3fd4b7b81ca053a4a9c1dd04d91dee3a6877a809b013459b442186ee10844a94aef81ea2dea1bac0ef135904a6228830115dd02ee2b880bb016e025c0498128813b02741ba4bad887e0aa25d5c3c30675265e0dc89970c1d2e9e017802d0475263e2288301131e1a52336c56b09da111421743c9887e110c43242d3805a0f2433682d306952e8e2ba8b6c974310e42218862973f15bc2c1486f887210fc437489f887e10e444f423588e217b2076c23501da08fa5cbc43f085d1c4e29c80f50e2514464c9898d1312033c32b4027804e025400b80911242021a0a9c1530a2212a25c9c4f1130d2e46069810c83af063c0f281d691ab0de4333479591aa1e543f04b8f8a2208f239ec0f50e7911862308b1a96eb13cc5ba4b8b86f20c425c4c1670dd12e1e0678af4948b13ac5224b8388ee0d8a2efc5370a72177a5c0c16d03092dee22181a096eb06ec4c34b6d8372261a4cac99500612d5e2a8847906bd2abe1e18aae94bb14f42798a5c969b14e42b884490b052d263dc81b90e95000e1cd8002968f110c21747a5837206cc3d246eb89ca1baa5a0c03900f52cee33880fa84bf07840ee825f0d49254e1d08952829330440a44b39806a01ea169c179029d088e017802d05a5068e0d1822303b5289e2468873068d11fe1ce839108fd17e6030806304a9094e12a825300c217e22f2c4490bc9261e5138503130d289e513855e966b0e2c1d84b2f887e) (ReplayFast.packedGroup 6 0xe3c5e3808b000e2a5454c80e50911037e5cd861480fb087c01583b480232aac008821f1532018c03e80df152a022c12480e307de026c61f40e381be2a54008821d1536087c54c819500fa031c12480d1005a2fac5d981f1029a13942088a15154901f606f8a9502ca0fa455440038622000c5314011802201f454f40e187422a92008c0110137096455340119556037c54a816304b62a64031808b049224d404d83ef184a2f9c5ca8be3022e0fb455184bb037e0c7418f8aa1064e004416682cb0ba60764126824715e22a742148a630d0a01dc2ae85650e89026e2aa84b71556037c54a81630502096c54c80630116038c070824901a200b400c802b126e24cc299849703ee2a6c0ca82e70d6207c40fc84e5154a0fbc04d82030bc605340e48411152e2d2c0da8aa906be162444443ef81c2037c1ce839b15520fbc55142e78116092406885fd17d6178c61f814d07360e5c2088aa316ba2a9212dc2e704b5122626584cd0a65096e01581da8493096c107802b03b6096c555821b0491096e54c82111536083c01581f6825f05ac097825b153d11762728a9a88330e4410d8be687672a7c0b3841915250036006816b02d22a7c549807d86ba05c40988182801b0cb412c839b00ca0854046809b0b4a161c5a985b10c5a0ecc22e84bb153221cc34e8a97048a00e403e800d1526193c088445d811a08541cd806504b217821d9c06504b2161c31683b287e3222c0ee8a9b031a07b610a81ec84b3033c12c43bb865217fa146c3ed152509662e48a6282e317240b8424984b22a7a0b8caab14c60e540b7816d02e22a4c54a8a9f051a2a641dd8248851b018414683bb819e2a9a146c171153e086c0b98aa90b120e740b68a950116057c061809b0b0e31542b384ff096e07844458245051a2a6a005c00b15360c7c25b888a876b09140ed43b3896e2f5a006c21f10e607841b58a968013059c030824b000e2f9c5e38c01001a0762003c007001214921d3c20f043e088454c8a9f032a092c0ec8b9b0ba90e561cd839d1546069e1f38aa8834b06940d38937126604d2109c08d04262f9a1b5c1e5153a097454c435d85662a72199c17103050cae00c8b368637033c03e4311865a0ca453182fb15410b9e12e8a9c85bb0eec59b42c5842a24e215ac21d18662a642968523056a03141cf83a115562a8c2678aa906c612ec1508a9f0b12223a15ac2dd0786285212cc2591539080e04689b083af0cb40014139953a04be09c812f01be2a540b181cb84e22a7a0dfc4bb05860e6c18f419b89e613c43eb413587d60f94299410d94fa2252084c0f50e7d040e05f8696820303bc07a870c81fb204c56940bd817a2b5c1b58aa6817b0dc41b38aa48163033c15a813a800b08b400285c9178a051400285c912310016116853513a602f400280b10a7208b408181010636188c4c1818b0246285c06780fc820304c429c80b1017a040c10089f3000a08b44b4898303220234090805f03f2285c31f80fd030e057c0b981711436282c1c78213180e1ac207ec47d0912286c1c781010b6218e41d980fc8203286c0b485cf0dd103f629b853916822bd41938309141d02f611680bd128e051419940bd81fa033c05e80050072040403d85b30b7a07e4467804106ca043411681450211043629b8539037e283a084c5350a7209ec07f831b02b225cc4d24101845a14d4090827b0a722ee407f831b024605bc4c140fd8a6a08b407e40bd8a6a08b405e80fd93a6285a05ec5350a6e0c9c26e8005016214e411680cf065e0cb405e80fd0212048413d82e71422040418d83ed0246260a084c5350a6e137463181090992274c50841098a6a274c4eb40fd865a0cbc19385370a7207e42d885b30ca216f42e2836507560e9c1b48309146a28c41cf8b3100da0f9c08484111476057c22e40bd896e0ccc4ae894d024213244a081e518c62e644b040058a6e14d405e80fd021a0014193832f04061372002c10d019e02f407e81fd124214dc48a8229045a04d4199812103ae00144a58af50b72147c1d88389071e0e344ac865d1055001605e80fd03fa24840868135045a0ccc0eb8121019e14dc29c80590396066c4a0895d072217a41d8894d0c7a12ec5f185b5000a172a0ebc5370a720d940eb80590621075e1b28121019e252c1b38af512a216c45d8895d14060e442ff894c826b043405e80fd03fa248429b8915016215f428d8229045a07e41628387026a0da41b881d714690b9e29a82e6826b033c29a8539119e171409085c104f61de409a42c5819e14dc29a853900b20c441b288cf0b8a04842e0827b020204d618d851f02460ec44c183890269043605e80fd03fa248429b8539045a07e41ae810d147e0164193831106ca255406588ce821b0b1407e81fd017a15f429b8535064e137425b820312aa28041c38a5b065608540868a42858b02f44aa822d06ba07e406582c5119d0d7629a812104f6285a162c0bd058a2552199c53504f6251a162c365017a03f40fe892101620b14526836b146d0b9e13d8a0e858b15f428d81d786ba246c1b080c5029e0d5207ec9cb017a24f401a80fd019608b4103812100f616e428f81f9119e0d9429b853906d20dc44e389c105a2075c18889c300ae0e344b283b502b211f4410899c840f14d44f241d7866603f405e893d019614dc29c81f90612))))) (q (q (q (ReplayFast.packedGroup 6 0x1243104003800e000c0048a9880072a9c00183911555000e555801f00c22a6c1088aa704b21724531805f011602345f38c010c2a091403e8a9d000e01b4001817100e22a9404b80c904422a7c12588a1152501c600f80611536084455382590b92298c02f8071011701f40308a9b032a2a74003806d003e05c405983b304420acc064822f012e2aac0fc8aa509ca0b1203ec061153608442e48a63153a2a9c12c8007003e017c1c483a3073e2aa45528aab00e204bc0b48a9280e31394046892a80c317245318071153a079454b82bf00c101c65538259000e01b400f8171153a01f45d2807107120e8c1cf8a9715522a94555818f011e258410c8b950136174a03eca9d154e0964003806d003e1724531805f02e22a6c0468211135e30045ca808b00fa03241c483a3184a2aa404dc12f128a2a4a03eca9b012e01f4552408b9536023412c85c914c6017c1108aab153e0ecc20c407d9556139435d4071954e001c03685c914c605c45d2819d073e2a84552800d80760cbc0584007800e2a8c00f85c914c605c45538259065a0e340068aa5143a2f8c31e8071153602542708a9907622aac4098219015e06740f28a9680e32a8c00f85c914c62a9c0068aa5143a18ac5ca808b01362a64108861500fa01c412281391525026e0068aa5000e05c42708aab09ca1b82045c00d154a2a8c2e48a63154e0cb4003817101162a6410f86dd09c213543758aaa8117007c2e48a63143a18945f58195042201c454e8aab076607b41108c5080fb0e342e48a6304b2017c54e82b3153e0ecc125821318021852006c00702e2025c2708a99154e2a8c2e48a631556086405781e5152e003411685f116c500362e48a6315562a9c10c80af03ca2a5c49b893300c22a6c0068aa900fa160c10281c716fa12cc1c3891a80fb17245318219015e079454b806115360034554838d04b2007c0b884211542195c09084850311018610e8974800f2a8c00f85c914c624dc499838900c2160404580ab15562a9c03e8a99091a2f2404d84c709aa13440688aa507422aa40068a9b056a001c29940d18b92298c1968259143a2f8c31e813b07622a841b283db061101f60fc83890b92298c10c80af03ca2a5c0fe8a9b001a065403e40af8b92298c12c81d6815708b4045409b83462ef4106408b95660afc54e4061954624dc499808b00c22aca045c1f9003e0e242e48a63126e24cc5558aa70b0607fc1028a9b152e0644006807d858a2aa427280e080c3187454e401f954e0184555801f153212ec55184b7066e1a9c5528397011e01b410c85c914c6017c0b889371266096403e821d174a08bc1d181fd03fe2aa454b858303ca00e40458bb9177d022e0b48a930916255a03ec25900c22aac00f8a9909762a8c25b83370d4e2a941cb808f043217245318a9b032a01f455082cf0c3e2a3c5598aa903f207b46258945051901f61cb832f0225018600f8a99096e08ac1168aab154e086425d8aa3066e09640b883950b92298c02f80210d4e0e8c5528aa9011e0d7454f858902d6161c2b384fd03e62a6a010c06d019200a4192401f954e12dc4458a9b02e22aac10a808d043e1b740048aa30b92298c4398a97007207740c6838900be000c12c832d001a2aa41d08aa50592139400f8ab303f20fc42fd860117d6053c20e80af187e2a540a580d4803f17245318873152e00e410f81dd031a1a7402f8937126608b400f836b15262a7406c825f02a22a5200fc77d0eaa13643cc4009843e0022008c6a503b9002626481a503b9001e12b8a9c800700b40718aa300422a54001838907320e4c5548aa5084a2852001caab000601f40038aa9003e2a9c0088a9300c22a6404d824901c62a8c25d8009153e00942e4882b056e0c4453183a115660c740f28aa50c562a5c28a81fd08ba13ea001caa701c62a8c0308a99013609242e4800280fb018454c80e315460044549824901362aac25d800904422a7a030c21f00422a54073802d0032007c012802b126e24cc0ed81dd0986155a005c47d075d001e01580071532002c11383b5000e2a640088a9302d20924068809b178e02346198a9a80172a7c0718aa301a20044549807d022217643168bcf000e2a640b480610492026c5e38213001501f60038a99048a0044071845500422a54073802b1392077a003c0e315462aac25d80df00222a4c0b4824902e201f405580070012091404540df80222a4c068821d04422a6c54f824b01be044203ec09b00222a4c1248169153a034436f8bc70242091412581ca80432aac01080e3154601f454c84bb00222a4c10e83a71535008604d802081172a7c0a68a9c80430044549807d1532045c54e824b153e038c551839b02c209240458061184a14540d384bb02e2008208bc0e3022e2a8a0d3c0e315460e6c0088a9302c2022c12480d1048a026c5e3407d813601f40718aa31556045e1cd80111526022c0b080d104922f1a071c0111526038c08b8a99153a092c54f824502e208840a6c2b30535045e264802d022e0cdc192411781c609140088a930492034401580c707120e8c1cf81e315522a945538a9902d2023c12c824b153e2a7436f812104e1038e0088a9304920344071838907460e7c5548aa5154e05a40478259178d038e55381a704b200b419b8325096e0f1c0088a930492034449b893302d2) (q (ReplayFast.packedGroup 6 0x1a443fb82310b42156434c82ab0d5e0a0412d40718222160403683f508020ff4567842308c609f411a83c3112a01c42ac86990d5e09ec04d40d581de1cf204dc42301ca05da038c0ff053a09d453e8ac30e7a2b0c2118add024619041958a7e80db09f4088802300da1564038809b01aa04bc06a827d00da156403888390ff623341fd871e81ab01b42ac827d046a008c088853b00e2026c402823308d6068204dc235112a026c4518825119a065204dca7d107e15a45d6407180da15642aa811104fa008c0388235049215a411a843f085e185c416814a80e301b42ac8111004608d4124856912062bbc432406d822201b40388235049101f6077810880e301b40888235004601c41fd8883087e0dd43934071846a2252036c06d00fa16041e1807106a901f603e853d004615a4053407d80fa09f441c407d80fa10fc2c083c300da0d5422a809b175e163a04dc581078601b41aa8455022209f4011890b068a01f443f86a910fa0f2429e857f0af60fec0c4871f01de1574235868f04621774469812504f6041c101407d80461bd2036c02300da037403e809b0dea160421f84450a7a0f0c1e4885706820ea4171887b103221fa04dc27d046a026c21f844303da23b204dc07d022208d401181cb049101f60888235112a01b4038c4550222008c2b48b2f110101b6036840303c501b603e83c30b020d2c21183f305ae0e7c036802315d215fc2bd84c1013608c405f80710ac61a1c5b7823f01d6075c37a83c9088a03540edc43f10ad075e08882350046220c124843f03970dd40d0c3fb0e4d01c62bf83c30af6130411a82310222008c03881a1112901c6088827d133601c20d0c56903422bbc077872507f621aa0dac43f1101027e32f809e82ef15fc2bd821281370b5c1cf8423013613040ed826280fb0f0c21183f3066e160421186af09a209f411a8acb0222008c03e888710f610fc414407d846a2b2c0bb88811106240c2c086f50a7a2fc407583c900fa21fa0cac3fb0e8105de11a843f096a10ac2d08c270ac6052e4018895054a20fa097c43f0de9044613e825881c314bc09740238046136c0f381950416008c2c081a502ee11bc104833d01c1043e16c84c0805f1cdc275873a804700bc01181e7021e10140da84eb1121043e127817680d7256c5788386805f00bc01180698ab61372017c0230b02075c0bb8455044e08d42ac81e7005e14bc034858f0502130c1364069839613ac449402f82ee0f9c11385590b02133c03581fe804705dc1f3846308aa089c11a855903ce0f0c2bd84d700d2008c01788d3092e095c267402f805e0b0449388ec805f0304307868f0b322ddc37e40238b0206540f38227046a05dc011820b08c611541e18ae90dda044424b8881112a22444468b770d5628e2011c227078616042bf802f004600b400e8499021e2ac40a5818c80d3079c0bb84d70b02075c2398227046a15640ca83c315d209f42bf857b00d2099c2978b7b1216052c16881110417217c4938852829714bc113819507861604574857f0af60d1c0d6820b038602fc0a589f510bd099e469812e8423249c44b41778422089c1e185810cfe108c1a5869902ee026c131425f843a08fa12dc57f0af612241364211828a15941084177844e0f0c2c0867f08461a641a5857f0af605dc5bd83370989089e11a81e704fa089a12cc405048d093e13e84630315093607a87288497249c40342278b02075c2ba822710821fc441a854501ea092c20289d5107d092e119871508d620fc123c3ff0315089e2ba82470aea062c202822701ea27541258894844f089c3fb424b8b561fdc4ea8802849321b44938894848f0a741ff840104ea091c3fb8803046e2752123c0ff046608dc55e8ac3049e0a0c5f88894846f03d4077871a844f21b44f6886a843b03d44344213891209a2108c27d04f5080e2bf857b0a6609a42618a0883ff0f0c574846f08e619f20f9c3f5031507c61fa81ed87f6062a0cac19503cf0fd41fd81e384fa062a0cac19509ae13b40f188690aea28120f1c4ed1121076e0bb8b7a8393075c357419589e206540e484010dce15d41ff84ed110e275447741c9832a13c427681c904fa0766202818a83af0fa4211867e8397249c47841c9920a06fe49388ee832b13c41b281bf11120f0c23885e50aa206542118a0307e506fe1fc83f707ea13c4443887b09e215d4307868f0b322a2c42541b590ce249c443410f821e0d320d3c435083d06961ac82d283470e4c1a7413d871a0eea003c13d000d06760658b38832b1124341418f8aa22e0a0c6c57106a5062611b849c82f314ac37441718cc22c5a0b0c22703c1055621f842a829f07440f3414d891e13c45a78486820b14e4082414b88960d6417b838481cb0394320413b89ea2e5a09ccba705b104be1338269044e004208bc1b9085a12d42bb859f171e129a089cb6d0ecd044629b83050db5043e0a7815502f20d2a073c0f501de1ce2071c443107903861c3844b142a0e0206fc42b0a121292052c04f014903460dc80d1048503660be893e81ab0c0c08740d18d7212a2058c38707060b4450a40af8a02243a055c2811221026e19b84c90d4d022e5708ac902462a1a03ec3c10a7a0d04171881880e3110c21f88ea80c314bc290826480930e3c0b585a4803f0de453240098e221c9c1418714800f) (ReplayFast.packedGroup 6 0x2dbc039800901ad01ce0398b6a836313b43a740d7889a04140d880d6802715042ae868716de004c0f986e716d506c619f806e808b10fc48740138a8215743438663134e1ad433784eb0d0a181c5b7856b1852288c022801281af0414294806f0682101c362404589d62c7c342856b0a8208cc1a58c288027011433b84910ad615041198b6b03621bcc2fc82c701ae004c2138c4b077a105427384e9042a1812142c47905090d3e2778b96869b21743dd41a588960692172c2e5092612920ffc90f03fe239a1a5c49110320f34214433d9596243a19ac43f0f450cce22288da816313dc058432b8872230a188c44314190c1611982ca860711e42f642a588860a92173c43f088a204216cc443088a232a16ac445087e1e0a169c4ef120d0b3e2218445101d061e2218186859b13bc3c342cb888603d41eb42c5858a1f0427687c6858b13bc27a88a884db09b430d42c38a8208cc0798bf0858308cc57742b58ad61eea14bc2971291061e2228780818b03140c342998aa60a64236835e8557111c2c142a5888a231a14dc9270fb50a4e5718010849b108c5d5423f801208320bac00502e908962b4856b120d02fe05f8532831313c45954113844a0fe442881890226093c1498189022615bc112827d047d044e089818983120a6c12687c4853715bc1128293031209f408888a709da22e20c4c2930426062445a843f05221fe4405429390a20624149843f087208d445742938312089442588310ade0a6c2a88009052608fe088823e853715441278293842610bc154868705022dcc49f835f116e11543ad428d887e2122143c445087e2292142c477019109d613a836906ce2ada13acb1306e22ae20c4c3f50449024e0c78188802b0054049415b802a056a05ac0150169062600a818884e30054345426d802a0a4a05fc015017d09a600a841284cf005433e425b802a19ca12bc01516c5032600a80c880630054018423f89e213ac45442259096089411f82571086134c426848f0ade112c4c8884507fe212421d825b09e600243d7425b842610b42bb84a704b306e43b34257908a11042788213022e1d9a11fc845044a08fc109884b108e1d9c26983b9109a095c14887f284af06e424782331452268a11fc23f11c6212c3b38249837227f4427423f844a152429a823f089e2e7c14a827f144a005449d846d0cf90896124884483ef07dc11283a4849f13cc27587c6849b13bc45c4249924e214211fc8431096211c42282ef09e228ca11bc46706c5089e2a8867f023e1aba109c56b109d082e15b833284070b0c17841ff8a02142c2d641e78a822c5200ac01507fa100c4b841e388921a7a0ebc4ed1851005600a86ce815b02b403d41cb8a7e15043b041a785322d5a0c4c2930ca505de1b485c48127024c4af415b878a2652088c5390c1902c658f8b230b19027e1c1833506fd01c603888d909ea1fa2038c4f309e21f52011c7ed0fd213bc482400980e2002408888810012008c0888877016203d4093809f0012044405880f516d6200c2ac8b690c9619142d0865905560a045bb86a108aa0d7c44a40b180e209f40f68009022221aa04fc07104fa20e4011827d106e002404f827d107d027e13e809f07f220d204fc1f904fa008c0388009113e02c42ed865902b6091404f8405107d027e2b681770c96165c2ce859f08b603d4121809f0e2905de07a8b6882b706240818127924a2da2058c64503122da2036c5810161002613e80710012069c41c4009834e049c011807110de002413e806c824f002413e81a7024e1bdc3f84127804601c4437800904fa069c4d681f9048a072c41d853f13ee1574343868f0b5217742cc8177013f049c092815b02ba120c06780390baa0dcc04f41cb84fa008c0d388370396115416041cb8582153c22b8840834f002415685610c2e141c4bb40dd86be166422a8b76801301c406e83fb00120686077871e8013008c038886f04fa062406e83fb001203bc388871d0ab2065422a84570e4e02ac1af41958cb61202072c0ef0e2d037607a827d03120024072802310c601c443285630d1e24442cc82810d42252406e400984fa0624122807101de068438f8b1f0cf61a3c0ca8008834315041fd855f04fa062434885a105560a94140865301b906562cc855116ee11541b1418981ea03bc41a817787f61c52097c3f501fd040e58c87f080e3100403840b5817202fc05a40e581ea1fda06ec0f510d9016602c84b30bd102d62ac8bb70205026e07780f50e6901ce077824c80e3039403883ff07ea0ff4011812f01362e84039886b0a7a1582039c287050a233407789d50a0a1b8c428887716d2190c3258b210b36167c093812501da01cc05a8bc70b160e5c0d3409b81de037404d82ab10ee185c3228b68825f08dc38d844313aa1c92072c07107ea0ffc072844301ea275444a855108d20d7c14080f508862754011812f10ed052e09380770f2504be07a82d516d1039607282810c3621b2072c71b01bb03bc435809b8556185c30c8b6f184e1a22038c27d07ea01c4493883480e30ffc41f406d93aa20d2011c27d00460444036807101360fd411a80dd01ca110c41a40e58dea20fa06ec89d112a1cac221837481371004036407180da10041fa823700e201b41fe8acf084608d4011858107ea118c1e189ad088621b430785ab16fe))) (q (ReplayFast.packedGroup 6 0x61c2b583fb0e85061e08480e107ea02ac06f88d1121d038606f80ab01c1042606f80ab054a04241a581be8213037c05581088253002413f4101868a085206fc189036204a40c381db035e037c08089ac830f06240c380ab09d606dc16f86ef11be069c0e5c18f04cd06de0c480690a7a158441941b187ea04a20d7c237121e15b442a4129831204a446281ae829f15ac275890e8253061c0a781b70aea0b6409481b0836f06240d7c1af16da26b407a8780835f13ac50288c8829f06240d78575029d06be30786870c8a2dbc37a84eb1192066e07a824309461a4a0c4c44509e22db406f82ef0ed6037c17189ad01d6078c5b6890f0ada1db20c3c0690025037e06f85030a0224720bdc0f5135901a611680690522061c0c4817b16d906265ba874a82f705ec36b8374830f01a414880ab030e1dc405581890a821ff20c4c0ab05be0b9c3dc418780d229dc055855b07fa1372084c109037d053e5b681870de901a6116806881c313b44424069815601a4070819b16ea2db43ac40e180d202ac52e81890e9e0b7c5b64069815601a43f5879d0366066c199867880d302ac03480e10c1e1a1c2b481b706ba0fd40d740e18c1e1a3c2cc80e109aa072c3e740e18f9e053c5954069815603840eb860f0d0e15a4034835d080e06ba034c0ab00d1075e05581b7836e183c3438b6f0a7a15a41528c29055606cc4a140e18536075c3e784070fc210f4307868f0b321a1c2d48569035e0fec38780ef01c2120a0ebc29b0f9e183c347859903971f141fa8a8d0fc1072635c84ac836f1e143c58441069906be468842e82f702c41ba415d86d60c420a7c927055502ae2688033815600cc0f840e186e60572057c527068d02ae0a7800900ea02bc05581a7031e2c1c229891304cd02be2eb80ab829e2864055855b006609ec03a80090a6e2b540db83d10ab20384030817b12c502ae0a78009080202ac583823508a502ae20088c5015e00cc0a78401118a06bc03a8a19015600241e8826b0a5e2b540dbc667068d06be10884ed140a226a0a7c1af0a6e00cc0db814f0363158c13c81b0836f09fc07e414f8aea053a0d7c1af118a243c2b5821d135906c60ff890f01ea239a0d7c8c5029f28143ee40af815e30a450288f68277136420740f9818e2de2070c52d0a4e0382019c4d90065017602e807e806713441168075052204ec04280f90a6e00cc0a7843100de189a0a7c1e7067900ce29b82b305722d3402e87e30066160c218814f0a7a0e0a0a7c1e7185104ee1fd80f980ea03e415f8a1904560d1c0ee82b700c103e62ad813b081e03e418580750456077415b8a8281f304ec03a855b01f104ee15e853701fa013453281eb091611ea07cc26f081d02762ac844708c6072203ac07509a203e440d809d059e203c40e856b03ad0276009822d09a201d407c881b027611142ae87dd184e027209dc781070a1f2207cc0750db20b3c502409d885615ac434407589b2004c116813b00ea1e7c2b186870cda1e9a03ac13b002601d418b83a3087a0ad43fc4075827602741fa87cd058a13442a0855d0d0e2dbc51081af036e15d411986850c0e1a3c2cc868d0bea03e436087d103a2053c32480ed14e2095403a82530436059c23f86de827702741c283f5059a13d43fa409d89a2072c2ae8687013a1d3c3368754813b13440e5855d0d0e02743ae866d0ec502761fa84d103961574343813b16de2dac07585bf05aa243c1c4856d0ad606c4171876f0ed20eac04e413b82760e6a173c55f0d0e2dbc5358a7305ce143461443a3808a2d7c2b68b4d0f950c5e1fa87b6859b158c5b882cc84a7074434286070d1a164c25f831704a50b360d98a6b05ce19e20d8c1e30f2104ee09d81b10ea904ee2b9813b05990e6e5568750872b2c2c587832d14fd01e610c80788713084c143890e870b06cc4d043838fde243a1bac4f109e61e7a1b5c4f109e61d3a1aec85909ea1ee21a6c53d0ad2183c6148687062224b4278874e83cf0d3442e81e686231d4c27a878483ef2b64576417982d205e20edc44503b506ae2b781ab03ed09e6188844304f21a1a0cdc19b06b905f60be896286bb236c27a87ea86b323d447984f711f10b8629882e086ab10b435188b30aee0f3a155c2ab09e213cc3e442ab8fb613d446341a5888610e447440fd8ae20aaa05dc1a5089602ec01840bd817a03f45684353805a0c3a1a7ca7506c50cae24d8346818729ec57e832d160100d60618184800700dc01a800282e305c4195896f150d0b8629782e08657262c1948a8084f319b41954237888a10e442a41298aa608da07cc65b151903de094898f0d2a03dc07c82708497249c3d04013802609e4039824a869715ac48742c796321e3206fc55f0d0e309c33180de8207143c1ea410181d6040204ac09501220832009c0130a821582009c0130a820fec2af868716de040c41a427987f6004a10ac67709ce13a410a890083cf13b43d84109924e291a080c2e303c5039e2b5834e81af0b8c52240138026035c039880881af004c0f38722816306e45104013802601ce2b186910b420ab2009c7f1002601cc0c585410aba1a1c5b78b6b016229ac1fa810081632dbc51081ad16d603ac3248b190cda1c1c4c7870480e7062c2ad827900e615042ae868716de2dac26883f501ce02c432485d7021101ce2a0855d0d0e) (q (ReplayFast.packedGroup 6 0x17ac5c4815f048a2c0c5738af901022bac021801506a218c420e819115ee09a433a84751719005600189d7002901260038ac101a6000c57f82c9072601044eb86250c52117c5a9835117221b2c2f58b89048a2c0c5738af9002b073c0a886750b2206aa007cadb15fa000c57f80071582010453d803701862c6c314862d16a616e405686e880172c041b2800315fe0da41b38ab50cce2bea001cb01001e2bec020800b0b622e1c53d81430005002e0078afb1762173c09e804915f9000e0fe800f15f6001c56080030286005457e8b01019a0dc409e838d065205645f18ae70c7a002c5c0401581d2000e04c8089000e2b040208a7b019605645738003073e0f9c1f6801516062b6c10780d302d21b7c1ce8b04800729ec0078afb000e2b040208afd03f6000c2d88bb10b9e17fc05981bf0dd20522007c8d5001e2ad2029c46100f501261f38b03007b001c560804107da0422007c00715820104007805307ce0fb45818adb02d21ba45a985b7033a00f2007cb01001e00f617d8a7a801f0b4457e811f019a01040038ac1007a01ec2dc851f071a16c45d88319001e048c56d83e9160604c457e8041000e2b0401e80cd00f616c40328089160a082c57c821b0091048e02085a716a60e342f586cb15ce2c0c5998262823f0bec061405387ce2c0c08f839f00a62cc42088b01000e2b04020838f07da2b6c0bc83ad024600ea029c327073e0de45808ab5019a0e3c0918adb009a014a091c089000e2b0402080d302d21b7c1078014823f0f9c193800715822b9c08f837902b22ad208fc6a7166216bc268830882132c7456d40e98672036e0a1808480af2e1c0cc81da800f001c200812e80a70fb4061400780a6100c00380fe80a7014c00389aa80a7001c59f403b8cce2ad2003c3f71602001c1fc83fb00a5001e1fd8b0107be2bec00383cb00821cbc3628a7b00762e1c2d885b30b9e13e410182f105ea2bf400784a102260f9c39983ed160611645fd8ada800f0ca41978afd000e29ea029c3df15f603ac020836d06e20dbc55a895b14f60cbc4d6873080832c04090804100a60f8453d405380a6048402b848b0309015e020812113b605bc02b8adb0316048c31b8ac080a7048406d805700a6060a02bc04102420f840b78adb024229ec091812f1581014e06d847d00ae2bf41c680410242275c4ed818101d229ec06180cf021202a4051836500a60ebc57d817f0c7904264ed89d70242036c0c0825081d309445e040db808204841f08121030a05bc56d818b008229ec0918ac1045a2e1202bc04102420f84020812113ae276c53d80db00ae2b040528b85026603a416b837b073e09440b6885a81d3013c052812b06fd015e02b8a7a81b703a4560805782460fb456d404181b6015c56d804115f629ec0918ac101d30f7c07440db80822bec090833e80af2ad40b7812100ae036c560811f02c9015e55a805715820424320816480af010457d805716b501060908041064e0cbc0428a7a80832ad41b882e304f20a3c1068371019a058c0fc8bcb0081058e090820b15f2083453d805f06e2033431a83b10c72147c1498181041a03340448257160a086c2d2804902ce058c5818adb15ce11944ee42938242082c57c8a7b00be02240c2815f0b0e086c582428f812e0e0436842798242259a106c391160907f61f08ab482ff2f8c2ff416582b22b9a087c33707d60f94087414987d22b6a03cc297019100fe07a80ef0e59007e07787068003007c0fe801f1866149c1b281f9068e0bdc17d814902fe065c031820102ae07ac01f800103de0bcc0b28078803f149c2bd857104f208341a3801f00fd09e62bc84b3173a0e1a081c597020509be26b811284db03d440f4263884a0d6a12ac08d0c21094e52c879b03661fa2125c2d30fd508ce3228b6f168e066e221819a843b13b43f3403183860704018407d8ad201f44b54003800601ea10ac8bd118213dc45f421189a2136435341ff8e9a1dec0d987be83c714dc59341db87160d9c2e641d780320d4a019c98f006506fe57e8399160502d608d8109016a07720dbc49b03820d1a084c559021102fe29b84af017d017629b86270ae201720d8c0f7015502fe18383d905f202fa0d7c0f50f1d02c617680b08313153429a829304c50476147811d04c5061e0dd81b90e01042611c8ae481c315ac39140b186aa142428586690955027e05082fd167901a60e38068808b004c04f80e1016215ac27581090a7211440c3818916b206bc2a08044835f061c07081890212114429c8b59013e02c424884eb0ad62064171855f0d0e2dbc0708451076e1a041198045808a209a0c4c187016213ac2b58b750312150419a890e831302c40c38b7509d615ac05387b6830f0fd4084c22d016213ac2b5810916ea092c2a08233014e2bbc3ec4109810e04240c7826c821302c404f84eb0ad62dd43ef82c10f5502c604f80e1021202c4228853916b220bc1198a6108d60fec3a340b18ac61a1c5b7880101620b1a084cb750f4e29bc4d0409f845a027c30786870ad229743dd87b709d62e5a04fc0e1013e183c343853d0ad2042421c892d0dea13ac3dd41098f6a21d4517876c813f060449d844f013e0d5c12b40e181c2037c0d6898709d6268440a40e181be06b45c940df81be0384055885881c3037c055810901c20fd446889ad01de) (ReplayFast.packedGroup 6 0xa8437289cf04620102018c4d7000200340d684d909a202cc03a8231047200c418a89cf00862384460806111f1010e446823d0c12164c040821509ee0d6402188dc8103150c25e8495112101d600681c10962070c26c853702b602040f54001812a00340d68075000212cc25881c1038614dc4e7823102b6024404b8380812b135c0068075000212c40e081c3035a00f429b809500f2225204ac6e50b0a02cc544815b10d602ec11880d310ed01d626b822d001a1344026c1d504e6000c009888d0077200c0e88774801b00ec00084d909ae1344116803d0a6e01340068075012a126c19582fb001208fc5e481a9081e04d40a28a85053a004c086839510a1025600680a680eb00ec023c45115990036026803b000213641168537012202840068047036e0d1c24c8271012a02cc03a40958a4214bc29684c10236036203ac047068e1484297852d036e08b426c800d009a135c268803d07a2038c34d817d026d011e004803b06fa000423d400d89ae01341168013021a0a7426c80470076000426885370d3a082416d858306f609cc5868b0f03ee2c240068a7e809b002404a818f0606099a01dc03b09a208b401e8537001201e4059818b143204641e8804d068e14b4293852f0b0609ac229822901f227a456f810f01c20cea026c0b3143200243338ad48077135c116827309a2136434e80a5009a136401e80ab09ae1344052800300a601d417180b3007501d6001888d03a2203440b83ab00e9029626c84d1036e077c26b822d04e603f402380ab000622340798209014a2d3408181d1101a09b441141038ece06bc41140f3868e00f407e85270a6e0824079858281fb06dc05340f38166114a078c56d0c2503a6043803d03d9021e1488087012500fe12c83f5024203a43078687007e267a074c4a1022622b407988fa81c702cc20740e1955e1a6206ec98503b9036606380f90646254a069c0f5024e0902068c0d90a9d033e2b28170819b21e406680cf0226136c47f88fd0f260ff452a89fe819f136413788b0819b033408983f70195033626c88468197249c43140c3807a01e205ec595062502ce1fa822d03d902b60048104814711c41268b1080f301e414886cd0aa6028c0078032814f002456a40a389ae1b9204ec4b50b3e090c3ba81b30f7902660e48a22811f08b40e34089819208841d2407593522a1a039c0650e06135c39084db0e2e0fe4039406581121c8403287270e4a1c8c03a808d807a00ca044c0650e4e1c9430786870ad208cc38d80890e4a0194393853d0ad2029c03fc3f500650196392807f0e4201940464079831e069c03c408d930e0226275872280ff1c944e2808900fe1c2a044c0890e3a1c8c0708051006613bc0aa40898ada00f4019843300fe1c2c21584ef0e4501fe01e807b845a062a03ac07509da1c6403a84eb0e4230bc073870b0a7a11f403d85610e2901ee2ad827d0002044409d40758ad61b22039c71b05da110c07a81b904860344081860a80cb06e438140638cc606e40a9401f81e2007a030c2e90595017e07886f880bb00f442540538f2e2092019c03300a6136c440405380a61354019405390fa14fc019805d09b2014c43d405d8abe1a1c5b7805d1286219202ec3f70065015e2b28ac88067017c01983c9140a2192019c05710920174440876f00c221f429f855d0d1e177403181ad015600cc07b80eb14a21c7a031c05d1102018443e853f0aba1a1c5b7824307f60682030c4d100ad017e440805d89ae015e02b888100ba01cc41c405d80ae220443d804500ba08b43db405d94ba0a44441405789a6212443d876f10fa0fe4247886505da03d4068405383721dba028c4670a9e10040288467088e0ff4113405187fa0272021c2e901c500c625982e1006100f629b8043096601442278b3d0bce160c000803c80a3122c02e804308fa12cc26c808103ea13445138a1300a211ec102827e80a315c403f8ba918b207a40f78141039a055c0cb8a7506e2051c145808d019a018c4df404389ae1004021404989320d1a021cc35008618d4004853709b20214024404380860cfc15e8537009301bc245858280870adc15e853701fa08b42688347144e149c290849900c2078c0828b2d06be0d84054807501fe035405e897f11c101062ac8aba807b12cc1c38051014500ee3b283050f1d00de3d2874903761d7a00aca2b0f3a06cc3f54007830e001a007c9110ac60a0406e868e8017074400140078e1e06cc3844003800e2b040078a7b00be002c0018aff011e010458283971602033c1f383ed16062b6c01e80d302d217445e786ff083209542de820f15f22bdc15b822f03f208040bb8ab4801f03a4005c00b15fa000c57f800715820104580800f168629ec0618037019e014a007c00b08fa003c0968966801f2c040018aff15fa0e4c53d80c300062bfc0038ac1008200dc067805700f62bec2dc851f075e0d941b4803a8017002c0018aff15fa00542e8845f034610440078b0308362b9c0b68b8c801f2bf40018aff05920e4c56d800b00920c7c00a85d108be0d4424a81a316360c9c00780071582034c032808f13b22c1425c84df01022bac0218417032602240858ae68113000c57f817308be068c2088b8c802b000c57f8afd15b6002c0248b1b064e0b241c9800f000e2b040698065011e01043748b910d96)))) (q (q (ReplayFast.packedGroup 6 0x448440958002144a049c001086d023e00086f0811b000437d4089800220fa043c0010fa901fe000889880f7000435e407580021f92034c00111c1018e000885e809b00043de40438002200a020c00110d500ee00087a8806f00043ba403380021d5a016c0010ec900ae0008890804700040618022804b08ec01b400f8056006401680b48003003c01280330076013400084d90082249c3d984ef10d1010601f85630d1e17742ad83a901d629441fd8064807700340f34033801e158c3438033159610ba019c03b087e00ca01dc03d004b0094020803b001e018a012c03b00821bd40218024808310fc03f804080c7158c6138043044a092c2154041924e010c433403b8086249c0598866804b221427787b8801f010401d8553001e15bc012829900c6037c05681c680c70a5449d8088804b00cc00780b30ac6309c0078063000e03c4074800f004a0b7c228807880c7003c012844900f1013602684d900d2158c3438b6f00ea06b412180eb00c61a3c2cc803f07522a343b4407580c601a426c85630d0e11f42ad81b101c61dcc073874a80d3249c3b54063811a01363b8804380d2021c02681ad00862e4c429404d81be010e03180b30086158c343866f00ea15d403189870cc61ad4171804d007e1afc0de82e516de07e41e486d301da023a03ac14f0087158c3438b6f00c602cc021823310d101a60598062809b100c1fb85630d0e198c031855b00f6027c116827b009a1ad41718b6100d201bc03a407b80f6018a026cc2d009a267a034c2091679018e5ba84a11692024c25080690ac61a1c4cf874b00c60b8c07580f5129e1eca049c5630d2216845ba82ad0f59023e080862e810f158c343864516de066c221817a80f309fc03c4081951a00fa00fc01f022900160028138802300140084079800a2e7a03ac005164d01ce002822280cf00145924061800a27c202ec0050c4d0116002819e806f001429940278036007424f40138896001e009803d008a001c03088fc800f004c01b8045000e10343c94007804e06e40038037008a004c204840b034a23a4058803e800f0114013805d000d01862068037806e004c1ff8064808b032c1fa8012806f011401f83f700ce004c01b806080cf018402280cd007e249c077899707ee1e22030c045007e136c43b404580260fd4022405d807a004a022c1210136009c06581a511d2017c2ed814a806f249c01e88e4804f0ffc009c03700e6009c0098045007e1db407781b90fa62942022c4db004d00de2028027806621dc2b1868710ea249c073886301661ed2003c00711f9004e26b8870800f13ac47f4005800e1464002803707da2782002c005002614740138005002614dc12e8045011e26ea022c00500260a440d6822d00e900de28e8013000a009e15f82b70d2d001600982bf000e135401f8013004e146428b8a1f142e00142678a1105ba0cb448c4005802614dc00281c71376024c00a83e71436162415b8a0a8027004c002803680730794001403782ea14d413985370a72071c4dd825303fe00dc00782a3002a0a0c50540138a2e147429a80130442087c55d4013800a08ba003c0070a6e14d41a184dc800f017403080070a6a001429b81c7040e09ec12985170a3a1ddc1328012800f009429a8537000a071c115800704a600e2003c0050a6e071c1158007007321844dd4007800a017403080070a6e0054122805d008a019c001811d0071019e002822b10c100e6002853700d20a9c0f2803901820a7c0b5821703a617bc62a82888073079401c8219136a17cc5da862d0b6215f429b853509ba24c41938257063a0c6c1908a42808b00141158066800f14d429b81c70a7209dc48c89bb0006094c01b800703ca0114161878a80c314dc29a840309b90176439821f03c2018402e406790c22462030c3fd0806001429c8061001e01d419b806680eb14dc12e826107d226ec50f8a0b1436162400a406780ce115429c83c9032a00ca030c0050a6e14d41298207057e26ea02ec5370a6a137201fc03f00ba213201fc061007e1d9c26b8249109501862ba803f09ae212c3b386c3037219ac2cf8243051a1034072405d89a600fa028c3f907fe0f2201fc85100a2018402e82130ac61a1c21784eb007e1c5c1198409115501864288079007a014604083c9016601d44258081079221442b1868716de0a1c03083a901d60144121408190a2020403a82130ac61a1c5b7842f058a021c27787ae810f212c3e389270ece22ac0d986ad0751020603a800d109501d642882130ac61a1c61380750856093c2758233016622aa03ac07510a101e6425807597461d9a030c43f0f8501460d98766809b06e43b94041818600ea007c041004a15440268865001e20d2026c04107922812021c50d0ad6097a020c03b00820a642a88295052e014412d866516890106028823701be06b4020803d05be19e2020c025007a010409486d4808300ec2a882950532099a01dc025002500c62478495120900961168086801b0004116803d001a01e4009400d800200f411684d109ae003403c888d03aa09cc01d80028003135c116800d09a2013401e822d09ae000400684b10382070c0d684d1004a00c41a28041111a293c448889510be087427680bc808306b429b85630d0e2dbc11e8231031a03141984025804a00a405b80b901ba) (q (ReplayFast.packedGroup 5 0x156405f400f877e02cc2ac806100360074015856b00ca012400783dd07ee020c01f400f80c20efc0598559003600741a38497015e07c41a080fb08f60aec007401d8ce2071407d80450af20d0200dc06109b20184183801d00ca02cc1df80090136006c0238bc1009e00fc1a0401b8166006c004809b003a01941df8a4b0096171c01fc451000e005c015802301de016c012802b007e29b202dc03309de0272023c307002e011c04a808500b601b6075809c80c700ac54884f7013d01861fc806308a202cc038800107ee02cc003856d08a21134218845b0b32018403a8081010d0186003856d086210ac5b283fb00c20192031c3f90012026c00b80b300020efc2e1804c80c303bc46b404181ea010201fc34900c500ee20083f507fe0282018c017130100a6196803e804f0cbc01f402580ee00fa011c41106c1001e2248006804315c4003401981fe01f200bc01707ea029200bc4430081002600c8009002e0a4403c40178012030c218801709b602da00bc017034e008c0c782970041008e012803f0b0215bc0138007005204442eb829103b2252414082910012030c00b85d7004500a601280270bae114c00b80c3000e15b401f843107f202ac000814d00c5008e05580010062008c05840278aa6028a012c235002e1a9c0c780c30aa60d3c50a8377003a00fc26e84050106033a004c019001a00240d386d5039500660148549002e15bc26d818f000a00641f18362800b00141924019805215240368027002e136c01f84d70ade15940b880830036006401240278052136c01d854909ae005c2b7807303ae0c3c00d823b004e0182036c405005100ee1fc8028804b009c012403781fe007c5624029802e00a40b086528053005c0558029045a09cc001803b006d010e275802a807707440214029806e15440268043002e02ac2a38a6b0c06181c5b382810749002e0d9800b0075005e26a8235031e005c26884d3000201b42eb8093127e001c2b6803f05020344133825700e2029c5a882eb00fd005e01f806d0bae005c01480971226001c26984d1011a00ac0478001061a0eac3ff406d927e088404880d10a9e175c2b784d300da002408883c909a2000436a80c907420e0406b802a80db24fc04880b9055e2acc11a806c8173134c2eb856f02220f2426880b78002029c4fe802a8123024449f854f04420a1205ac3ab007d01fe154807e816312842b683c90856247432382ed10ca000409f8bad106902b601f827707b605c2000c001110d00c60008030813b000404e40538002014a055c0011119029e0008252814b00040da4071800201c2050c00101a9027e00088948137) (ReplayFast.packedGroup 4 0x49406d82b116aa00d4083800703120012007c0010012135c116800b0006007c07f81c7157e00544b68019001e2644381805f0cb2000c00f87950d42004c0ae83d2802f134c000400f87fe0002006c00100061014373400b880a0002003ca6700522b1a000c00300820024003822d0136002c1e480010139002e0048007007600f411680a70136000401840078112002404d801714d2000600380430001001e006804d09de00aa001c0b30006071c1fd83f9001e09dc1fc81f3045a000c032800700020fdc00780a7010a29e40128027005a0264019400787f60fe4007827703e62bcc11683f9014e000e1fd800f07f20fdc1fa800315e209dc037818b07b60172001c3f707f2002c00783bf07f60d0400d800f07f2002c1fa83a9001a13441fd83bf068200742bc827700120f9c1f5821100ce000c029800704ee01942e4897b011602a422b827500d1007600583bf06820fec1fb83f9001e0fb400dc9670159002e1fd800b00aa003459d400b87f2002c00680950012026c00b806c80170fe426880ab0012005c1ee80eb07ee003c18080f70656019413b800d0056026c03581df00b600940058a78801f018426b83fb00c2019400782ff06020be457883f5003a006c010802303d5007600484d1011a023c03d80ab016a0094031401b80c2))) (q (ReplayFast.packedGroup 2 0x340178116800b000426d800501ea0004005800301fe001e02b80010006002c07f8017010a299c4b6854b004e001c56283e50c3e01640638abf002200e2007c027000e187c01b40058002003c26d8004801f014400040058002002c381805f0bb6003c1ff80010006002c07f801f159225b438180170a96) (q (ReplayFast.packedGroup 1 0x1c0128b5500ae000c00580ff002e02140078a66800f000426d80050016000c07f80070e05001600084d70006002c00280ef003e002401d83c90032) (ReplayFast.packedGroup 0 0x84050002091c000856500020014005800301fe0ffc26d808514ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21480 : (runProg 6 (evenMask 217) (s21480,get4 s21480 0) p21480).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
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
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h29 h30 h64 h78 h80 h84 h88 h90 h93 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u88 (R u80 (R u71 Z368 71) 80) 88)
  have u24 := (R u88 Z1182 88)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u88 Z2911 88) 116) 120)
  have u118 := (R u120 (R u116 (R u88 Z2917 88) 116) 120)
  have u128 := (R u120 (R u116 (R u88 Z2922 88) 116) 120)
  have u104 := (R u120 (R u116 (R u88 Z2923 88) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s21480 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5427 u29 29) u93 93) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1105 88),(R Z6474 u104 104),(R u88 Z1105 88),(R u88 Z1105 88)⟩,(R u108 (R u107 Z2275 107) 108),Z3525⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z5570 u29 29) u93 93),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1553,(R Z6840 u28 28),Z1553,Z1553⟩,(R (R (R Z2477 u16 16) u44 44) u64 64),Z3835⟩,⟨⟨(R Z490 u90 90),(R Z5834 u117 117),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1755,(R (R Z7592 u28 28) u104 104),Z1755,Z1755⟩,(R u57 Z2938 57),(R Z4751 u84 84)⟩,⟨⟨(R u80 Z794 80),Z6188,(R u80 Z794 80),(R u80 Z794 80)⟩,(R (R Z1973 u104 104) u118 118),(R u126 Z3209 126),(R Z5138 u84 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z5483,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R u71 Z1163 71) 88),(R (R Z6568 u28 28) u119 119),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,Z2323,Z3633⟩,⟨⟨Z292,(R Z5628 u117 117),Z292,Z292⟩,⟨(R Z1603 u93 93),Z6893,(R Z1603 u93 93),(R Z1603 u93 93)⟩,Z2560,Z3878⟩,⟨⟨Z546,Z6000,Z546,Z546⟩,(R u107 Z1796 107),(R u121 Z2955 121),(R (R Z4820 u29 29) u93 93)⟩,⟨⟨(R u65 Z847 65),Z6244,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u71 Z2018 71),Z3322,Z5212⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5520 u29 29) u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z6632,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,(R u62 Z2365 62),Z3703⟩,⟨⟨(R u71 Z329 71),Z5707,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1659,(R Z7097 u28 28),Z1659,Z1659⟩,(R u116 Z2642 116),Z4211⟩,⟨⟨(R u80 Z589 80),Z6050,(R u80 Z589 80),(R u80 Z589 80)⟩,(R u116 Z1860 116),(R u57 Z3022 57),Z4887⟩,⟨⟨Z897,Z6370,Z897,Z897⟩,(R u121 Z2115 121),Z3380,Z5247⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5541 u29 29) u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1384,(R Z6708 u119 119),Z1384,Z1384⟩,(R Z2427 u43 43),Z3775⟩,⟨⟨(R u65 Z427 65),Z5752,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1706,(R (R Z7252 u28 28) u104 104),Z1706,Z1706⟩,Z2723,(R (R (R Z4408 u29 29) u93 93) u117 117)⟩,⟨⟨(R u7 Z716 7),Z6104,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1922 u117 117),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z5097 u84 84)⟩,⟨⟨(R Z968 u84 84),Z6424,(R Z968 u84 84),(R Z968 u84 84)⟩,Z2187,Z3443,Z5292⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5439 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u88 Z1116 88),(R Z6492 u119 119),(R u88 Z1116 88),(R u88 Z1116 88)⟩,(R u108 Z2281 108),Z3568⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5576 u29 29) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1574 u29 29),(R Z6845 u28 28),(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R u108 (R u80 Z2487 80) 108),Z3860⟩,⟨⟨Z514,(R Z5871 u117 117),Z514,Z514⟩,⟨Z1759,(R Z7733 u28 28),Z1759,Z1759⟩,(R u57 Z2942 57),(R Z4762 u84 84)⟩,⟨⟨(R u80 (R Z809 u72 72) 80),Z6202,(R u80 (R Z809 u72 72) 80),(R u80 (R Z809 u72 72) 80)⟩,Z1977,Z3231,(R Z5149 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5498,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u120 (R u88 Z1212 88) 120),(R Z6584 u104 104),(R u120 (R u88 Z1212 88) 120),(R u120 (R u88 Z1212 88) 120)⟩,Z2344,Z3647⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z5659 u117 117),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z6898,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,(R (R Z2584 u52 52) u58 58),Z3882⟩,⟨⟨(R u80 Z573 80),(R Z6010 u104 104),(R u80 Z573 80),(R u80 Z573 80)⟩,Z1819,(R u121 Z2959 121),Z4828⟩,⟨⟨(R u65 Z854 65),Z6260,(R u65 Z854 65),(R u65 Z854 65)⟩,Z2035,Z3328,Z5220⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5525 u29 29) u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1353,(R Z6650 u119 119),Z1353,Z1353⟩,(R u126 Z2380 126),Z3713⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R Z5713 u117 117),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R u1 Z1672 1),(R (R Z7132 u28 28) u104 104),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u116 Z2649 116),Z4342⟩,⟨⟨(R u14 Z606 14),Z6068,(R u14 Z606 14),(R u14 Z606 14)⟩,Z1879,(R u121 Z3045 121),(R Z5058 u84 84)⟩,⟨⟨(R Z913 u84 84),Z6380,(R Z913 u84 84),(R Z913 u84 84)⟩,(R u121 Z2126 121),Z3386,Z5258⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5547 u29 29) u93 93) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1391,Z6740,Z1391,Z1391⟩,(R u107 Z2433 107),Z3782⟩,⟨⟨Z436,Z5766,Z436,Z436⟩,⟨Z1723,(R (R Z7357 u28 28) u104 104),Z1723,Z1723⟩,Z2744,Z4442⟩,⟨⟨(R u7 Z723 7),(R Z6130 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1928,(R u62 (R u57 Z3125 57) 62),(R (R (R Z5104 u29 29) u84 84) u93 93)⟩,⟨⟨Z1023,(R Z6432 u104 104),Z1023,Z1023⟩,(R u108 (R u107 Z2222 107) 108),Z3489,Z5301⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5457,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1141 7),(R Z6542 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2295,Z3610⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5582 u29 29) u93 93) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1586,(R (R Z6877 u104 104) u119 119),Z1586,Z1586⟩,(R u57 Z2512 57),Z3864⟩,⟨⟨(R Z519 u43 43),Z5968,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1763,(R Z7741 u28 28),Z1763,Z1763⟩,(R u57 Z2946 57),(R (R Z4799 u29 29) u93 93)⟩,⟨⟨(R u1 Z817 1),Z6212,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u7 Z1987 7),Z3256,(R (R Z5168 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5509 u29 29) u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1235,Z6602,Z1235,Z1235⟩,Z2348,Z3665⟩,⟨⟨(R u7 Z314 7),Z5685,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u80 Z1635 80),Z6953,(R u80 Z1635 80),(R u80 Z1635 80)⟩,(R u116 Z2590 116),Z3931⟩,⟨⟨(R u108 (R u80 Z579 80) 108),(R Z6028 u119 119),(R u108 (R u80 Z579 80) 108),(R u108 (R u80 Z579 80) 108)⟩,(R u108 Z1846 108),(R u121 Z2963 121),Z4847⟩,⟨⟨(R u26 Z873 26),(R Z6276 u104 104),(R u26 Z873 26),(R u26 Z873 26)⟩,(R Z2053 u56 56),Z3351,(R (R Z5224 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5530 u29 29) u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1361,Z6664,Z1361,Z1361⟩,(R u126 Z2391 126),Z3750⟩,⟨⟨Z387,Z5732,Z387,Z387⟩,⟨(R u65 Z1692 65),Z7146,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u120 (R u116 Z2693 116) 120),(R (R Z4380 u29 29) u93 93)⟩,⟨⟨(R Z647 u78 78),Z6078,(R Z647 u78 78),(R Z647 u78 78)⟩,Z1894,(R u121 (R u107 Z3056 107) 121),(R Z5066 u84 84)⟩,⟨⟨Z926,(R Z6398 u119 119),Z926,Z926⟩,(R (R Z2157 u44 44) u58 58),Z3424,Z5263⟩⟩,⟨⟨⟨Z158,(R (R Z5560 u29 29) u93 93),Z158,Z158⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z6754 u28 28),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,(R u107 Z2439 107),Z3806⟩,⟨⟨(R u14 Z453 14),Z5778,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1734,(R Z7525 u28 28),Z1734,Z1734⟩,(R u62 Z2789 62),Z4548⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z6144,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,Z1937,(R u126 (R u121 Z3156 121) 126),(R (R (R Z5109 u29 29) u84 84) u93 93)⟩,⟨⟨(R Z1049 u29 29),(R Z6448 u119 119),(R Z1049 u29 29),(R Z1049 u29 29)⟩,(R u107 Z2233 107),Z3505,(R (R Z5418 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5463,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1148 7),(R (R Z6552 u28 28) u104 104),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2308,Z3616⟩,⟨⟨Z247,Z5606,Z247,Z247⟩,⟨Z1598,Z6888,Z1598,Z1598⟩,(R u121 Z2541 121),Z3874⟩,⟨⟨(R u107 Z529 107),(R Z5990 u28 28),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R Z1787 u43 43),(R Z7751 u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u121 Z2951 121),(R (R Z4815 u29 29) u93 93)⟩,⟨⟨(R u1 Z830 1),(R Z6230 u119 119),(R u1 Z830 1),(R u1 Z830 1)⟩,(R u7 Z1995 7),Z3317,(R (R Z5179 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5514 u29 29) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 Z1277 121),(R Z6612 u104 104),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u62 (R u14 Z2358 14) 62),Z3689⟩,⟨⟨(R u71 Z325 71),(R Z5694 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u88 Z1643 88),(R Z6995 u28 28),(R u88 Z1643 88),(R u88 Z1643 88)⟩,Z2630,(R Z4168 u84 84)⟩,⟨⟨(R u80 Z584 80),Z6036,(R u80 Z584 80),(R u80 Z584 80)⟩,(R u108 Z1853 108),(R u126 (R u121 Z2997 121) 126),Z4863⟩,⟨⟨(R u26 Z879 26),Z6354,(R u26 Z879 26),(R u26 Z879 26)⟩,(R u57 Z2089 57),Z3359,(R (R Z5229 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5536 u29 29) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1372,(R Z6680 u104 104),Z1372,Z1372⟩,Z2411,Z3759⟩,⟨⟨(R u1 Z398 1),Z5741,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1700 65),(R Z7205 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u120 (R u116 Z2704 116) 120),(R (R Z4396 u29 29) u93 93)⟩,⟨⟨(R u14 Z657 14),Z6090,(R u14 Z657 14),(R u14 Z657 14)⟩,Z1902,(R u121 (R u107 Z3060 107) 121),(R Z5072 u84 84)⟩,⟨⟨Z943,(R Z6411 u28 28),Z943,Z943⟩,(R u108 Z2164 108),Z3430,Z5270⟩⟩,⟨⟨⟨Z162,(R (R Z5565 u29 29) u93 93),Z162,Z162⟩,⟨(R Z1445 u84 84),(R Z6796 u28 28),(R Z1445 u84 84),(R Z1445 u84 84)⟩,(R u107 Z2446 107),Z3824⟩,⟨⟨Z481,Z5788,Z481,Z481⟩,⟨Z1746,(R Z7588 u28 28),Z1746,Z1746⟩,Z2842,Z4666⟩,⟨⟨(R u71 Z746 71),Z6178,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1957,(R u126 Z3198 126),(R Z5119 u84 84)⟩,⟨⟨Z1076,Z6462,Z1076,Z1076⟩,(R u108 (R u107 Z2271 107) 108),Z3519,(R (R Z5423 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5429 u29 29) u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1108,(R Z6476 u104 104),Z1108,Z1108⟩,(R u108 (R u107 Z2277 107) 108),Z3563⟩,⟨⟨(R Z191 u84 84),(R (R Z5571 u29 29) u93 93),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1560,(R Z6841 u28 28),Z1560,Z1560⟩,(R (R (R Z2480 u16 16) u44 44) u64 64),Z3854⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z5845,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1756,(R Z7594 u28 28),Z1756,Z1756⟩,(R u57 Z2939 57),(R (R (R Z4754 u29 29) u84 84) u93 93)⟩,⟨⟨(R u80 (R (R Z805 u72 72) u78 78) 80),(R Z6194 u28 28),(R u80 (R (R Z805 u72 72) u78 78) 80),(R u80 (R (R Z805 u72 72) u78 78) 80)⟩,(R (R Z1974 u104 104) u118 118),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z5141 u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5487,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1167 71),Z6572,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2334,Z3642⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z5636,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1604,Z6894,Z1604,Z1604⟩,Z2579,Z3879⟩,⟨⟨Z548,Z6002,Z548,Z548⟩,(R u107 Z1808 107),(R u121 Z2956 121),(R (R (R Z4822 u29 29) u93 93) u117 117)⟩,⟨⟨(R u65 Z849 65),Z6248,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u71 Z2021 71),Z3323,Z5215⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5521 u29 29) u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z6634 u104 104),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,(R u62 (R u14 Z2367 14) 62),Z3707⟩,⟨⟨(R u71 Z330 71),Z5709,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u1 Z1663 1),(R Z7128 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u116 Z2643 116),(R (R Z4313 u29 29) u93 93)⟩,⟨⟨(R u108 (R u80 Z590 80) 108),Z6052,(R u108 (R u80 Z590 80) 108),(R u108 (R u80 Z590 80) 108)⟩,(R u116 (R u108 Z1864 108) 116),(R u57 Z3029 57),(R Z4890 u117 117)⟩,⟨⟨Z909,Z6374,Z909,Z909⟩,(R u121 (R u107 Z2121 107) 121),Z3382,Z5251⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5543 u29 29) u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1388,Z6713,Z1388,Z1388⟩,(R u107 Z2428 107),Z3776⟩,⟨⟨(R u65 Z428 65),Z5761,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1712,(R Z7254 u28 28),Z1712,Z1712⟩,Z2732,(R (R Z4415 u29 29) u93 93)⟩,⟨⟨(R u7 Z719 7),Z6108,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1923 u117 117),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z5098 u84 84) u117 117)⟩,⟨⟨Z969,Z6426,Z969,Z969⟩,(R u108 (R u107 Z2216 107) 108),Z3446,(R Z5294 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5448,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1119,(R Z6534 u28 28),Z1119,Z1119⟩,(R u108 Z2286 108),Z3569⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5577 u29 29) u93 93) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1577 u29 29),(R (R Z6847 u28 28) u119 119),(R Z1577 u29 29),(R Z1577 u29 29)⟩,(R u108 (R u80 Z2493 80) 108),Z3861⟩,⟨⟨(R Z515 u43 43),Z5956,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1760,(R Z7734 u28 28),Z1760,Z1760⟩,(R u57 Z2943 57),(R (R Z4770 u29 29) u93 93)⟩,⟨⟨(R u80 (R (R Z810 u72 72) u78 78) 80),Z6204,(R u80 (R (R Z810 u72 72) u78 78) 80),(R u80 (R (R Z810 u72 72) u78 78) 80)⟩,(R u7 Z1981 7),(R Z3232 u64 64),(R Z5151 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5499 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u120 (R u88 Z1217 88) 120),Z6592,(R u120 (R u88 Z1217 88) 120),(R u120 (R u88 Z1217 88) 120)⟩,Z2345,Z3649⟩,⟨⟨(R u7 Z302 7),(R Z5668 u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z6900 u119 119),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,(R Z2585 u58 58),Z3885⟩,⟨⟨(R u108 Z576 108),(R Z6012 u104 104),(R u108 Z576 108),(R u108 Z576 108)⟩,Z1822,(R u121 Z2960 121),Z4837⟩,⟨⟨(R u65 Z856 65),Z6264,(R u65 Z856 65),(R u65 Z856 65)⟩,Z2041,Z3333,Z5221⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5526 u29 29) u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1358,(R Z6652 u119 119),Z1358,Z1358⟩,(R u126 Z2382 126),Z3715⟩,⟨⟨(R u7 Z335 7),Z5716,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u1 Z1674 1),(R Z7134 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2655,Z4367⟩,⟨⟨Z612,Z6070,Z612,Z612⟩,Z1885,(R u121 (R u107 Z3047 107) 121),(R (R (R Z5059 u29 29) u84 84) u93 93)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z6382 u104 104),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z2136,Z3388,Z5260⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5549 u29 29) u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1392,Z6741,Z1392,Z1392⟩,Z2435,Z3783⟩,⟨⟨Z440,Z5772,Z440,Z440⟩,⟨Z1724,(R Z7491 u28 28),Z1724,Z1724⟩,(R u62 Z2777 62),(R Z4500 u117 117)⟩,⟨⟨(R u7 Z725 7),(R Z6131 u28 28),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1931,(R u62 (R u57 Z3129 57) 62),(R (R (R Z5105 u29 29) u84 84) u93 93)⟩,⟨⟨(R Z1044 u29 29),Z6438,(R Z1044 u29 29),(R Z1044 u29 29)⟩,(R u108 (R u107 Z2223 107) 108),Z3498,Z5302⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5459,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1143 7),(R Z6544 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2299,Z3611⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5583 u29 29) u93 93) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1588,Z6884,Z1588,Z1588⟩,(R u57 Z2515 57),Z3866⟩,⟨⟨Z520,Z5976,Z520,Z520⟩,⟨Z1764,(R Z7742 u28 28),Z1764,Z1764⟩,(R u57 Z2947 57),Z4803⟩,⟨⟨(R u1 Z819 1),(R Z6214 u104 104),(R u1 Z819 1),(R u1 Z819 1)⟩,(R u7 Z1990 7),(R (R Z3258 u119 119) u128 128),(R Z5170 u84 84)⟩⟩,⟨⟨⟨Z35,(R (R Z5510 u29 29) u93 93),Z35,Z35⟩,⟨(R u57 (R u26 Z1239 26) 57),Z6604,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,(R u62 Z2351 62),Z3668⟩,⟨⟨(R u7 Z315 7),Z5686,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u88 Z1637 88),Z6956,(R u88 Z1637 88),(R u88 Z1637 88)⟩,(R u116 Z2602 116),Z4010⟩,⟨⟨Z580,Z6030,Z580,Z580⟩,(R u116 Z1847 116),(R u121 Z2964 121),Z4848⟩,⟨⟨(R u26 Z875 26),Z6284,(R u26 Z875 26),(R u26 Z875 26)⟩,(R Z2054 u56 56),Z3352,(R (R Z5225 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5532 u29 29) u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1363 u28 28),(R Z6670 u119 119),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R Z2396 u78 78),Z3754⟩,⟨⟨(R u1 Z389 1),(R Z5734 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1694 65),(R Z7147 u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u120 (R u116 Z2697 116) 120),(R (R Z4381 u29 29) u93 93)⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z6080,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,Z1895,(R u121 Z3057 121),(R Z5067 u84 84)⟩,⟨⟨Z938,(R Z6400 u119 119),Z938,Z938⟩,(R (R Z2159 u44 44) u58 58),Z3425,(R Z5264 u117 117)⟩⟩,⟨⟨⟨Z159,(R (R Z5561 u29 29) u93 93),Z159,Z159⟩,⟨(R (R Z1442 u84 84) u90 90),Z6756,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u107 Z2440 107),Z3818⟩,⟨⟨(R u26 Z456 26),Z5781,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1735,(R (R Z7526 u28 28) u104 104),Z1735,Z1735⟩,(R u62 Z2790 62),Z4650⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z6148,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,Z1940,(R u62 Z3181 62),(R (R (R (R Z5111 u29 29) u84 84) u93 93) u117 117)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R Z6454 u28 28),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,(R u107 Z2241 107),Z3506,(R (R Z5419 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5468,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1149 7),(R Z6558 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2310,Z3619⟩,⟨⟨Z259,(R Z5613 u117 117),Z259,Z259⟩,⟨(R Z1600 u93 93),Z6889,(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u121 Z2542 121),Z3875⟩,⟨⟨(R u107 Z535 107),(R Z5992 u28 28),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1788,(R (R Z7754 u28 28) u104 104),Z1788,Z1788⟩,(R u121 Z2952 121),(R (R Z4816 u29 29) u93 93)⟩,⟨⟨(R u65 Z840 65),(R Z6232 u119 119),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u7 Z1996 7),Z3318,(R Z5181 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5516 u29 29) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1282 u90 90) u93 93),Z6618,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,(R u62 Z2360 62),Z3690⟩,⟨⟨(R u71 Z326 71),Z5696,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u80 Z1644 80),(R (R Z6996 u28 28) u104 104),(R u80 Z1644 80),(R u80 Z1644 80)⟩,Z2632,(R (R Z4176 u84 84) u117 117)⟩,⟨⟨(R u108 (R u80 Z585 80) 108),Z6040,(R u108 (R u80 Z585 80) 108),(R u108 (R u80 Z585 80) 108)⟩,(R u116 Z1854 116),Z3018,(R Z4864 u117 117)⟩,⟨⟨(R u26 Z882 26),(R Z6362 u28 28),(R u26 Z882 26),(R u26 Z882 26)⟩,(R u57 Z2093 57),Z3372,(R (R (R Z5231 u29 29) u93 93) u117 117)⟩⟩,⟨⟨⟨Z87,(R (R Z5537 u29 29) u93 93),Z87,Z87⟩,⟨Z1373,(R (R Z6686 u104 104) u119 119),Z1373,Z1373⟩,Z2415,Z3760⟩,⟨⟨(R u65 Z415 65),Z5742,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1701 65),(R Z7217 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u120 (R u116 Z2709 116) 120),(R (R Z4400 u29 29) u93 93)⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),Z6092,(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,Z1919,Z3071,(R (R (R Z5088 u29 29) u84 84) u93 93)⟩,⟨⟨(R Z964 u84 84),(R Z6412 u28 28),(R Z964 u84 84),(R Z964 u84 84)⟩,(R u108 Z2173 108),Z3433,Z5271⟩⟩,⟨⟨⟨Z163,(R (R Z5566 u29 29) u93 93),Z163,Z163⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z6808 u28 28),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,Z2451,Z3825⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z5821,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1749,(R Z7589 u28 28),Z1749,Z1749⟩,(R Z2848 u56 56),Z4668⟩,⟨⟨(R u71 Z748 71),Z6180,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1959,(R u126 Z3199 126),(R Z5121 u84 84)⟩,⟨⟨Z1082,Z6464,Z1082,Z1082⟩,(R u108 (R u107 Z2272 107) 108),Z3521,(R (R Z5424 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5430 u29 29) u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u88 Z1113 88),Z6484,(R u88 Z1113 88),(R u88 Z1113 88)⟩,(R u108 (R u107 Z2278 107) 108),Z3564⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R (R (R Z5573 u29 29) u93 93) u117 117),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1562,(R Z6842 u28 28),Z1562,Z1562⟩,(R u108 Z2481 108),Z3858⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z5858 u117 117),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1757,(R (R Z7596 u28 28) u119 119),Z1757,Z1757⟩,(R u57 Z2940 57),(R Z4757 u84 84)⟩,⟨⟨(R u80 (R (R Z806 u72 72) u78 78) 80),(R Z6196 u28 28),(R u80 (R (R Z806 u72 72) u78 78) 80),(R u80 (R (R Z806 u72 72) u78 78) 80)⟩,(R Z1975 u118 118),Z3211,(R Z5142 u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5492,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1169 71),Z6576,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2336,Z3644⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z5656,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R Z1605 u93 93),Z6895,(R Z1605 u93 93),(R Z1605 u93 93)⟩,(R (R Z2581 u52 52) u58 58),Z3880⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z6004,(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,Z1814,(R u121 Z2957 121),(R (R Z4824 u29 29) u93 93)⟩,⟨⟨(R u65 Z851 65),(R Z6254 u28 28),(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R Z2024 u104 104) u119 119),Z3325,Z5216⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5522 u29 29) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1341,(R Z6636 u104 104),Z1341,Z1341⟩,(R u62 (R u14 Z2368 14) 62),Z3708⟩,⟨⟨(R u71 Z331 71),Z5710,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u1 Z1666 1),(R Z7129 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u116 Z2647 116),(R (R Z4316 u29 29) u93 93)⟩,⟨⟨(R u108 (R u80 Z591 80) 108),Z6056,(R u108 (R u80 Z591 80) 108),(R u108 (R u80 Z591 80) 108)⟩,Z1871,(R u57 Z3031 57),Z4896⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6376,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u121 (R u107 Z2123 107) 121),Z3384,Z5252⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5544 u29 29) u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1389,(R Z6721 u28 28),Z1389,Z1389⟩,Z2429,Z3778⟩,⟨⟨(R u65 Z430 65),Z5762,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1715,(R Z7310 u28 28),Z1715,Z1715⟩,Z2735,(R (R Z4416 u29 29) u93 93)⟩,⟨⟨(R u7 Z720 7),Z6114,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1924,(R u116 (R u108 Z3117 108) 116),(R Z5100 u84 84)⟩,⟨⟨Z973,Z6428,Z973,Z973⟩,(R u108 (R u107 Z2217 107) 108),Z3452,Z5296⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5452,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1127 u118 118),(R Z6536 u28 28),(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R u108 Z2287 108),Z3570⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5579 u29 29) u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1579 u29 29),Z6860,(R Z1579 u29 29),(R Z1579 u29 29)⟩,Z2507,Z3862⟩,⟨⟨(R Z517 u43 43),Z5962,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1761,(R Z7735 u28 28),Z1761,Z1761⟩,(R u57 Z2944 57),Z4774⟩,⟨⟨Z811,Z6206,Z811,Z811⟩,(R u7 Z1984 7),(R Z3233 u64 64),(R (R Z5153 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5502,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u120 (R u88 Z1223 88) 120),(R Z6598 u119 119),(R u120 (R u88 Z1223 88) 120),(R u120 (R u88 Z1223 88) 120)⟩,Z2346,Z3651⟩,⟨⟨(R u7 Z304 7),Z5671,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64),Z6918,(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64),(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64)⟩,(R (R Z2586 u52 52) u58 58),Z3915⟩,⟨⟨(R u80 Z577 80),Z6020,(R u80 Z577 80),(R u80 Z577 80)⟩,Z1825,(R u121 Z2961 121),Z4839⟩,⟨⟨Z864,Z6268,Z864,Z864⟩,Z2048,Z3337,(R (R Z5222 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5527 u29 29) u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1359,(R Z6654 u104 104),Z1359,Z1359⟩,(R u126 Z2386 126),Z3733⟩,⟨⟨(R u7 Z338 7),Z5730,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u1 Z1675 1),(R (R Z7136 u28 28) u119 119),(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2659,(R (R Z4372 u29 29) u93 93)⟩,⟨⟨(R Z625 u29 29),Z6074,(R Z625 u29 29),(R Z625 u29 29)⟩,Z1888,(R u121 Z3048 121),(R Z5060 u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6390,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2141,Z3390,Z5261⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5550 u29 29) u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1393,Z6742,Z1393,Z1393⟩,Z2437,Z3789⟩,⟨⟨(R u26 (R u14 Z446 14) 26),Z5773,(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨Z1726,(R Z7522 u28 28),Z1726,Z1726⟩,(R u62 Z2780 62),Z4506⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z6132 u28 28),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,Z1935,(R u62 (R u57 Z3130 57) 62),(R (R (R Z5107 u29 29) u84 84) u93 93)⟩,⟨⟨Z1046,Z6440,Z1046,Z1046⟩,(R u108 (R u107 Z2224 107) 108),Z3501,(R Z5308 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5460 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1145 7),(R Z6548 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2300,Z3613⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5586 u29 29) u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1589,Z6885,Z1589,Z1589⟩,(R u57 Z2518 57),Z3868⟩,⟨⟨Z522,Z5980,Z522,Z522⟩,⟨Z1765,(R (R Z7743 u28 28) u104 104),Z1765,Z1765⟩,(R (R u57 Z2948 57) u58 58),(R (R Z4813 u29 29) u93 93)⟩,⟨⟨(R u1 Z823 1),(R Z6216 u104 104),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u7 Z1992 7),(R (R Z3259 u119 119) u128 128),(R Z5172 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5511 u29 29) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z6606,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,(R u62 Z2354 62),Z3670⟩,⟨⟨(R u7 Z317 7),Z5687,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u80 Z1638 80),(R Z6961 u28 28),(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R Z2611 u118 118),(R (R (R Z4136 u29 29) u84 84) u93 93)⟩,⟨⟨(R u108 Z581 108),Z6031,(R u108 Z581 108),(R u108 Z581 108)⟩,Z1848,(R u126 (R u121 Z2992 121) 126),Z4860⟩,⟨⟨Z877,(R Z6292 u119 119),Z877,Z877⟩,(R Z2055 u56 56),Z3353,(R (R Z5227 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5534 u29 29) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1365 u28 28),(R Z6672 u119 119),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2401,Z3756⟩,⟨⟨(R u1 Z392 1),Z5736,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1695 65),(R Z7153 u104 104),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u120 (R u116 Z2698 116) 120),(R (R Z4384 u29 29) u93 93)⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z6082 u104 104),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,Z1897,(R u121 (R u107 Z3058 107) 121),(R (R Z5069 u84 84) u117 117)⟩,⟨⟨Z940,Z6404,Z940,Z940⟩,(R Z2161 u58 58),Z3427,Z5266⟩⟩,⟨⟨⟨Z160,(R (R (R Z5562 u29 29) u93 93) u117 117),Z160,Z160⟩,⟨(R Z1443 u90 90),(R Z6769 u28 28),(R Z1443 u90 90),(R Z1443 u90 90)⟩,Z2441,Z3820⟩,⟨⟨(R u26 (R u14 Z459 14) 26),(R Z5784 u117 117),(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨Z1738,(R (R Z7530 u28 28) u119 119),Z1738,Z1738⟩,(R u62 Z2792 62),Z4654⟩,⟨⟨(R u71 Z742 71),(R Z6168 u119 119),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1950,(R u62 Z3191 62),(R (R (R Z5113 u29 29) u84 84) u93 93)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z6456 u28 28),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,(R u108 (R u107 Z2269 107) 108),Z3512,(R (R Z5420 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5469 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R u71 Z1158 71) 88),(R Z6560 u28 28),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,Z2313,Z3620⟩,⟨⟨(R u14 Z267 14),Z5616,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1601 u93 93),(R Z6891 u28 28),(R Z1601 u93 93),(R Z1601 u93 93)⟩,(R u121 Z2548 121),Z3876⟩,⟨⟨(R u107 Z538 107),Z5996,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1790 u43 43),(R Z7803 u104 104),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u121 Z2953 121),(R (R Z4818 u29 29) u93 93)⟩,⟨⟨(R u65 Z843 65),Z6238,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u7 Z1997 7),Z3319,(R Z5182 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5517 u29 29) u93 93) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z6626 u119 119),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,(R u62 Z2362 62),Z3691⟩,⟨⟨(R u71 Z327 71),Z5700,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u88 (R u80 Z1646 80) 88),(R Z7043 u28 28),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,(R Z2634 u52 52),(R Z4184 u84 84)⟩,⟨⟨(R u108 Z587 108),Z6046,(R u108 Z587 108),(R u108 Z587 108)⟩,(R u116 (R u108 Z1858 108) 116),(R u57 Z3019 57),Z4866⟩,⟨⟨(R u26 Z884 26),Z6366,(R u26 Z884 26),(R u26 Z884 26)⟩,(R Z2105 u43 43),Z3373,(R (R Z5233 u29 29) u93 93)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5538 u29 29) u93 93) u117 117),Z88,Z88⟩,⟨Z1375,(R (R Z6688 u104 104) u119 119),Z1375,Z1375⟩,(R Z2423 u43 43),Z3762⟩,⟨⟨(R u65 Z418 65),(R Z5748 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1703 65),(R Z7248 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u116 (R Z2716 u84 84) 116),(R (R Z4404 u29 29) u93 93)⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),(R Z6098 u119 119),(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,(R Z1920 u117 117),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z5091 u84 84)⟩,⟨⟨(R Z966 u84 84),Z6416,(R Z966 u84 84),(R Z966 u84 84)⟩,(R u108 Z2175 108),Z3437,(R Z5273 u117 117)⟩⟩,⟨⟨⟨Z164,(R (R Z5567 u29 29) u93 93),Z164,Z164⟩,⟨(R u126 Z1541 126),Z6810,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2454,Z3830⟩,⟨⟨(R Z488 u78 78),Z5826,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1751,(R Z7590 u28 28),Z1751,Z1751⟩,(R Z2849 u56 56),Z4670⟩,⟨⟨(R u71 Z751 71),Z6182,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1968,(R u126 Z3205 126),(R (R Z5134 u84 84) u117 117)⟩,⟨⟨(R u88 Z1103 88),Z6468,(R u88 Z1103 88),(R u88 Z1103 88)⟩,(R u108 (R u107 Z2273 107) 108),Z3522,(R (R Z5425 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5433,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 Z1114 88),(R Z6490 u119 119),(R u88 Z1114 88),(R u88 Z1114 88)⟩,(R u108 Z2279 108),Z3566⟩,⟨⟨Z194,(R (R Z5575 u29 29) u93 93),Z194,Z194⟩,⟨Z1563,(R (R Z6843 u28 28) u104 104),Z1563,Z1563⟩,(R u80 Z2484 80),Z3859⟩,⟨⟨Z493,(R Z5859 u117 117),Z493,Z493⟩,⟨Z1758,(R (R Z7647 u28 28) u104 104),Z1758,Z1758⟩,(R u57 Z2941 57),(R Z4758 u84 84)⟩,⟨⟨(R u80 (R (R Z808 u72 72) u78 78) 80),Z6200,(R u80 (R (R Z808 u72 72) u78 78) 80),(R u80 (R (R Z808 u72 72) u78 78) 80)⟩,(R (R Z1976 u104 104) u118 118),Z3229,(R (R Z5144 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5493,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1172 71),Z6580,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2342,Z3645⟩,⟨⟨(R Z296 u72 72),Z5657,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1606,(R Z6896 u104 104),Z1606,Z1606⟩,(R (R Z2582 u52 52) u58 58),Z3881⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z6008,(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,Z1818,(R u121 Z2958 121),(R (R Z4825 u29 29) u93 93)⟩,⟨⟨(R u65 Z853 65),(R Z6256 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2031,Z3326,(R Z5218 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5524 u29 29) u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1352,Z6644,Z1352,Z1352⟩,(R u126 Z2377 126),Z3710⟩,⟨⟨(R u71 Z332 71),Z5711,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u1 Z1668 1),(R Z7130 u28 28),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u116 Z2648 116),Z4319⟩,⟨⟨(R u14 Z603 14),(R Z6062 u28 28),(R u14 Z603 14),(R u14 Z603 14)⟩,Z1876,(R u57 Z3033 57),(R Z4900 u117 117)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6378,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u121 (R u107 Z2125 107) 121),Z3385,(R Z5254 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5545 u29 29) u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1390,(R Z6738 u28 28),Z1390,Z1390⟩,Z2430,Z3780⟩,⟨⟨(R u65 Z431 65),(R Z5764 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1718,(R Z7322 u28 28),Z1718,Z1718⟩,Z2740,(R (R Z4420 u29 29) u93 93)⟩,⟨⟨(R u7 Z722 7),Z6124,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1925,Z3124,(R (R (R Z5103 u29 29) u84 84) u93 93)⟩,⟨⟨(R (R (R Z995 u24 24) u28 28) u52 52),(R Z6430 u104 104),(R (R (R Z995 u24 24) u28 28) u52 52),(R (R (R Z995 u24 24) u28 28) u52 52)⟩,(R u108 (R u107 Z2220 107) 108),Z3458,(R Z5299 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5454,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1129,(R Z6538 u28 28),Z1129,Z1129⟩,(R u108 Z2294 108),Z3572⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5580 u29 29) u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1585,(R Z6862 u119 119),Z1585,Z1585⟩,(R u57 Z2509 57),Z3863⟩,⟨⟨(R Z518 u43 43),Z5964,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1762,(R (R Z7736 u28 28) u104 104),Z1762,Z1762⟩,(R u57 Z2945 57),Z4778⟩,⟨⟨(R u1 Z814 1),Z6208,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u7 Z1986 7),(R Z3234 u64 64),(R Z5155 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5505 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u88 (R (R Z1229 u72 72) u84 84) 88),(R Z6600 u119 119),(R u88 (R (R Z1229 u72 72) u84 84) 88),(R u88 (R (R Z1229 u72 72) u84 84) 88)⟩,Z2347,Z3663⟩,⟨⟨(R u7 Z306 7),Z5680,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u88 Z1634 88),(R Z6949 u28 28),(R u88 Z1634 88),(R u88 Z1634 88)⟩,(R u116 Z2589 116),(R (R Z3918 u29 29) u93 93)⟩,⟨⟨(R u80 Z578 80),(R Z6026 u119 119),(R u80 Z578 80),(R u80 Z578 80)⟩,Z1831,(R u121 Z2962 121),Z4842⟩,⟨⟨(R u26 Z866 26),Z6272,(R u26 Z866 26),(R u26 Z866 26)⟩,Z2052,Z3341,(R (R Z5223 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5528 u29 29) u93 93) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1360,(R Z6656 u104 104),Z1360,Z1360⟩,(R u126 Z2388 126),Z3737⟩,⟨⟨(R u7 Z341 7),Z5731,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u65 Z1689 65),Z7145,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2665 u119 119),(R (R Z4374 u29 29) u93 93)⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z6076,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,Z1893,(R u121 Z3055 121),(R Z5062 u84 84)⟩,⟨⟨Z922,Z6392,Z922,Z922⟩,Z2145,Z3422,Z5262⟩⟩,⟨⟨⟨Z141,(R (R Z5559 u29 29) u93 93),Z141,Z141⟩,⟨Z1426,(R Z6743 u104 104),Z1426,Z1426⟩,(R u107 Z2438 107),Z3803⟩,⟨⟨(R u26 (R u14 Z452 14) 26),(R Z5775 u117 117),(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨Z1729,(R Z7524 u28 28),Z1729,Z1729⟩,(R u62 Z2781 62),(R Z4540 u117 117)⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z6136,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,Z1936,(R u126 (R u121 Z3151 121) 126),(R (R (R Z5108 u29 29) u84 84) u93 93)⟩,⟨⟨(R Z1047 u29 29),(R Z6446 u119 119),(R Z1047 u29 29),(R Z1047 u29 29)⟩,(R u107 Z2226 107),Z3503,(R Z5309 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5462,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1146 7),(R (R Z6550 u28 28) u104 104),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2304,Z3615⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5598,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1597,Z6887,Z1597,Z1597⟩,(R u121 Z2535 121),Z3873⟩,⟨⟨(R u107 Z523 107),Z5984,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1768,(R (R Z7749 u28 28) u104 104),Z1768,Z1768⟩,(R u121 Z2949 121),(R (R Z4814 u29 29) u93 93)⟩,⟨⟨(R u1 Z828 1),Z6224,(R u1 Z828 1),(R u1 Z828 1)⟩,(R u7 Z1993 7),(R Z3260 u128 128),(R Z5176 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5513 u29 29) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 Z1276 121),(R Z6610 u104 104),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u62 Z2356 62),Z3672⟩,⟨⟨(R u71 Z324 71),Z5688,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u88 (R u80 Z1640 80) 88),(R Z6993 u28 28),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,Z2613,(R Z4151 u84 84)⟩,⟨⟨(R u108 Z582 108),Z6032,(R u108 Z582 108),(R u108 Z582 108)⟩,(R u116 (R u108 Z1852 108) 116),(R u126 (R u121 Z2996 121) 126),Z4862⟩,⟨⟨(R u26 Z878 26),Z6350,(R u26 Z878 26),(R u26 Z878 26)⟩,Z2083,Z3355,(R (R Z5228 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5535 u29 29) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1369,(R Z6678 u104 104),Z1369,Z1369⟩,Z2404,Z3757⟩,⟨⟨(R u1 Z396 1),(R Z5739 u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u65 Z1698 65),(R Z7158 u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u120 (R u116 Z2703 116) 120),(R (R Z4392 u29 29) u93 93)⟩,⟨⟨(R Z651 u93 93),(R Z6084 u104 104),(R Z651 u93 93),(R Z651 u93 93)⟩,Z1899,(R u121 Z3059 121),(R Z5071 u84 84)⟩,⟨⟨Z941,(R Z6410 u28 28),Z941,Z941⟩,(R (R Z2162 u44 44) u58 58),Z3428,Z5267⟩⟩,⟨⟨⟨Z161,(R (R Z5564 u29 29) u93 93),Z161,Z161⟩,⟨(R (R Z1444 u84 84) u90 90),Z6771,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,(R u107 Z2444 107),Z3823⟩,⟨⟨Z470,(R Z5785 u117 117),Z470,Z470⟩,⟨Z1744,(R Z7568 u28 28),Z1744,Z1744⟩,Z2836,(R Z4658 u117 117)⟩,⟨⟨(R u71 Z745 71),Z6172,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1955,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R (R Z5114 u29 29) u84 84) u93 93)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),Z6460,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,(R u108 (R u107 Z2270 107) 108),Z3517,(R (R Z5421 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5471,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u71 Z1161 71) 88),(R (R Z6566 u28 28) u119 119),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,Z2316,Z3632⟩,⟨⟨Z270,Z5625,Z270,Z270⟩,⟨(R Z1602 u93 93),Z6892,(R Z1602 u93 93),(R Z1602 u93 93)⟩,(R Z2556 u117 117),Z3877⟩,⟨⟨Z540,Z5998,Z540,Z540⟩,(R Z1791 u43 43),(R u121 Z2954 121),(R (R Z4819 u29 29) u93 93)⟩,⟨⟨(R u65 Z845 65),Z6240,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u71 Z2016 71),Z3321,Z5211⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5519 u29 29) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z6628 u119 119),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,(R u62 (R u14 Z2364 14) 62),Z3696⟩,⟨⟨(R u71 Z328 71),(R Z5703 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u88 (R u80 Z1649 80) 88),(R Z7085 u28 28),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,(R Z2638 u52 52),(R (R Z4200 u29 29) u93 93)⟩,⟨⟨(R u108 Z588 108),Z6048,(R u108 Z588 108),(R u108 Z588 108)⟩,(R u108 Z1859 108),(R u57 Z3020 57),Z4867⟩,⟨⟨Z887,Z6368,Z887,Z887⟩,(R u121 (R u107 Z2112 107) 121),Z3375,Z5241⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5540 u29 29) u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1376,(R Z6706 u119 119),Z1376,Z1376⟩,Z2425,Z3763⟩,⟨⟨(R u65 Z424 65),(R Z5749 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1704 65),(R Z7250 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2722,(R (R (R Z4405 u29 29) u93 93) u117 117)⟩,⟨⟨Z705,(R Z6100 u119 119),Z705,Z705⟩,(R Z1921 u117 117),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z5096 u84 84)⟩,⟨⟨(R Z967 u84 84),Z6418,(R Z967 u84 84),(R Z967 u84 84)⟩,(R u108 Z2177 108),Z3439,Z5276⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R (R Z5568 u29 29) u93 93) u117 117),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),(R Z6839 u28 28),(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,(R (R Z2475 u44 44) u64 64),Z3833⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z5833 u117 117),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1752,(R Z7591 u28 28),Z1752,Z1752⟩,(R Z2850 u56 56),Z4707⟩,⟨⟨(R u80 Z791 80),Z6184,(R u80 Z791 80),(R u80 Z791 80)⟩,(R (R Z1971 u104 104) u118 118),(R u126 Z3206 126),(R Z5136 u84 84)⟩,⟨⟨(R u88 Z1104 88),Z6472,(R u88 Z1104 88),(R u88 Z1104 88)⟩,(R u108 (R u107 Z2274 107) 108),Z3524,(R (R Z5426 u29 29) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21480 ok21480)
