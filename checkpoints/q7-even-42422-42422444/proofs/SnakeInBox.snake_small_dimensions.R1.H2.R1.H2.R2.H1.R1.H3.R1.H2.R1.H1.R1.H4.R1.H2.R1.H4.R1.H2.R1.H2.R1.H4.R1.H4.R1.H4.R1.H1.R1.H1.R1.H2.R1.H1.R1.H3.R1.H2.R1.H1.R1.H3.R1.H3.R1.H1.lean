import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s37200 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342703) (lf 57349) (lf 57349)) (node (lf 1876131) (lf 128649974726696) (lf 1876131) (lf 1876131)) (node (lf 129206509478091) (lf 8412724216084984234060) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906676909) (lf 81369766608916) (lf 15906676909) (lf 15906676909))) (node (node (lf 81000834017446539126980612) (lf 954868683179196480) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243499) (lf 8634040091381441675308) (lf 4228243499) (lf 4228243499)) (node (lf 963886882651390098) (lf 128657222615126) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 7986798679) (lf 882790194058133530) (lf 7986798679) (lf 7986798679))) (node (node (lf 1243039678521843716) (lf 864776894657396764) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 12953526455) (lf 1008906378532306998) (lf 12953526455) (lf 12953526455)) (node (lf 14832804045) (lf 828739306377019400) (lf 14832804045) (lf 14832804045)) (node (lf 3162383) (lf 855785095679164458) (lf 3162383) (lf 3162383))) (node (node (lf 121506840682651) (lf 8265096193911231774748) (lf 121506840682651) (lf 121506840682651)) (node (lf 1613893) (lf 128655746220096) (lf 1613893) (lf 1613893)) (node (lf 131407277777123) (lf 7453151215494289850380) (lf 131407277777123) (lf 131407277777123)) (node (lf 3227973) (lf 999906875724726340) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1204359) (lf 3391869) (lf 1204359) (lf 1204359)) (node (lf 100617059360931) (lf 7822239236948668891180) (lf 100617059360931) (lf 100617059360931)) (node (lf 100344827939107644646129676) (lf 136353133035596) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507192058063) (lf 6494001593950499291158) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 647215) (lf 1117004866834595916) (lf 647215) (lf 647215)) (node (lf 26941189365801) (lf 9150611975841031946284) (lf 26941189365801) (lf 26941189365801)) (node (lf 52232775721031) (lf 8486529217773582450784) (lf 52232775721031) (lf 52232775721031)) (node (lf 140754200477928) (lf 101165807747104) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1237015) (lf 8412490002516081475612) (lf 1237015) (lf 1237015)) (node (lf 4362575901) (lf 136351656640566) (lf 4362575901) (lf 4362575901)) (node (lf 123160269275294) (lf 6272640657369000624136) (lf 123160269275294) (lf 123160269275294)) (node (lf 3162395) (lf 127555698294832) (lf 3162395) (lf 3162395))) (node (node (lf 2080595991) (lf 1080949679992815644) (lf 2080595991) (lf 2080595991)) (node (lf 117111747322053) (lf 8486457146985404858440) (lf 117111747322053) (lf 117111747322053)) (node (lf 136905372803303) (lf 7231844329804901122060) (lf 136905372803303) (lf 136905372803303)) (lf 3244369))) (node (node (node (lf 1122437) (lf 116557292929064) (lf 1122437) (lf 1122437)) (node (lf 129204361732267) (lf 8633941012189639344172) (lf 129204361732267) (lf 129204361732267)) (node (lf 909391) (lf 8855446078252865290324) (lf 909391) (lf 909391)) (node (lf 141303419363505) (lf 999900282413105174) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3288473613) (lf 1026938371845161046) (lf 3288473613) (lf 3288473613)) (node (lf 106114751766673) (lf 8855301946572114755638) (lf 106114751766673) (lf 106114751766673)) (node (lf 48934106603593) (lf 9150639028225121796196) (lf 48934106603593) (lf 48934106603593)) (node (lf 1941725) (lf 8781559994178788212768) (lf 1941725) (lf 1941725))) (node (node (lf 12416376969) (lf 7379562406379015110684) (lf 12416376969) (lf 12416376969)) (node (lf 35738356162593) (lf 7896161332227578953792) (lf 35738356162593) (lf 35738356162593)) (node (lf 140752589652128) (lf 855785093397463048) (lf 140752589652128) (lf 140752589652128)) (node (lf 3162407) (lf 882809992917844030) (lf 3162407) (lf 3162407))) (node (node (lf 1318945) (lf 1026915279751708712) (lf 1318945) (lf 1318945)) (node (lf 56630687899719) (lf 9150593976835685220424) (lf 56630687899719) (lf 56630687899719)) (node (lf 109412288176133265261609002) (lf 792710504929165324) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3359067))) (node (node (node (lf 1122313) (lf 94564040146955) (lf 1122313) (lf 1122313)) (node (lf 90673421238059478307651596) (lf 8412634126500250615852) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7584096329) (lf 131955623329876) (lf 7584096329) (lf 7584096329)) (node (lf 1007699) (lf 999881586957287446) (lf 1007699) (lf 1007699))) (node (node (lf 1543675923) (lf 1080989263955099748) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 8855355989767643299894) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584816600607743361050) (lf 792710508083281932) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3350935) (lf 101166210400294) (lf 3350935) (lf 3350935))) (node (node (lf 10537361555) (lf 8265042150715703230492) (lf 10537361555) (lf 10537361555)) (node (lf 869299194036617376) (lf 1035933474257322048) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1876069) (lf 999873890375745544) (lf 1876069) (lf 1876069)) (node (lf 3522861) (lf 111063023157322) (lf 3522861) (lf 3522861))) (node (node (lf 123708011454621) (lf 1008916274136809512) (lf 123708011454621) (lf 123708011454621)) (node (lf 5973286921) (lf 8855392030659290234956) (lf 5973286921) (lf 5973286921)) (node (lf 7315742765) (lf 999876089399148556) (lf 7315742765) (lf 7315742765)) (lf 3457381)))) (node (node (node (node (lf 548869) (lf 3391859) (lf 548869) (lf 548869)) (node (lf 1876101) (lf 1053967664244621352) (lf 1876101) (lf 1876101)) (node (lf 1053955576194228418) (lf 8486529206778466173004) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 62129856929871) (lf 5903651740395191353366) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 112711552868493) (lf 918844284206678088) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449600047) (lf 1026915279752085548) (lf 7449600047) (lf 7449600047)) (node (lf 102762974726248130400632900) (lf 1026943867054456922) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712130775) (lf 999883785980543002) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537312403) (lf 85767947091996) (lf 10537312403) (lf 10537312403)) (node (lf 136902151184567) (lf 8486511180285328752694) (lf 136902151184567) (lf 136902151184567)) (node (lf 1826911) (lf 630578720528236552) (lf 1826911) (lf 1826911)) (node (lf 3293455) (lf 1071957877793341482) (lf 3293455) (lf 3293455))) (node (node (lf 88521223348365) (lf 8855392004271011168284) (lf 88521223348365) (lf 88521223348365)) (node (lf 55531042054213) (lf 7896125307828606435400) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805324288167) (lf 8781316788803793485836) (lf 135805324288167) (lf 135805324288167)) (node (lf 3260743) (lf 127556905418822) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597587) (lf 3506557) (lf 1597587) (lf 1597587)) (node (lf 1035923583015338118) (lf 8412535047308448284716) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121509793800333) (lf 8855401042256591503444) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080995317913796814) (lf 7010528442413815775254) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1433745) (lf 963886877550231636) (lf 1433745) (lf 1433745)) (node (lf 35737416605737) (lf 9150638997438796218412) (lf 35737416605737) (lf 35737416605737)) (node (lf 103367511432038939215151174) (lf 8634112177562782056544) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140754200363192) (lf 1071957877122252832) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 84023517546408279781031942) (lf 9150359765465805717532) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738356211743) (lf 900825484630753344) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510338137) (lf 747672309632122888) (lf 6510338137) (lf 6510338137)) (node (lf 3326235) (lf 882802289893998640) (lf 3326235) (lf 3326235))) (node (node (lf 6375596055) (lf 123155772080156) (lf 6375596055) (lf 6375596055)) (node (lf 117111478853765) (lf 116561655005256) (lf 117111478853765) (lf 117111478853765)) (node (lf 132506789388489) (lf 8191075021639542636556) (lf 132506789388489) (lf 132506789388489)) (lf 3375445))) (node (node (node (lf 13221601413) (lf 131950455947304) (lf 13221601413) (lf 13221601413)) (node (lf 15772016811) (lf 7527172396562072010796) (lf 15772016811) (lf 15772016811)) (node (lf 6375989319) (lf 8634103163766457532500) (lf 6375989319) (lf 6375989319)) (node (lf 9445818464107210014896) (lf 8191210135125922136086) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 139273) (lf 14362001419) (lf 139273) (lf 139273)) (node (lf 864788446912544912) (lf 7822320307239519846454) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426882121) (lf 136354743648356) (lf 66526426882121) (lf 66526426882121)) (node (lf 17249018049) (lf 6494019617145101828134) (lf 17249018049) (lf 17249018049))) (node (node (lf 12416458889) (lf 864776896402423836) (lf 12416458889) (lf 12416458889)) (node (lf 11806208975238779502624) (lf 8634031095177303195712) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 7181492323) (lf 101164197281800) (lf 7181492323) (lf 7181492323)) (node (lf 3309863) (lf 999903583229689918) (lf 3309863) (lf 3309863))) (node (node (lf 10625756950164884652048) (lf 1053942375476805672) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 98531217821735768226848774) (lf 126457259802696) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407411962027) (lf 909828289194442764) (lf 131407411962027) (lf 131407411962027)) (lf 3490139))) (node (node (node (lf 9740205152083120300038) (lf 11543085063) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11611234445) (lf 9150503889449974857772) (lf 11611234445) (lf 11611234445)) (node (lf 12396716473472877428752) (lf 1053959967663145046) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 111830139851395718072385586) (lf 6493974574551758274586) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403094675) (lf 15436144742) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091735) (lf 8265096208204882935862) (lf 105015777091735) (lf 105015777091735)) (node (lf 6241869909) (lf 792724802137096230) (lf 6241869909) (lf 6241869909)) (node (lf 3178761) (lf 127555698212902) (lf 3178761) (lf 3178761))) (node (node (lf 18143888236565) (lf 7822338307344378200092) (lf 18143888236565) (lf 18143888236565)) (node (lf 1153027619828400288) (lf 12885639232) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1603345246266892356) (lf 127552476348424) (lf 1603345246266892356) (lf 1603345246266892356)) (node (lf 3309873) (lf 15570763864) (lf 3309873) (lf 3309873))) (node (node (lf 123708011454609) (lf 1053954470104891432) (lf 123708011454609) (lf 123708011454609)) (node (lf 127556839309448) (lf 8265105227498765598796) (lf 127556839309448) (lf 127556839309448)) (node (lf 7315693645) (lf 6493929535256949604372) (lf 7315693645) (lf 7315693645)) (lf 3457383)))) (node (node (node (node (lf 286739) (lf 3424633) (lf 286739) (lf 286739)) (node (lf 30239724216359) (lf 1080992560946429992) (lf 30239724216359) (lf 30239724216359)) (node (lf 1679437) (lf 125358016593996) (lf 1679437) (lf 1679437)) (node (lf 13503521126143666995246) (lf 6493974572352735019030) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 112711552966797) (lf 1053952273028038728) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040468655) (lf 11543461932) (lf 16040468655) (lf 16040468655)) (node (lf 117112149942421) (lf 1053967664244621402) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577650871) (lf 828759099197227040) (lf 16577650871) (lf 16577650871))) (node (node (lf 14295474325) (lf 6715389547731715719196) (lf 14295474325) (lf 14295474325)) (node (lf 2039993) (lf 8486529194683838267446) (lf 2039993) (lf 2039993)) (node (lf 53332690001951) (lf 1044916486537379848) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227925) (lf 1044946175633473578) (lf 3227925) (lf 3227925))) (node (node (lf 990879889489084556) (lf 8265105201110486532124) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 97926090784102505085681668) (lf 8486421118188385828936) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870068535266394278) (lf 675616914617319436) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195211) (lf 130849266401350) (lf 3195211) (lf 3195211)))) (node (node (node (lf 872488965) (lf 100064618266635) (lf 872488965) (lf 872488965)) (node (lf 162730942472230) (lf 7379562415175108132908) (lf 162730942472230) (lf 162730942472230)) (node (lf 1062962225558880396) (lf 1026937269984641108) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1080995317645164718) (lf 7231916392896497319958) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1695879) (lf 1035944471588290644) (lf 1695879) (lf 1695879)) (node (lf 62126769446953) (lf 136350985551916) (lf 62126769446953) (lf 62126769446953)) (node (lf 135804653068439) (lf 9150666047623862812768) (lf 135804653068439) (lf 135804653068439)) (node (lf 1007709) (lf 7453367399271520305184) (lf 1007709) (lf 1007709))) (node (node (lf 14429905047) (lf 7527091322972686172188) (lf 14429905047) (lf 14429905047)) (node (lf 12953575599) (lf 9150485886046581620800) (lf 12953575599) (lf 12953575599)) (node (lf 12986944728738600517664) (lf 8781397851398063046664) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3522845) (lf 999895880608301104) (lf 3522845) (lf 3522845))) (node (node (lf 12819112095) (lf 8855491083462813499420) (lf 12819112095) (lf 12819112095)) (node (lf 125907840311429) (lf 8855401035659521736776) (lf 125907840311429) (lf 125907840311429)) (node (lf 1117024664621465828) (lf 7231871351402665394188) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3490133))) (node (node (node (lf 1105927) (lf 327691) (lf 1105927) (lf 1105927)) (node (lf 33538393350187) (lf 8633977040986658373676) (lf 33538393350187) (lf 33538393350187)) (node (lf 16040845519) (lf 8634112170965712289876) (lf 16040845519) (lf 16040845519)) (node (lf 1153054011597586608) (lf 882787996242837526) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 9731940489) (lf 737287) (lf 9731940489) (lf 9731940489)) (node (lf 1080969475564880016) (lf 8633977046484216512566) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 66526963769417) (lf 136354877866086) (lf 66526963769417) (lf 66526963769417)) (node (lf 1157561459784024256) (lf 792724798580326438) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 101165808402568) (lf 8633941003393546321948) (lf 101165808402568) (lf 101165808402568)) (node (lf 141300197744825) (lf 8265105220901695832128) (lf 141300197744825) (lf 141300197744825)) (node (lf 15369789635) (lf 855758700689211400) (lf 15369789635) (lf 15369789635)) (node (lf 3522857) (lf 909834889216999492) (lf 3522857) (lf 3522857))) (node (node (lf 123705863954589) (lf 105559156588584) (lf 123705863954589) (lf 123705863954589)) (node (lf 48933166964805) (lf 9150666034429723279432) (lf 48933166964805) (lf 48933166964805)) (node (lf 1071986469458690218) (lf 1071957875780075532) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3342687))) (node (node (node (lf 221195) (lf 963870384875814966) (lf 221195) (lf 221195)) (node (lf 15906218125) (lf 8412670155297269645356) (lf 15906218125) (lf 15906218125)) (node (lf 6107603027) (lf 8634085150467459645526) (lf 6107603027) (lf 6107603027)) (node (lf 16510632146) (lf 828753601236353050) (lf 16510632146) (lf 16510632146))) (node (node (lf 14161240211) (lf 15704342539) (lf 14161240211) (lf 14161240211)) (node (lf 105015642742935) (lf 9150539923744552026166) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321741) (lf 127555160989744) (lf 6510321741) (lf 6510321741)) (node (lf 3293449) (lf 1044946175365038118) (lf 3293449) (lf 3293449))) (node (node (lf 18143888187405) (lf 8412634117704157593628) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033746499) (lf 9150593972437638709312) (lf 5033746499) (lf 5033746499)) (node (lf 15906709733) (lf 5903624713299868942348) (lf 15906709733) (lf 15906709733)) (node (lf 3309887) (lf 130857454469230) (lf 3309887) (lf 3309887))) (node (node (lf 10699552943005631823907) (lf 1008922871206674472) (lf 10699552943005631823907) (lf 10699552943005631823907)) (node (lf 1663051) (lf 9150548943038434689100) (lf 1663051) (lf 1663051)) (node (lf 16175177963) (lf 765693305211404308) (lf 16175177963) (lf 16175177963)) (lf 3457387)))) (node (node (node (node (lf 1106053) (lf 3539321) (lf 1106053) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 16643981352) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6241755205) (lf 9150639015030982262860) (lf 6241755205) (lf 6241755205)) (node (lf 13503516619794991923246) (lf 720658408449245206) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 918828892453707908) (lf 954875280248963148) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12819226791) (lf 9150593961442522431532) (lf 12819226791) (lf 12819226791)) (node (lf 117112082825364) (lf 1117021358502264922) (lf 117112082825364) (lf 117112082825364)) (node (lf 206716307161204) (lf 792721501253402656) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10537312389) (lf 7822194192156302082076) (lf 10537312389) (lf 10537312389)) (node (lf 1556634) (lf 126456051843126) (lf 1556634) (lf 1556634)) (node (lf 123710025162911) (lf 675614716802023432) (lf 123710025162911) (lf 123710025162911)) (node (lf 3227927) (lf 101166881488944) (lf 3227927) (lf 3227927))) (node (node (lf 2214846491) (lf 117658213859356) (lf 2214846491) (lf 2214846491)) (node (lf 125907571876035) (lf 7896161336625625464904) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108016365720846502) (lf 7453178237092054122508) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3457357) (lf 127558247759960) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630618117) (lf 10470088732) (lf 4630618117) (lf 4630618117)) (node (lf 10994466657705893576714) (lf 864785692495446060) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1695823) (lf 1117009263874228308) (lf 1695823) (lf 1695823)) (node (lf 1657386792662171696) (lf 8781442895090918227990) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 927837191354318982) (lf 14228185172) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 91882494649641645491159056) (lf 8265006136212335362102) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 135254360342678) (lf 8855473108646722584676) (lf 135254360342678) (lf 135254360342678)) (node (lf 761917) (lf 8781532972581023940640) (lf 761917) (lf 761917))) (node (node (lf 10805764245) (lf 8264961085922410414108) (lf 10805764245) (lf 10805764245)) (node (lf 12819292319) (lf 8412634137495366893632) (lf 12819292319) (lf 12819292319)) (node (lf 123709958095008) (lf 7231916385199915925512) (lf 123709958095008) (lf 123709958095008)) (node (lf 3277089) (lf 999895880608448560) (lf 3277089) (lf 3277089))) (node (node (lf 14966579355) (lf 819749693805658152) (lf 14966579355) (lf 14966579355)) (node (lf 8412634141899923931268) (lf 13422510152) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1117024664621449416) (lf 1044928581433901068) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3178841))) (node (node (node (lf 581639) (lf 918828887084204039) (lf 581639) (lf 581639)) (node (lf 59926672416781) (lf 7822338316140471222316) (lf 59926672416781) (lf 59926672416781)) (node (lf 7583932489) (lf 8855491114249139077204) (lf 7583932489) (lf 7583932489)) (node (lf 974947) (lf 82469278236694) (lf 974947) (lf 974947))) (node (node (lf 11879456905) (lf 1035951068658057312) (lf 11879456905) (lf 11879456905)) (node (lf 1515669) (lf 7896125297933001785398) (lf 1515669) (lf 1515669)) (node (lf 52232909840411) (lf 136355548954736) (lf 52232909840411) (lf 52232909840411)) (node (lf 3252619) (lf 1044931881713664038) (lf 3252619) (lf 3252619))) (node (node (lf 85232590831888008332066826) (lf 7527172387765978988572) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115288670369) (lf 9150548936441364922432) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007331) (lf 882780299661443080) (lf 15504007331) (lf 15504007331)) (node (lf 3326251) (lf 12348751942) (lf 3326251) (lf 3326251))) (node (node (lf 10805813393) (lf 12885426216) (lf 10805813393) (lf 10805813393)) (node (lf 48933166964745) (lf 8265096220299510841420) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941613) (lf 1071933684510670860) (lf 1941613) (lf 1941613)) (lf 3514795))) (node (node (node (lf 42334217707533) (lf 1116992772206690358) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288719399) (lf 9150539918246993887276) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 125358687682646) (lf 14295916739) (lf 14295916739)) (node (lf 2023543) (lf 792718202718519322) (lf 2023543) (lf 2023543))) (node (node (lf 46731190509573) (lf 16643981319) (lf 46731190509573) (lf 46731190509573)) (node (lf 1107989974287311014) (lf 8412679167994082541622) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 6241755165) (lf 130854232694894) (lf 6241755165) (lf 6241755165)) (node (lf 3244301) (lf 7010555475006696325162) (lf 3244301) (lf 3244301))) (node (node (lf 85837127663781805736280076) (lf 9150503880653881835548) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15235326147) (lf 125357211287616) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 828743704692031500) (lf 1892455) (lf 1892455)) (node (lf 3522881) (lf 107758045675588) (lf 3522881) (lf 3522881))) (node (node (lf 11476983971) (lf 1008923970718318632) (lf 11476983971) (lf 11476983971)) (node (lf 99739700883462732043010058) (lf 1053954470105006156) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175177957) (lf 1044931880505704468) (lf 16175177957) (lf 16175177957)) (lf 3162479))))) (node (node (node (node (node (lf 90117) (lf 3408241) (lf 90117) (lf 90117)) (node (lf 1417349) (lf 737320) (lf 1417349) (lf 1417349)) (node (lf 129206375243971) (lf 8634085144969901506636) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906480301) (lf 1071938082557181972) (lf 15906480301) (lf 15906480301))) (node (node (lf 81000834017453136398098442) (lf 1008911876090232843) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7449468971) (lf 8855401020266358947884) (lf 7449468971) (lf 7449468971)) (node (lf 1744981) (lf 9150666042126304673878) (lf 1744981) (lf 1744981)) (node (lf 7986798647) (lf 8781532969282489057306) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537312403) (lf 900805692213231644) (lf 10537312403) (lf 10537312403)) (node (lf 1515703) (lf 1026920777310224438) (lf 1515703) (lf 1515703)) (node (lf 14832803997) (lf 7231754255613330292744) (lf 14832803997) (lf 14832803997)) (node (lf 3211535) (lf 101166478835754) (lf 3211535) (lf 3211535))) (node (node (lf 86322065875085) (lf 8412670146501176623132) (lf 86322065875085) (lf 86322065875085)) (node (lf 46734143692867) (lf 9150666030031676768320) (lf 46734143692867) (lf 46734143692867)) (node (lf 128108608643239) (lf 666609716570521612) (lf 128108608643239) (lf 128108608643239)) (node (lf 3162439) (lf 127556502880324) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (node (lf 127005875298467) (lf 7896026213243641315372) (lf 127005875298467) (lf 127005875298467)) (node (lf 121509793849541) (lf 8265105231896812109908) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507192058031) (lf 828753600967917590) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 81605370723245044590002182) (lf 13690830855) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35737416622121) (lf 125355869110316) (lf 35737416622121) (lf 35737416622121)) (node (lf 52232775720983) (lf 8634103170363527299168) (lf 52232775720983) (lf 52232775720983)) (node (lf 1153058410315186360) (lf 101165807894560) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10256632915856606773254) (lf 8486276978811053899804) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4094009373) (lf 7527172407557188288576) (lf 4094009373) (lf 4094009373)) (node (lf 1008928926440472734) (lf 6494001586253917896712) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3195163) (lf 1071957878195994672) (lf 3195163) (lf 3195163))) (node (node (lf 4228112411) (lf 10469720092) (lf 4228112411) (lf 4228112411)) (node (lf 125907840344261) (lf 8634031099575349706824) (lf 125907840344261) (lf 125907840344261)) (node (lf 132506789404873) (lf 720652910891106316) (lf 132506789404873) (lf 132506789404873)) (lf 3260753))) (node (node (node (lf 13221568645) (lf 117656804573224) (lf 13221568645) (lf 13221568645)) (node (lf 11611234467) (lf 8855301941074556616748) (lf 11611234467) (lf 11611234467)) (node (lf 5302214727) (lf 9150593983432754987092) (lf 5302214727) (lf 5302214727)) (node (lf 132507057856689) (lf 127555698081814) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 139277) (lf 1035945571099918422) (lf 139277) (lf 139277)) (node (lf 132504104607917) (lf 9150449851752004452406) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526426882133) (lf 128658162139236) (lf 66526426882133) (lf 66526426882133)) (node (lf 17181802716) (lf 999887084515426336) (lf 17181802716) (lf 17181802716))) (node (node (lf 10805747849) (lf 7527136358968959959068) (lf 10805747849) (lf 10805747849)) (node (lf 35738221944865) (lf 8265096213702441074752) (lf 35738221944865) (lf 35738221944865)) (node (lf 1859683) (lf 882806691161735176) (lf 1859683) (lf 1859683)) (node (lf 3211559) (lf 104465953243198) (lf 3211559) (lf 3211559))) (node (node (lf 53330676293661) (lf 1116987273641295912) (lf 53330676293661) (lf 53330676293661)) (node (lf 56630687883331) (lf 123158724870216) (lf 56630687883331) (lf 56630687883331)) (node (lf 109412288176133265261412394) (lf 792710506137124876) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3391835))) (node (node (node (lf 9740061023700435124228) (lf 1008900880973791243) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11068532865973856059404) (lf 8486421102795223040044) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 6510157841) (lf 136353669906516) (lf 6510157841) (lf 6510157841)) (node (lf 811091) (lf 127553415872534) (lf 811091) (lf 811091))) (node (node (lf 1812111379) (lf 15301640199) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578662) (lf 112162400469046) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 104576584825607806998102042) (lf 792710508485935116) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3449251) (lf 909828290939273254) (lf 3449251) (lf 3449251))) (node (node (lf 10671579283) (lf 8633977032190565351452) (lf 10671579283) (lf 10671579283)) (node (lf 1153027620231119024) (lf 1053947873035239488) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 13134604257418382426180) (lf 127552476200968) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3178801) (lf 999910180299456586) (lf 3178801) (lf 3178801))) (node (node (lf 12953329809) (lf 1117002666804314152) (lf 12953329809) (lf 12953329809)) (node (lf 128106595131529) (lf 9150539935839179931724) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584194661) (lf 127552744783884) (lf 7584194661) (lf 7584194661)) (lf 3506533)))) (node (node (node (node (lf 155659) (lf 3252619) (lf 155659) (lf 155659)) (node (lf 125355869618308) (lf 1080989262411497512) (lf 125355869618308) (lf 125355869618308)) (node (lf 128656686547147) (lf 8634103159368411021388) (lf 128656686547147) (lf 128656686547147)) (node (lf 62129856929839) (lf 828747003898052630) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 95118293049477) (lf 963880280480464968) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702699) (lf 1053936877918961708) (lf 11879702699) (lf 11879702699)) (node (lf 102762974726248130400632852) (lf 1053965465221333082) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130743) (lf 1071941381092212762) (lf 16712130743) (lf 16712130743))) (node (node (lf 117108525670547) (lf 1008892084880736284) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711622839) (lf 8634085132875273601078) (lf 16711622839) (lf 16711622839)) (node (lf 53332690034775) (lf 1044912088490803208) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326223) (lf 882798990151155754) (lf 3326223) (lf 3326223))) (node (node (lf 121506840682637) (lf 9150539909450900865052) (lf 121506840682637) (lf 121506840682637)) (node (lf 46734143692805) (lf 918844281186779208) (lf 46734143692805) (lf 46734143692805)) (node (lf 131407143526567) (lf 5903633720499123699724) (lf 131407143526567) (lf 131407143526567)) (node (lf 3293511) (lf 1071967769371164742) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597603) (lf 3539325) (lf 1597603) (lf 1597603)) (node (lf 1035927981061849222) (lf 8633895976193365557292) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886822541) (lf 9150548947436481200212) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080995317913796782) (lf 8781415873493153955862) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1695889) (lf 1008922873824018516) (lf 1695889) (lf 1695889)) (node (lf 62125695672361) (lf 128654404042796) (lf 62125695672361) (lf 62125695672361)) (node (lf 103367511432038939215151126) (lf 8855473106447699329120) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007723) (lf 855771894828744736) (lf 1007723) (lf 1007723))) (node (node (lf 14429642899) (lf 94568469331996) (lf 14429642899) (lf 14429642899)) (node (lf 11732417495893667069982) (lf 8265042170506912530496) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332690018337) (lf 7453232278088559411208) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375389) (lf 1044942877501194288) (lf 3375389) (lf 3375389))) (node (node (lf 6375858207) (lf 8634103132980131954716) (lf 6375858207) (lf 6375858207)) (node (lf 125907571875973) (lf 8265105225299742343240) (lf 125907571875973) (lf 125907571875973)) (node (lf 136904835899593) (lf 8781370831999322030092) (lf 136904835899593) (lf 136904835899593)) (lf 3391829))) (node (node (node (lf 1220741) (lf 136348502523944) (lf 1220741) (lf 1220741)) (node (lf 15771984035) (lf 7822320301741961707564) (lf 15771984035) (lf 15771984035)) (node (lf 7449731143) (lf 8855464092651374805076) (lf 7449731143) (lf 7449731143)) (node (lf 1085498367919587504) (lf 8781505945485701529622) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3288604689) (lf 125353386082394) (lf 3288604689) (lf 3288604689)) (node (lf 1080969475564880044) (lf 7896107283534492270646) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 53332287332425) (lf 9150639029324633423974) (lf 53332287332425) (lf 53332287332425)) (node (lf 17248952545) (lf 828755801064947750) (lf 17248952545) (lf 17248952545))) (node (node (lf 87970997764232) (lf 8265006121918684200988) (lf 87970997764232) (lf 87970997764232)) (node (lf 1441187618913386528) (lf 8855392024062220468288) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6913024035) (lf 999900281473581064) (lf 6913024035) (lf 6913024035)) (node (lf 3326247) (lf 127556101013566) (lf 3326247) (lf 3326247))) (node (node (lf 10625756967207516225552) (lf 12214255656) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 98531217821735768159698950) (lf 8855491107652069310536) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407411765419) (lf 101164465717260) (lf 131407411765419) (lf 131407411765419)) (lf 3539291))) (node (node (node (lf 13490069641) (lf 11543830572) (lf 13490069641) (lf 13490069641)) (node (lf 15906218155) (lf 112161729380396) (lf 15906218155) (lf 15906218155)) (node (lf 12396716473472877395984) (lf 1117010363385856086) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 2023651) (lf 7010483408616565243930) (lf 2023651) (lf 2023651))) (node (node (lf 14161191059) (lf 15435874315) (lf 14161191059) (lf 14161191059)) (node (lf 135802505339063) (lf 8412670160794827784246) (lf 135802505339063) (lf 135802505339063)) (node (lf 6241869901) (lf 127554489901094) (lf 6241869901) (lf 6241869901)) (node (lf 3211529) (lf 1071957877524906022) (lf 3211529) (lf 3211529))) (node (node (lf 18143888236557) (lf 7896125283639350624284) (lf 18143888236557) (lf 18143888236557)) (node (lf 1597507) (lf 8412724209487914467392) (lf 1597507) (lf 1597507)) (node (lf 15638241507) (lf 1071931485487562760) (lf 15638241507) (lf 15638241507)) (node (lf 3359031) (lf 130854232637528) (lf 3359031) (lf 3359031))) (node (node (lf 8265006124671624773776) (lf 13690830888) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 127556839309448) (lf 8412679180088710447180) (lf 127556839309448) (lf 127556839309448)) (node (lf 7315693613) (lf 720657308937617428) (lf 7315693613) (lf 7315693613)) (lf 3359083)))) (node (node (node (node (lf 548883) (lf 3449251) (lf 548883) (lf 548883)) (node (lf 56628540153895) (lf 15704342568) (lf 56628540153895) (lf 56628540153895)) (node (lf 5167996997) (lf 9150621000632472748108) (lf 5167996997) (lf 5167996997)) (node (lf 110620845065368920025317422) (lf 828750302432985110) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 774704907479523460) (lf 1117002667811340360) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11745452199) (lf 8486511174787770613804) (lf 11745452199) (lf 11745452199)) (node (lf 121510330671253) (lf 15301640282) (lf 121510330671253) (lf 121510330671253)) (node (lf 1117028512710705334) (lf 7010555469509138186272) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1220741) (lf 7084324429206577840156) (lf 1220741) (lf 1220741)) (node (lf 16711688377) (lf 8634103147273783115830) (lf 16711688377) (lf 16711688377)) (node (lf 12913153249393488019486) (lf 6124994647185017716744) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3277077) (lf 1071950177185234986) (lf 3277077) (lf 3277077))) (node (node (lf 990878240020267148) (lf 8412679153700431380508) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 97926681079912863791333380) (lf 8633995070778330677320) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1071984270166999206) (lf 7453160222693544607756) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3244363) (lf 130857453862982) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1409359877) (lf 774704900767711243) (lf 1409359877) (lf 1409359877)) (node (lf 162730472685576) (lf 7527136367765052981292) (lf 162730472685576) (lf 162730472685576)) (node (lf 1062970472097464460) (lf 1035944469373599828) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1076488969238724782) (lf 792716002487304214) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1433759) (lf 1053958870097805396) (lf 1433759) (lf 1433759)) (node (lf 91880723694654925561987088) (lf 7527136373262611120182) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 135254830145746) (lf 131956428636256) (lf 135254830145746) (lf 135254830145746)) (node (lf 1007677) (lf 882793493800976416) (lf 1007677) (lf 1007677))) (node (node (lf 118208171532435) (lf 7822239228152575868956) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953575583) (lf 109964048269376) (lf 12953575583) (lf 12953575583)) (node (lf 123710025212065) (lf 828755799051681800) (lf 123710025212065) (lf 123710025212065)) (node (lf 3178785) (lf 127555160555568) (lf 3178785) (lf 3178785))) (node (node (lf 14966595743) (lf 128653330300956) (lf 14966595743) (lf 14966595743)) (node (lf 125908377182341) (lf 9150548940839411433544) (lf 125908377182341) (lf 125908377182341)) (node (lf 1080992019110461640) (lf 747674509863337996) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3539285))) (node (node (node (lf 73735) (lf 819749693805658119) (lf 73735) (lf 73735)) (node (lf 26941055131661) (lf 8855337969871575646252) (lf 26941055131661) (lf 26941055131661)) (node (lf 130856783569098) (lf 8855473099850629562452) (lf 130856783569098) (lf 130856783569098)) (node (lf 958563) (lf 8191237156723686408214) (lf 958563) (lf 958563))) (node (node (lf 10805715085) (lf 1106010) (lf 10805715085) (lf 10805715085)) (node (lf 1080969475564863632) (lf 9150485880549023481910) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 12691792317210438565960) (lf 9150666053121420951658) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3162371) (lf 7453277330577507614758) (lf 3162371) (lf 3162371))) (node (node (lf 101165808386184) (lf 8855301932278463594524) (lf 101165808386184) (lf 101165808386184)) (node (lf 106115691323553) (lf 8412679173491640680512) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789603) (lf 855758701897170952) (lf 15369789603) (lf 15369789603)) (node (lf 3195179) (lf 107764488273988) (lf 3195179) (lf 3195179))) (node (node (lf 12953329823) (lf 1008911876090232872) (lf 12953329823) (lf 12953329823)) (node (lf 40136939708425) (lf 131954818023496) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071986469458493610) (lf 882782497476739084) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3408225))) (node (node (node (lf 352267) (lf 1008906381149601846) (lf 352267) (lf 352267)) (node (lf 1062946280693907596) (lf 8486457131592242069548) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107619411) (lf 8855446079352376918102) (lf 6107619411) (lf 6107619411)) (node (lf 991349) (lf 765696603746287642) (lf 991349) (lf 991349))) (node (node (lf 945840594210685075) (lf 1117024658043895920) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 135802505322663) (lf 116560447045686) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510321693) (lf 1071953476190060592) (lf 6510321693) (lf 6510321693)) (node (lf 3326217) (lf 999890383050309670) (lf 3326217) (lf 3326217))) (node (node (lf 33537319477261) (lf 8486421093999130017820) (lf 33537319477261) (lf 33537319477261)) (node (lf 6644359235) (lf 123158187999296) (lf 6644359235) (lf 6644359235)) (node (lf 15638241477) (lf 6124985642184786214924) (lf 15638241477) (lf 15638241477)) (node (lf 3350935) (lf 999903577189843006) (lf 3350935) (lf 3350935))) (node (node (lf 1368227) (lf 1026937269984591912) (lf 1368227) (lf 1368227)) (node (lf 58829979623499) (lf 117661435084876) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906726117) (lf 7010555462912068419604) (lf 15906726117) (lf 15906726117)) (lf 3506539)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 7084369473998944649260) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7315497029) (lf 128656551526476) (lf 7315497029) (lf 7315497029)) (node (lf 132507192090855) (lf 720658409657204758) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 253969) (lf 1008918475777507404) (lf 253969) (lf 253969)) (node (lf 16040452263) (lf 123156845821996) (lf 16040452263) (lf 16040452263)) (node (lf 990909030104334484) (lf 15704342618) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1693419988264583256) (lf 8781442900588476366880) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 117108525670533) (lf 7895981168451274506268) (lf 117108525670533) (lf 117108525670533)) (node (lf 12752076954) (lf 8855491097756464660534) (lf 12752076954) (lf 12752076954)) (node (lf 123160269340878) (lf 693629114103578632) (lf 123160269340878) (lf 123160269340878)) (node (lf 3277079) (lf 909828291610361904) (lf 3277079) (lf 3277079))) (node (node (lf 2214846487) (lf 1008892084881145884) (lf 2214846487) (lf 2214846487)) (node (lf 117111747289283) (lf 954873078205808712) (lf 117111747289283) (lf 117111747289283)) (node (lf 132506789404901) (lf 8781343810401557757964) (lf 132506789404901) (lf 132506789404901)) (node (lf 3490125) (lf 130857453863000) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630683653) (lf 10469212171) (lf 4630683653) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 8265006130714777223212) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 647243) (lf 14227816532) (lf 647243) (lf 647243)) (node (lf 132507192107241) (lf 855785094336987158) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1187857) (lf 14227767307) (lf 1187857) (lf 1187857)) (node (lf 106114751783085) (lf 8412580088802280210486) (lf 106114751783085) (lf 106114751783085)) (node (lf 135254830145686) (lf 9150621013826612281444) (lf 135254830145686) (lf 135254830145686)) (node (lf 14020074998952721350716) (lf 999887084515278880) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 10134659209) (lf 8412535038512355262492) (lf 10134659209) (lf 10134659209)) (node (lf 864796144030826654) (lf 8633995066380284166208) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1153045214564941984) (lf 792708305905909768) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293473) (lf 127555160703024) (lf 3293473) (lf 3293473))) (node (node (lf 12819095703) (lf 864785690750451752) (lf 12819095703) (lf 12819095703)) (node (lf 8412670170696942895236) (lf 8412724213885960978504) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925227) (lf 828759097855049740) (lf 1925227) (lf 1925227)) (lf 3227993))) (node (node (node (lf 1122439) (lf 954857688062918700) (lf 1122439) (lf 1122439)) (node (lf 11068316686594672508940) (lf 7896125292435443646508) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 5167980561) (lf 9150639019429028773972) (lf 5167980561) (lf 5167980561)) (node (lf 974931) (lf 1071939182068809750) (lf 974931) (lf 974931))) (node (node (lf 11879587985) (lf 1117015861950873696) (lf 11879587985) (lf 11879587985)) (node (lf 1507476) (lf 918834385582129206) (lf 1507476) (lf 1507476)) (node (lf 104576584825608357357961290) (lf 792708309462679560) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3260675) (lf 8781442903887011250214) (lf 3260675) (lf 3260675))) (node (node (lf 10404368998033136959498) (lf 7822320292945868685340) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 141300197695665) (lf 117660629778496) (lf 141300197695665) (lf 141300197695665)) (node (lf 15772442819) (lf 1044942874816839688) (lf 15772442819) (lf 15772442819)) (node (lf 3391789) (lf 122058139484230) (lf 3391789) (lf 3391789))) (node (node (lf 12953329821) (lf 918844280247222312) (lf 12953329821) (lf 12953329821)) (node (lf 5973286981) (lf 8412670172889455689804) (lf 5973286981) (lf 5973286981)) (node (lf 7584194667) (lf 909804096448970764) (lf 7584194667) (lf 7584194667)) (lf 3375461))) (node (node (node (lf 42334217805837) (lf 12214919222) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228259887) (lf 116559775957036) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 126458199326806) (lf 14295916691) (lf 14295916691)) (node (lf 8121147495) (lf 882806692369694746) (lf 8121147495) (lf 8121147495))) (node (node (lf 1243008891726479364) (lf 16644104312) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1107989974287310998) (lf 8634040096878999814198) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 15101305045) (lf 5460866824533992112136) (lf 15101305045) (lf 15101305045)) (node (lf 3260685) (lf 792726997603581994) (lf 3260685) (lf 3260685))) (node (node (lf 85837127663780156267462668) (lf 112160655638556) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14161633475) (lf 8634112159970596012096) (lf 14161633475) (lf 14161633475)) (node (lf 61029808136231) (lf 7010429357724455305228) (lf 61029808136231) (lf 61029808136231)) (node (lf 3547567) (lf 127556502732868) (lf 3547567) (lf 3547567))) (node (node (lf 15235080355) (lf 14362001448) (lf 15235080355) (lf 15235080355)) (node (lf 99740291179273090748661770) (lf 1080976068271882316) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177933) (lf 127555698065428) (lf 16175177933) (lf 16175177933)) (lf 3244399))))) (node (node (node (node (node (lf 155653) (lf 3457393) (lf 155653) (lf 155653)) (node (lf 1876141) (lf 1053965465221333032) (lf 1876141) (lf 1876141)) (node (lf 129206509461699) (lf 9150593979034708475980) (lf 129206509461699) (lf 129206509461699)) (node (lf 1957999) (lf 127553281654804) (lf 1957999) (lf 1957999))) (node (node (lf 95118293082253) (lf 12886007872) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228243495) (lf 9150548925446248644652) (lf 4228243495) (lf 4228243495)) (node (lf 51133264076869) (lf 131955757547606) (lf 51133264076869) (lf 51133264076869)) (node (lf 7986667575) (lf 909811792090808346) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220755) (lf 918820090991149084) (lf 1220755) (lf 1220755)) (node (lf 16711622839) (lf 12214550582) (lf 16711622839) (lf 16711622839)) (node (lf 14832738461) (lf 630578719320277000) (lf 14832738461) (lf 14832738461)) (node (lf 3244303) (lf 101166478983210) (lf 3244303) (lf 3244303))) (node (node (lf 121506572230805) (lf 8486457122796149047324) (lf 121506572230805) (lf 121506572230805)) (node (lf 46734412161093) (lf 131954281152576) (lf 46734412161093) (lf 46734412161093)) (node (lf 135805726957799) (lf 8191020978444014092300) (lf 135805726957799) (lf 135805726957799)) (node (lf 3211591) (lf 1071964470836396100) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597575) (lf 3441021) (lf 1597575) (lf 1597575)) (node (lf 127005875364007) (lf 819749696221659180) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713566560397) (lf 8412679184486756958292) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407411994831) (lf 1044926383081701398) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1187975) (lf 13691314252) (lf 1187975) (lf 1187975)) (node (lf 62125695688745) (lf 126455380754476) (lf 62125695688745) (lf 62125695688745)) (node (lf 48934106488855) (lf 9150612004428334268512) (lf 48934106488855) (lf 48934106488855)) (node (lf 140754200477880) (lf 999900283084193824) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10256777031044682629126) (lf 8633850931400998748188) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1564735) (lf 7822320312737077985344) (lf 1564735) (lf 1564735)) (node (lf 122609909481630) (lf 828753600028393480) (lf 122609909481630) (lf 122609909481630)) (node (lf 3244315) (lf 855780692129726512) (lf 3244315) (lf 3244315))) (node (node (lf 6375596059) (lf 8412724189696705167388) (lf 6375596059) (lf 6375596059)) (node (lf 112713432342661) (lf 8855392028460266979400) (lf 112713432342661) (lf 112713432342661)) (node (lf 136904835915977) (lf 7453205258689818394636) (lf 136904835915977) (lf 136904835915977)) (lf 3293521))) (node (node (node (lf 10000375941) (lf 123154362794024) (lf 10000375941) (lf 10000375941)) (node (lf 129204227498147) (lf 9150449846254446313516) (lf 129204227498147) (lf 129204227498147)) (node (lf 6375989323) (lf 123159530176596) (lf 6375989323) (lf 6375989323)) (node (lf 141303419314353) (lf 1071957876451164182) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 2214731785) (lf 1117010364392734806) (lf 2214731785) (lf 2214731785)) (node (lf 132503030833297) (lf 105565330604086) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332287348809) (lf 9150666049822886068324) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249018097) (lf 127554086961184) (lf 17249018097) (lf 17249018097))) (node (node (lf 12416458901) (lf 7822284264148849655836) (lf 12416458901) (lf 12416458901)) (node (lf 1441187619047702576) (lf 8412670166292385923136) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6913040483) (lf 101164197134344) (lf 6913040483) (lf 6913040483)) (node (lf 3227943) (lf 909831590682116158) (lf 3227943) (lf 3227943))) (node (node (lf 53330676293649) (lf 11543085096) (lf 53330676293649) (lf 53330676293649)) (node (lf 98530627489893313900199942) (lf 9150611991234194735176) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 109412288167125515646877738) (lf 1044931879968833548) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3440987))) (node (node (node (lf 9740205138888510980100) (lf 1053936877918584839) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11068532865974057410572) (lf 8633995055385167888428) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 12396644405983100600336) (lf 1008923970718351446) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 811059) (lf 1071939182068957206) (lf 811059) (lf 811059))) (node (node (lf 1812127763) (lf 15301640203) (lf 1812127763) (lf 1812127763)) (node (lf 11437512780695877238806) (lf 7896161326730020814902) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1810525) (lf 76974069055500) (lf 1810525) (lf 1810525)) (node (lf 3482023) (lf 101166210547750) (lf 3482023) (lf 3482023))) (node (node (lf 86871888846994) (lf 9150485866255372320796) (lf 86871888846994) (lf 86871888846994)) (node (lf 1153027620231119008) (lf 1080969471202115648) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1603345246266892386) (lf 909801897425715208) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3211569) (lf 127556906319946) (lf 3211569) (lf 3211569))) (node (node (lf 15100813457) (lf 13422362664) (lf 15100813457) (lf 15100813457)) (node (lf 15570903236) (lf 116561923440716) (lf 15570903236) (lf 15570903236)) (node (lf 7584194637) (lf 1071933684510818316) (lf 7584194637) (lf 7584194637)) (lf 3539301)))) (node (node (node (node (lf 286731) (lf 3375481) (lf 286731) (lf 286731)) (node (lf 1368103) (lf 15301640232) (lf 1368103) (lf 1368103)) (node (lf 128656552321218) (lf 8855464088253328293964) (lf 128656552321218) (lf 128656552321218)) (node (lf 62129856897071) (lf 7010456384819777716246) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 112710479093893) (lf 109960223211592) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702695) (lf 1080958476085837868) (lf 11879702695) (lf 11879702695)) (node (lf 102762974726246480931749908) (lf 1117015860944044122) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577781975) (lf 828753601639006240) (lf 16577781975) (lf 16577781975))) (node (node (lf 14295408787) (lf 1053928081825529884) (lf 14295408787) (lf 14295408787)) (node (lf 1581241) (lf 9150593966940080570422) (lf 1581241) (lf 1581241)) (node (lf 53332690034719) (lf 666607516339306504) (lf 53332690034719) (lf 53332690034719)) (node (lf 3178773) (lf 93464394514474) (lf 3178773) (lf 3178773))) (node (node (lf 720662262378037388) (lf 116558702215196) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55531042086981) (lf 8265060189303468556360) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726941351) (lf 6493929530858903093260) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342663) (lf 122052099637318) (lf 3342663) (lf 3342663)))) (node (node (node (lf 873787397950718084) (lf 3383707) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1035927981531652230) (lf 8855256905078282829868) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1062970472097464516) (lf 117661971955796) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8855513644349823500462) (lf 828759098526138390) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1302663) (lf 1026937272333533268) (lf 1302663) (lf 1302663)) (node (lf 62126769446957) (lf 9150666019036560490540) (lf 62126769446957) (lf 62126769446957)) (node (lf 103367511405016791359471638) (lf 126458870415456) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1007707) (lf 855771896036704288) (lf 1007707) (lf 1007707))) (node (node (lf 12282224791) (lf 7084369465202851627036) (lf 12282224791) (lf 12282224791)) (node (lf 1432179870104141854) (lf 8486403099391829803072) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 6510338081) (lf 747672310840082440) (lf 6510338081) (lf 6510338081)) (node (lf 3391773) (lf 909823886718713904) (lf 3391773) (lf 3391773))) (node (node (lf 10805829787) (lf 125354795368476) (lf 10805829787) (lf 10805829787)) (node (lf 125908377247941) (lf 8412679177889687191624) (lf 125908377247941) (lf 125908377247941)) (node (lf 136905372803273) (lf 6494001588452941152268) (lf 136905372803273) (lf 136905372803273)) (lf 3424597))) (node (node (node (lf 13221666949) (lf 327687) (lf 13221666949) (lf 13221666949)) (node (lf 1053937981860438178) (lf 8265042159511796252716) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 14966972619) (lf 9150611997831264501844) (lf 14966972619) (lf 14966972619)) (node (lf 1153054011731837104) (lf 882787995034877974) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 270353) (lf 125351037190155) (lf 270353) (lf 270353)) (node (lf 1080961229026328720) (lf 900819987072614454) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 66526963769429) (lf 128658296356966) (lf 66526963769429) (lf 66526963769429)) (node (lf 17248952513) (lf 828759099599880230) (lf 17248952513) (lf 17248952513))) (node (node (lf 101165808402580) (lf 8412580074508629049372) (lf 101165808402580) (lf 101165808402580)) (node (lf 106115691389105) (lf 9150539929242110165056) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504023779) (lf 127555697967112) (lf 15504023779) (lf 15504023779)) (node (lf 3424553) (lf 1071961177267748926) (lf 3424553) (lf 3424553))) (node (node (lf 10625756967207516209168) (lf 900825483422728232) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1646665) (lf 9150639012831959007304) (lf 1646665) (lf 1646665)) (node (lf 129207851638955) (lf 999900281742016524) (lf 129207851638955) (lf 129207851638955)) (lf 3277151))) (node (node (node (lf 900799099506311300) (lf 11543085067) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879686285) (lf 7896161321232462676012) (lf 11879686285) (lf 11879686285)) (node (lf 1728595) (lf 14362034262) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 720660607472500762) (lf 2023635) (lf 2023635))) (node (node (lf 10403111059) (lf 15704342535) (lf 10403111059) (lf 10403111059)) (node (lf 101717107859607) (lf 8486457137089800208438) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241869853) (lf 101166881873968) (lf 6241869853) (lf 6241869853)) (node (lf 3227913) (lf 91265371258918) (lf 3227913) (lf 3227913))) (node (node (lf 33537319477275) (lf 918820091930968092) (lf 33537319477275) (lf 33537319477275)) (node (lf 4765294659) (lf 8486511185782886891584) (lf 4765294659) (lf 4765294659)) (node (lf 15906676963) (lf 5534689831825006821388) (lf 15906676963) (lf 15906676963)) (node (lf 3162431) (lf 127558248497246) (lf 3162431) (lf 3162431))) (node (node (lf 1335331) (lf 963886874261880872) (lf 1335331) (lf 1335331)) (node (lf 15570903176) (lf 8634040108973627719756) (lf 15570903176) (lf 15570903176)) (node (lf 7315497005) (lf 828753600833699860) (lf 7315497005) (lf 7315497005)) (lf 3391851)))) (node (node (node (node (lf 548899) (lf 3473785) (lf 548899) (lf 548899)) (node (lf 56628540137507) (lf 1117024657037197352) (lf 56628540137507) (lf 56628540137507)) (node (lf 5167996941) (lf 126457528238156) (lf 5167996941) (lf 5167996941)) (node (lf 13503521126143666798638) (lf 7010483406417541988374) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 918820095555379332) (lf 13422878792) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12819226795) (lf 8634085127377715462188) (lf 12819226795) (lf 12819226795)) (node (lf 120960574963908) (lf 15435874394) (lf 120960574963908) (lf 120960574963908)) (node (lf 2039929) (lf 7231916398394055458848) (lf 2039929) (lf 2039929))) (node (node (lf 14295408773) (lf 7379472334386467536924) (lf 14295408773) (lf 14295408773)) (node (lf 12819194011) (lf 8855464076158700388406) (lf 12819194011) (lf 12819194011)) (node (lf 12913148743045081579550) (lf 6493929528659879837704) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3162391) (lf 855785096081817648) (lf 3162391) (lf 3162391))) (node (node (lf 990879889489035404) (lf 8634040082585348653084) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 112713432342723) (lf 9150503904843137646664) (lf 112713432342723) (lf 112713432342723)) (node (lf 1108013067185963174) (lf 8781325796003048243212) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3342667) (lf 1071967769371279434) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630585349) (lf 1026906483658555403) (lf 4630585349) (lf 4630585349)) (node (lf 162730942472200) (lf 7822284272944942678060) (lf 162730942472200) (lf 162730942472200)) (node (lf 8707854107422429315212) (lf 1053958868151517268) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1974385) (lf 792716003695263766) (lf 1974385) (lf 1974385))) (node (node (lf 1695903) (lf 1080980467862077524) (lf 1695903) (lf 1695903)) (node (lf 91882494582086001678942224) (lf 7822284278442500816950) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122060220809366) (lf 136354475212896) (lf 122060220809366) (lf 122060220809366)) (node (lf 893021) (lf 8191237162221244547104) (lf 893021) (lf 893021))) (node (node (lf 118209782145171) (lf 7896026204447548293148) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115691372703) (lf 918839883140268096) (lf 106115691372703) (lf 106115691372703)) (node (lf 141302345490593) (lf 765686708141637640) (lf 141302345490593) (lf 141302345490593)) (node (lf 3211553) (lf 1071953475719970864) (lf 3211553) (lf 3211553))) (node (node (lf 10671579287) (lf 131951865233436) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172896167502018) (lf 117661166649416) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1117020816129425608) (lf 1044926382410612748) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3359063))) (node (node (node (lf 188423) (lf 819749693805658123) (lf 188423) (lf 188423)) (node (lf 59926672416811) (lf 9150485875051465343020) (lf 59926672416811) (lf 59926672416811)) (node (lf 6510207049) (lf 9150621005030519259220) (lf 6510207049) (lf 6510207049)) (node (lf 958547) (lf 8781532967083465801750) (lf 958547) (lf 958547))) (node (node (lf 11879456909) (lf 737291) (lf 11879456909) (lf 11879456909)) (node (lf 3691405347) (lf 109963377180726) (lf 3691405347) (lf 3691405347)) (node (lf 12691900407449987498056) (lf 131957099724906) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3187075) (lf 792724799788285990) (lf 3187075) (lf 3187075))) (node (node (lf 1269787) (lf 9150449837458353291292) (lf 1269787) (lf 1269787)) (node (lf 141300197744817) (lf 8634040102376557953088) (lf 141300197744817) (lf 141300197744817)) (node (lf 15772475619) (lf 882780298453483528) (lf 15772475619) (lf 15772475619)) (node (lf 3244331) (lf 999906881764573252) (lf 3244331) (lf 3244331))) (node (node (lf 15100813471) (lf 1026926274868150312) (lf 15100813471) (lf 15100813471)) (node (lf 5973286983) (lf 136352864600136) (lf 5973286983) (lf 5973286983)) (node (lf 1062978719843958954) (lf 882782498684698636) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3440993))) (node (node (node (lf 614411) (lf 1035927978913873974) (lf 614411) (lf 614411)) (node (lf 1433647) (lf 8634031084182186917932) (lf 1433647) (lf 1433647)) (node (lf 5839151123) (lf 9150593984532266614870) (lf 5839151123) (lf 5839151123)) (node (lf 958565) (lf 765696604954247194) (lf 958565) (lf 958565))) (node (node (lf 1220629) (lf 16107233392) (lf 1220629) (lf 1220629)) (node (lf 135802505322647) (lf 963870381855916086) (lf 135802505322647) (lf 135802505322647)) (node (lf 6241820749) (lf 12348989528) (lf 6241820749) (lf 6241820749)) (node (lf 3178765) (lf 127554489614374) (lf 3178765) (lf 3178765))) (node (node (lf 51129505521677) (lf 8633995046589074866204) (lf 51129505521677) (lf 51129505521677)) (node (lf 13624713411) (lf 8634103152771341254720) (lf 13624713411) (lf 13624713411)) (node (lf 15906676933) (lf 6272559594774731063308) (lf 15906676933) (lf 15906676933)) (node (lf 3408193) (lf 127556100227134) (lf 3408193) (lf 3408193))) (node (node (lf 1400995) (lf 1053958868151468072) (lf 1400995) (lf 1400995)) (node (lf 58829979639883) (lf 1008918473160212556) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726093) (lf 792714902975676436) (lf 15906726093) (lf 15906726093)) (lf 3178861)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 7379517379178834346028) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5167947789) (lf 9150666036628746534988) (lf 5167947789) (lf 5167947789)) (node (lf 132507192090831) (lf 8191075027137100775446) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 385041) (lf 1026932874287022156) (lf 385041) (lf 385041)) (node (lf 16040583343) (lf 8634103141776224976940) (lf 16040583343) (lf 16040583343)) (node (lf 120960574849172) (lf 16107044954) (lf 120960574849172) (lf 120960574849172)) (node (lf 206716307144792) (lf 855785095008075808) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 14295474325) (lf 774704903854850076) (lf 14295474325) (lf 14295474325)) (node (lf 1392794) (lf 128655075131446) (lf 1392794) (lf 1392794)) (node (lf 1008928926440472734) (lf 693629115311538184) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3293463) (lf 101166881636400) (lf 3293463) (lf 3293463))) (node (node (lf 4228128799) (lf 1026906483659063324) (lf 4228128799) (lf 4228128799)) (node (lf 125907840311491) (lf 8265096218100487585864) (lf 125907840311491) (lf 125907840311491)) (node (lf 136904835916005) (lf 6493974566855176880140) (lf 136904835916005) (lf 136904835916005)) (lf 3178833))) (node (node (node (lf 9463472261) (lf 109960223064104) (lf 9463472261) (lf 9463472261)) (node (lf 10994736874783047434250) (lf 8412580083304722071596) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 647239) (lf 8412724220483030745172) (lf 647239) (lf 647239)) (node (lf 141303419363561) (lf 101165136658454) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1140957193) (lf 1008923973335646294) (lf 1140957193) (lf 1140957193)) (node (lf 132503030849709) (lf 8486367065097252634678) (lf 132503030849709) (lf 132503030849709)) (node (lf 1108007568553951382) (lf 126459138850916) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105581) (lf 127554086813728) (lf 2105581) (lf 2105581))) (node (node (lf 12416376981) (lf 8486322014807327686684) (lf 12416376981) (lf 12416376981)) (node (lf 1581121) (lf 8855355995265201438784) (lf 1581121) (lf 1581121)) (node (lf 1153045214564941984) (lf 792708307113869320) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326241) (lf 1071953475720118320) (lf 3326241) (lf 3326241))) (node (node (lf 14966579351) (lf 900814488306286632) (lf 14966579351) (lf 14966579351)) (node (lf 8412670172895966150788) (lf 8486511190180933402696) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61030076604459) (lf 7010555458514021908492) (lf 61030076604459) (lf 61030076604459)) (lf 3277145))) (node (node (node (lf 1237127) (lf 963864884028997639) (lf 1237127) (lf 1237127)) (node (lf 11068532865974057410602) (lf 918828888023990316) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 7584096333) (lf 128657088397396) (lf 7584096333) (lf 7584096333)) (node (lf 974899) (lf 909809594007109654) (lf 974899) (lf 974899))) (node (node (lf 792721505079361672) (lf 15033491552) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1499191) (lf 8265060179407863906358) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 666609718516678668) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3285391) (lf 855785095410728998) (lf 3285391) (lf 3285391))) (node (node (lf 87421711769747) (lf 7896107269240841109532) (lf 87421711769747) (lf 87421711769747)) (node (lf 141300197695649) (lf 1008911876090445888) (lf 141300197695649) (lf 141300197695649)) (node (lf 15772442787) (lf 909801896486158344) (lf 15772442787) (lf 15772442787)) (node (lf 3440941) (lf 15570763846) (lf 3440941) (lf 3440941))) (node (node (lf 15100813469) (lf 954873077803057192) (lf 15100813469) (lf 15100813469)) (node (lf 4899512329) (lf 8486457149184428113996) (lf 4899512329) (lf 4899512329)) (node (lf 7315742821) (lf 8191264172823892541452) (lf 7315742821) (lf 7315742821)) (lf 3391845))) (node (node (node (lf 80999653353768227677749252) (lf 12214255627) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449485359) (lf 8265105209906579554348) (lf 7449485359) (lf 7449485359)) (node (lf 14430134467) (lf 8855491115348650704982) (lf 14430134467) (lf 14430134467)) (node (lf 8121147479) (lf 999900282681540634) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182981046450943836164) (lf 16643981323) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1107986675685179542) (lf 8855401025763917086774) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 15101305037) (lf 6124949611188743929864) (lf 15101305037) (lf 15101305037)) (node (lf 3293453) (lf 792726998811541546) (lf 3293453) (lf 3293453))) (node (node (lf 88521223397525) (lf 7896161312436369653788) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235375299) (lf 126456722931776) (lf 15235375299) (lf 15235375299)) (node (lf 13208400242012121219110) (lf 7231790286609372577804) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3178821) (lf 1071964470836248644) (lf 3178821) (lf 3178821))) (node (node (lf 1417379) (lf 123151745499176) (lf 1417379) (lf 1417379)) (node (lf 99740291233317385788735498) (lf 1117004865827717196) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177901) (lf 882786895523250196) (lf 16175177901) (lf 16175177901)) (lf 3285391))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 286725) (lf 286725)) (node (lf 15369347205) (lf 15033172008) (lf 15369347205) (lf 15369347205)) (node (lf 113263389532354) (lf 123158993305676) (lf 113263389532354) (lf 113263389532354)) (node (lf 62129856929895) (lf 1071984264596013076) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 112710479126669) (lf 12885426187) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449468967) (lf 117659287601196) (lf 7449468967) (lf 7449468967)) (node (lf 48933972254741) (lf 136353804124246) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130791) (lf 1071941381092065306) (lf 16712130791) (lf 16712130791))) (node (node (lf 14295408787) (lf 954848888546983964) (lf 14295408787) (lf 14295408787)) (node (lf 12953526455) (lf 8412724203990356328502) (lf 12953526455) (lf 12953526455)) (node (lf 1008927826794610844) (lf 7453115184498247565320) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3260687) (lf 127555698245674) (lf 3260687) (lf 3260687))) (node (node (lf 121506572230797) (lf 8634031075386093895708) (lf 121506572230797) (lf 121506572230797)) (node (lf 55530505183301) (lf 136352327729216) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407277777063) (lf 1044916486805815308) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227975) (lf 999910174259494982) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335443) (lf 3473789) (lf 1335443) (lf 1335443)) (node (lf 819750800901554310) (lf 8264961094718503436332) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121509793849485) (lf 8634040113371674230868) (lf 121509793849485) (lf 121509793849485)) (node (lf 131407411994799) (lf 6494019608349008805910) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1302673) (lf 13690830859) (lf 1302673) (lf 1302673)) (node (lf 62126769446959) (lf 8855491092258906521644) (lf 62126769446959) (lf 62126769446959)) (node (lf 52232641372183) (lf 125359358771296) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905708339384) (lf 127555698163744) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 10256777044239291965446) (lf 8855211860285916020764) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 35738356211759) (lf 7896107289032050409536) (lf 35738356211759) (lf 35738356211759)) (node (lf 1843297) (lf 7231871349203642138632) (lf 1843297) (lf 1843297)) (node (lf 3277083) (lf 882802288686039088) (lf 3277083) (lf 3277083))) (node (node (lf 4228112407) (lf 8634085118581622439964) (lf 4228112407) (lf 4228112407)) (node (lf 125908377215173) (lf 9150539933640156676168) (lf 125908377215173) (lf 125908377215173)) (node (lf 136905372803301) (lf 720652912099065868) (lf 136905372803301) (lf 136905372803301)) (lf 3342673))) (node (node (node (lf 1155205) (lf 125353386082344) (lf 1155205) (lf 1155205)) (node (lf 15772000427) (lf 105564659515436) (lf 15772000427) (lf 15772000427)) (node (lf 7449731147) (lf 8486529211176512684116) (lf 7449731147) (lf 7449731147)) (node (lf 1153054011731837160) (lf 855766398478565398) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3288473609) (lf 14362402902) (lf 3288473609) (lf 3288473609)) (node (lf 132504104607889) (lf 7527172402059630149686) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526963769431) (lf 131956697071716) (lf 66526963769431) (lf 66526963769431)) (node (lf 17249018081) (lf 1071984265401319456) (lf 17249018081) (lf 17249018081))) (node (node (lf 12416360585) (lf 7896071240443822080028) (lf 12416360585) (lf 12416360585)) (node (lf 1441187619047702560) (lf 8486457142587358347328) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 7181475939) (lf 909828288926007304) (lf 7181475939) (lf 7181475939)) (node (lf 3260711) (lf 104465953390654) (lf 3260711) (lf 3260711))) (node (node (lf 10625612834976808796176) (lf 1026920777309929512) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 98531217785703672605851654) (lf 125357748158536) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176132714901618730) (lf 882806691430170636) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3473755))) (node (node (node (lf 79791760605864921497911300) (lf 1080958476085461003) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11879686315) (lf 8855355984270085161004) (lf 11879686315) (lf 11879686315)) (node (lf 12396716463577138528272) (lf 1026938369496268886) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 679987) (lf 8781650060673777647638) (lf 679987) (lf 679987))) (node (node (lf 10134659219) (lf 1117019160485757030) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091751) (lf 954863182601158710) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510321755) (lf 127552745070604) (lf 6510321755) (lf 6510321755)) (node (lf 3514795) (lf 999900283486847014) (lf 3514795) (lf 3514795))) (node (node (lf 1286173) (lf 109961632350236) (lf 1286173) (lf 1286173)) (node (lf 1153027620231053472) (lf 1116998268757950528) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1603345245797105732) (lf 999873890375893000) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3244337) (lf 122058139484248) (lf 3244337) (lf 3244337))) (node (node (lf 15101075617) (lf 1026932871938015272) (lf 15101075617) (lf 15101075617)) (node (lf 13490487432) (lf 963882476483821644) (lf 13490487432) (lf 13490487432)) (node (lf 7584194605) (lf 1071984264059142156) (lf 7584194605) (lf 7584194605)) (lf 3359079)))) (node (node (node (node (lf 548875) (lf 3408249) (lf 548875) (lf 548875)) (node (lf 30239321546787) (lf 15435874344) (lf 30239321546787) (lf 30239321546787)) (node (lf 128656686538946) (lf 9150611993433217990732) (lf 128656686538946) (lf 128656686538946)) (node (lf 61030076833839) (lf 8781343815899115896854) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 112711552835717) (lf 1008916276754251848) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819243183) (lf 1116987273641672748) (lf 12819243183) (lf 12819243183)) (node (lf 102762974726248130400518164) (lf 15033172058) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577781943) (lf 1044926383752790048) (lf 16577781943) (lf 16577781943))) (node (node (lf 1286293) (lf 10469310492) (lf 1286293) (lf 1286293)) (node (lf 16711688377) (lf 123157516910646) (lf 16711688377) (lf 16711688377)) (node (lf 53332690001999) (lf 666607517547266056) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195157) (lf 1071950177185087530) (lf 3195157) (lf 3195157))) (node (node (lf 990879889489084564) (lf 963856088204754972) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 55531042021381) (lf 8412634141893413404744) (lf 55531042021381) (lf 55531042021381)) (node (lf 1108016365787996386) (lf 7231799293808627335180) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3162443) (lf 15569977414) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1089541) (lf 9060024331) (lf 1089541) (lf 1089541)) (node (lf 26940786663433) (lf 100067101294636) (lf 26940786663433) (lf 26940786663433)) (node (lf 990904631520952460) (lf 1008922871206723668) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1080995317913600174) (lf 7010555464011580047382) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1433735) (lf 1026937269984591883) (lf 1433735) (lf 1433735)) (node (lf 35737416572945) (lf 131952938975276) (lf 35737416572945) (lf 35737416572945)) (node (lf 122609976631447) (lf 128657893703776) (lf 122609976631447) (lf 122609976631447)) (node (lf 1007725) (lf 882793492593016864) (lf 1007725) (lf 1007725))) (node (node (lf 14429708439) (lf 7379517370382741323804) (lf 14429708439) (lf 14429708439)) (node (lf 12953575607) (lf 8855337980866691924032) (lf 12953575607) (lf 12953575607)) (node (lf 6510288929) (lf 8191102041038283653128) (lf 6510288929) (lf 6510288929)) (node (lf 3490077) (lf 96762929397808) (lf 3490077) (lf 3490077))) (node (node (lf 10805829783) (lf 126454307012636) (lf 10805829783) (lf 10805829783)) (node (lf 117111747289221) (lf 8634040106774604464200) (lf 117111747289221) (lf 117111747289221)) (node (lf 9150666052579048063176) (lf 828753600296828940) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3473749))) (node (node (node (lf 1613957) (lf 1105960) (lf 1613957) (lf 1613957)) (node (lf 1417261) (lf 8412616112101741101100) (lf 1417261) (lf 1417261)) (node (lf 16040714443) (lf 125358553464916) (lf 16040714443) (lf 16040714443)) (node (lf 1153054011731804336) (lf 7453367393773962166294) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 401425) (lf 136348502523994) (lf 401425) (lf 401425)) (node (lf 8855301943827497320592) (lf 8265042165009354391606) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526426865737) (lf 131956831289446) (lf 66526426865737) (lf 66526426865737)) (node (lf 17248821441) (lf 7231916401692590342182) (lf 17248821441) (lf 17248821441))) (node (node (lf 101165137297544) (lf 8486367050803601473564) (lf 101165137297544) (lf 101165137297544)) (node (lf 106115691389089) (lf 116561118134336) (lf 106115691389089) (lf 106115691389089)) (node (lf 15772459235) (lf 1071957875511640072) (lf 15772459235) (lf 15772459235)) (node (lf 3457321) (lf 107764488126532) (lf 3457321) (lf 3457321))) (node (node (lf 10805829789) (lf 954868679756480552) (lf 10805829789) (lf 10805829789)) (node (lf 4899528773) (lf 128656283091016) (lf 4899528773) (lf 4899528773)) (node (lf 1071986469458690250) (lf 127555697999884) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3318163))) (node (node (node (lf 106507) (lf 954863185621057590) (lf 106507) (lf 106507)) (node (lf 15906250925) (lf 8265096202707324796972) (lf 15906250925) (lf 15906250925)) (node (lf 5839167571) (lf 8412724221582542372950) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 8781370839695903424538) (lf 1859795) (lf 1859795))) (node (node (lf 14161207443) (lf 15704580202) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 8634031089679745056822) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321749) (lf 101166881923120) (lf 6510321749) (lf 6510321749)) (node (lf 3260681) (lf 127554489466918) (lf 3260681) (lf 3260681))) (node (node (lf 15944730714125) (lf 8265060165114212745244) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033730115) (lf 8634085138372831739968) (lf 5033730115) (lf 5033730115)) (node (lf 15369789637) (lf 5682263784414951669772) (lf 15369789637) (lf 15369789637)) (node (lf 3244351) (lf 1071978769453793374) (lf 3244351) (lf 3244351))) (node (node (lf 2886000675) (lf 116554273030184) (lf 2886000675) (lf 2886000675)) (node (lf 127556839309448) (lf 8855401037858544992332) (lf 127556839309448) (lf 127556839309448)) (node (lf 110016382146554406048989228) (lf 1044926382947483668) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3441003)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506553) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 16107044904) (lf 56628540203047) (lf 56628540203047)) (node (lf 42336231399437) (lf 8855491109851092566092) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503521126143398363182) (lf 7231844335302459260950) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 918828891648401540) (lf 13422362635) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16040452267) (lf 8855446056262632734764) (lf 16040452267) (lf 16040452267)) (node (lf 120960574963860) (lf 1080992560946430042) (lf 120960574963860) (lf 120960574963860)) (node (lf 1693419988264583256) (lf 792721500045443104) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1745045) (lf 7527046286976412385308) (lf 1745045) (lf 1745045)) (node (lf 1556650) (lf 125356540198966) (lf 1556650) (lf 1556650)) (node (lf 123710025162959) (lf 675614715594063880) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211543) (lf 882806693846089776) (lf 3211543) (lf 3211543))) (node (node (lf 1302559) (lf 8855401011470265925660) (lf 1302559) (lf 1302559)) (node (lf 117111478853827) (lf 112163608428616) (lf 117111478853827) (lf 117111478853827)) (node (lf 1108016365787996326) (lf 693631313126834188) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3375437) (lf 1071984268219891786) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1409392645) (lf 10469212167) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 7896071249239915102252) (lf 1400875) (lf 1400875)) (node (lf 1062970472097415308) (lf 1080980466318393428) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7584210993) (lf 8191147084731138834454) (lf 7584210993) (lf 7584210993))) (node (node (lf 1695919) (lf 1117009264881107028) (lf 1695919) (lf 1695919)) (node (lf 91882494649641645491191824) (lf 7896071254737473241142) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1108007568553951382) (lf 8634112179761805312100) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 892989) (lf 1044942876427452448) (lf 892989) (lf 892989))) (node (node (lf 7896026205551422750854) (lf 819740900128636956) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819292335) (lf 8265060184905422045248) (lf 12819292335) (lf 12819292335)) (node (lf 140752589668572) (lf 828759097586614280) (lf 140752589668572) (lf 140752589668572)) (node (lf 3244321) (lf 909823887658270768) (lf 3244321) (lf 3244321))) (node (node (lf 12819095707) (lf 136349911810076) (lf 12819095707) (lf 12819095707)) (node (lf 7822338331541218279556) (lf 1053952271081750600) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1117024664621465800) (lf 765688907164893196) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3408215))) (node (node (node (lf 319495) (lf 900814492534374444) (lf 319495) (lf 319495)) (node (lf 33538124898317) (lf 109962706092076) (lf 33538124898317) (lf 33538124898317)) (node (lf 6510190665) (lf 126458065109076) (lf 6510190665) (lf 6510190665)) (node (lf 1007735) (lf 909809593067552790) (lf 1007735) (lf 1007735))) (node (node (lf 10805715081) (lf 1026943867054456843) (lf 10805715081) (lf 10805715081)) (node (lf 3691405331) (lf 7822338321638029361206) (lf 3691405331) (lf 3691405331)) (node (lf 12691900407449987481672) (lf 136355146301546) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3195139) (lf 8191147093527231856678) (lf 3195139) (lf 3195139))) (node (node (lf 10404098780955983101962) (lf 105563585773596) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 141300197744801) (lf 8855401031261475225664) (lf 141300197744801) (lf 141300197744801)) (node (lf 15504007363) (lf 7453367386077380771848) (lf 15504007363) (lf 15504007363)) (node (lf 3309867) (lf 127556503666756) (lf 3309867) (lf 3309867))) (node (node (lf 123708011454623) (lf 1116998268757737512) (lf 123708011454623) (lf 123708011454623)) (node (lf 4899528713) (lf 954875277229064268) (lf 4899528713) (lf 4899528713)) (node (lf 1071985919098699946) (lf 76971720097804) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3490145))) (node (node (node (lf 1155085) (lf 1080963975187660854) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 8855392013067104190508) (lf 3288719403) (lf 3288719403)) (node (lf 14430150867) (lf 123159664394326) (lf 14430150867) (lf 14430150867)) (node (lf 958549) (lf 792718201510559770) (lf 958549) (lf 958549))) (node (node (lf 46731190509587) (lf 16107044875) (lf 46731190509587) (lf 46731190509587)) (node (lf 855785096552431766) (lf 8265105215404137693238) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 6241820701) (lf 12349038680) (lf 6241820701) (lf 6241820701)) (node (lf 3195149) (lf 828759099868315690) (lf 3195149) (lf 3195149))) (node (node (lf 85837127663781805736280084) (lf 8855355975473992138780) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14161584323) (lf 8855464081656258527296) (lf 14161584323) (lf 14161584323)) (node (lf 1062977070778040516) (lf 6493920523659648335884) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3440961) (lf 1071961172301512766) (lf 3440961) (lf 3440961))) (node (node (lf 1859747) (lf 14227767336) (lf 1859747) (lf 1859747)) (node (lf 58829979607107) (lf 1026932871938129996) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906726061) (lf 792714904183635988) (lf 15906726061) (lf 15906726061)) (lf 3195245)))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 7527091331768779194412) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7315496973) (lf 131955086458956) (lf 7315496973) (lf 7315496973)) (node (lf 132507192090799) (lf 8781370837496880168982) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 385055) (lf 1080976069815566412) (lf 385055) (lf 385055)) (node (lf 1450033) (lf 8855464070661142249516) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 16643981402) (lf 1761367) (lf 1761367)) (node (lf 141303956300009) (lf 882806692772347936) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14295408773) (lf 8264916049926136627228) (lf 14295408773) (lf 14295408773)) (node (lf 4362575917) (lf 131953610063926) (lf 4362575917) (lf 4362575917)) (node (lf 123160269340830) (lf 720650711867850760) (lf 123160269340830) (lf 123160269340830)) (node (lf 3326231) (lf 999900284157935664) (lf 3326231) (lf 3326231))) (node (node (lf 6375612447) (lf 1053928081825939484) (lf 6375612447) (lf 6375612447)) (node (lf 125908377182403) (lf 8412670170690432434248) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108608659657) (lf 828750301761896460) (lf 128108608659657) (lf 128108608659657)) (lf 3211601))) (node (node (node (lf 10000343173) (lf 112159246352424) (lf 10000343173) (lf 10000343173)) (node (lf 11745468587) (lf 8486367059599694495788) (lf 11745468587) (lf 11745468587)) (node (lf 778319) (lf 8634085149367948017748) (lf 778319) (lf 778319)) (node (lf 132507192074417) (lf 101165136805910) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2214731789) (lf 1008923970718318603) (lf 2214731789) (lf 2214731789)) (node (lf 132504104607919) (lf 8633941017687197483062) (lf 132504104607919) (lf 132504104607919)) (node (lf 53332287348821) (lf 8855491123045232099428) (lf 53332287348821) (lf 53332287348821)) (node (lf 2105565) (lf 1071944679626948640) (lf 2105565) (lf 2105565))) (node (node (lf 12416458903) (lf 100066027552796) (lf 12416458903) (lf 12416458903)) (node (lf 35738356260897) (lf 112163071557696) (lf 35738356260897) (lf 35738356260897)) (node (lf 140752589668512) (lf 8781442887394336833544) (lf 140752589668512) (lf 140752589668512)) (node (lf 3391779) (lf 1071984266475061296) (lf 3391779) (lf 3391779))) (node (node (lf 14966841503) (lf 1008900880973791272) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172896167501956) (lf 8634085142770878251080) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 109412288176133265261609034) (lf 7231916387398939181068) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3342681))) (node (node (node (lf 1368199) (lf 94564040146951) (lf 1368199) (lf 1368199)) (node (lf 11068532859376786292748) (lf 8265060173910305767468) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 7583932433) (lf 9150666041026793046100) (lf 7583932433) (lf 7583932433)) (node (lf 1007715) (lf 8781559988681230073878) (lf 1007715) (lf 1007715))) (node (node (lf 1204243) (lf 15033171979) (lf 1204243) (lf 1204243)) (node (lf 30239992635415) (lf 8412634131997808754742) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357895706) (lf 666609718919331852) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3318163) (lf 882806693175001126) (lf 3318163) (lf 3318163))) (node (node (lf 10671595675) (lf 900805693421453340) (lf 10671595675) (lf 10671595675)) (node (lf 141300197630113) (lf 1026926274868363328) (lf 141300197630113) (lf 141300197630113)) (node (lf 8634112179769926238370) (lf 74772696842248) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3457325) (lf 130854232637510) (lf 3457325) (lf 3457325))) (node (node (lf 123705863938193) (lf 109957203165224) (lf 123705863938193) (lf 123705863938193)) (node (lf 48933166948361) (lf 8634031101774372962380) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742797) (lf 1044946173620207628) (lf 7315742797) (lf 7315742797)) (lf 3424613))) (node (node (node (lf 81000833945388945089052676) (lf 900825487650652224) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3154468903) (lf 8412679162496524402732) (lf 3154468903) (lf 3154468903)) (node (lf 14430134419) (lf 9150639020528540401750) (lf 14430134419) (lf 14430134419)) (node (lf 8121147447) (lf 127555698114586) (lf 8121147447) (lf 8121147447))) (node (node (lf 1243039678052057092) (lf 774704900767809564) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1107989974220062870) (lf 117659958689846) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101304989) (lf 6493884492663606050824) (lf 15101304989) (lf 15101304989)) (node (lf 3326221) (lf 1044931881982099498) (lf 3326221) (lf 3326221))) (node (node (lf 88521223397517) (lf 954848888949997596) (lf 88521223397517) (lf 88521223397517)) (node (lf 1017928978064244931) (lf 9150639008433912496192) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 13208400238163494748198) (lf 666609715362562060) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3195205) (lf 909834882774548548) (lf 3195205) (lf 3195205))) (node (node (lf 15369347235) (lf 125351037190184) (lf 15369347235) (lf 15369347235)) (node (lf 113813212455107) (lf 13690945612) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906676941) (lf 882786896731209748) (lf 15906676941) (lf 15906676941)) (lf 3309935))))))
set_option maxRecDepth 524288 in
private def p37200 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c8640d8720a1d30384091470180520ef2051c0a321d21c0288cc1f30415445e14b8632a22b016c020806ca227168c03647078e0e028a888c4a717cd425e84b8080a21f036405c47138ffa1c4a886c63708cd1b8622186e0a217181c50b510980e64282883c7830dd11b8602980750dc243aa882c77b0ef20d2a881c49f0a4941ae13f906a8f2320743c85101851602e287fc2c5017143f60248094a113014c87e478781464224092470581461c04382881b10161ba43c390fd80ca00241e24fd79fae11aa87dc05f051a02e287cc3dd08c943de85181caa1e7068c03890f2a1cf014c87350f58f3a119238ec2e10e3943ce07282e1214143c605582d0a1df00c404050eb8876014c1b890eaa1db014c875c3d7078d43a640d879d08cd439e00480648e171c2c05150e580a604927eac52d1fa9438e37687a0a1c30aac15689d8a11b1c04051506da0da086a404c11d093519a641188090cd11c9e3938068a0ef0c0c17d47498a5a11aa38ec0530e3a1f3c3a482190022001c83b471d80a61bc438e908ca0fb093c16446d7802e028c83e86d68eaf1f3c3ab50df852218ca3c0c80b0f01437631f8fda8f1b1dcc3c650db8c7e0b4284bd09701451c0e38180a29fab028c2358fd50e0143661488646a1af42f41a550d581aa0b22869c3991f9d434685181c6a19f1bb437c50cd89ce11cc28584dca197142c653506380be418a11cc0730471432611890c78e9e20523a6c31f05520d2a371c6e30e9943163d387730dfd430e3ab87cf0df9430606a826d0591427606a826d213942fe0f38540a17b20443bb46df8dbe1e9a85dc28d044d42e634c90b78d76203c41188208e9f201c3a750b586c605141b350b3861a0b6a373c6e70f61418e1469062a163406429847c390461f0a857c2b10689204640988108e131c2405150ad81ea0b6a3d5c8230f5542ae08782daa1530c341b2508581a64212387c70f103a1baa853c4510a411d0606887408ea708ec051907d0ea542960f7857b043d1d164058744a1471cdc376c80b0dd9427e02b822f213d428602a80a3211204a284fc03300c51bde40e86f6a13b011c049509b8e86426640e8752a12f1c0440d86f4a10f012404b4741807a024a370c78d0dbf028c370870a8dab1d043a486d50dbe1ba43c59086a12b1c140515087a10e019a849c80b0f0d42462268524a11f039436e508d80c60014091508b8532017c17390628dbb1b74051471990161c62844c71910161c1236ec6dd0e0d1da636f8768a10f00241e350858312419a38ac81b0e2941a60318727814641a4374471b8ffa1c9a36ec6dd0e36048a839d0730e81420e0d08122a103050c16d507f90361d02391c81d0e451e0e40d8782a0fb2074381507b8e66072283cc0a705911d1e38d87fd0e8d41de091806320eb1c54839c81b0dd141c640e870ea0df1b7c3a447ed90461fb2836c74901461b7c38446d98db21c4407d506b83de0862834c81b0e01419e0228092a0cb017c14c906383e6089a830c3050d45417e02f829903e608a2402c6390dcb1b94402505d8742416e280849483f707ec33850598b4a1a82373c6e7102d415e09882fca0ab021c21b50538cf61a5a7d9c68b1f65414634586c906121a92813c6c5204d413e35c8346a09b04c425c504b9ff600b2824c2b1153d411e0fa804704154116087903e8ed720b43b55043816e148a820c1bf067540fe18882daa07b0764088818ea07711dc81cc503206f044424b46e38dc61dda81ac30d2067045c16d50318d1240be36487c1861e1a923d6c8130f591cae3e0882d0e5540b6025820aa0571ea4814c82d0f81409e2d086a0a04b036c16450238b5a1a823dac82d0f69408616382bf0171157e01380290abd407e35d88250dc61f7c2b2501d8526093280dc5010bfe0eb421650199022204c3ea50178cee13042378488a02b006c01483b6a02707d418e501186320c74807c1f5201b0a54126500b8d8e1aa2804c6c70d9616e2803c0a7015614823b6c81b0ed940161ea8d62800300240028001087a0f5425283c5024a400e3c490018ffa1c6a7ffc6750ad23ff635d87df102620927fdc1f70ce13fe6226840e9fef191c32882911feb114405c4ff381d612027f8c4fd08653fbe335866f096d3fb60d9851c9fd71b243544fe98d0e1a9a1bcc37706f219c27f3c4fd086d3f9605280ad03d53f8e05981ea9fc316e42d986870ce13f7e02d80d900d93f7602d83e300d93f6e06d835905a13f662328fd78f063f5640d879c8a3f04140fe802c89770a4431844b5897619b425a451b8a3e02d428d4fd388fa11fc7e74fd18d760d1441088230ee93f3e104820100593f3628286c29f9713ac35683f30bbe3f2626d86bb0f8220b440f4fc78d5a177c1f985c29f8b19cc34c85651f87203c3eec8230fb93f0612e8fbf8d761d7c40388269f7b180c7ddc4fd0d853ee633681b5036e0bea7dbc6ad09d60fcc2704fb58d8e3ece18586a49f6303c40b24c738cde19b42ca858f0536089a620cfb11882130c6394fb1898e13346144faf8ce6134434e469b8ce619fc34d4fad86420c8c5214fab92a60c7c4934fa988f211ec0164fa789ce1ab4285847309b53e967d284c709922caa7d2cb2709a22d427d1cfa31596134457b4fa3898e13245674fa1855a179c12e4f9f842608c234bc6730d2d3e7622c84611809) (ReplayFast.packedGroup 6 0xb2e16980a90595486e1978316a43314140488194a42f114425d52158fc2484e2a28564a42311bc25f848aa41f0c441b2520d8d921b0a905c4fb0d85482627d8494a40f1a2c2d386c50d45481614a833aa40717c4361520188a218c28ffc7df0fdd0efe2fc8650876b0ed400f83bea3fb012421291fb86ea0eda8fcc7b1104147de36386c2a3eb139c29851b58bba46d28f9c7ab0fba158c3318488a3e31ad435c806f00e647028f7c5a90aed47b61d6849aa3d71a4425e51e98d220bea8f3c3a723cb11dc24c51e3874e12728f0c6cb0a81477e3fa87f10b8947763378577009e0ddc1db51db88ee125a8ecc69102620bea8ebc247063947562a785ce8e5f1cbc41051d38f62205c34b51d18f5a122a8e7c6cd0d8547363e987d50f562044245865b0d2d472e08d849aa393154c2a8802ca36713cc8d951c7899a12241c08436a1ff0af487f51a589d2469285ed0bd068d47160ef81d10171470e408869aa3830ab413051bf861a0da28dec2470ba146ee85b8696a373091c18b51b783ea09328dac07500e646a28d9c07100de46c619091af838605e28d6d0cd0f8a46ae4088696a353151c2e251a78d9e1b0a8d2c47109c1468e02b878b212641bc84a800d04354686205840f06ea3f9a8cfc6f70f09019e1e3910700cd36f613e82891b79466e01b8055017e466c40e919d8e2a1bd28cdc17100f90cae13d8341065546662aa85cea32f09ec1a087090ee31dc419551958182105c01c8080a32713fc0ca5191806a0f4c1e38eb1a20e01926d2cda5083a3ac28c7c03d0129463630184348a7f02ac05490f90aaa18ba29cc53f0d7e14e28a8c07d22a207228c5cfeb201607aa7eec0d91fb943461a0819d21a146260d382e1024541b613f81ef20d9461e0618039083a02028a3c5f3228d46160df8522a25715748954f87887e10f47c351838a061b0a8c0d099047945fe27e842ca2fb0de41db435b86b61b0a8bdc28f01b60d4c164517988e2136a8bbc2cd0d9a0d928bac43f0fb145ce02e81bb017145c601883dd083a01948b7d0cf00fd45b632286c2a2d717d42ea51698a9e15da8b3c29105914596148863f05991c9616e833a8db3055c36c8724a2c70ccc05c51618bf63f328afc1bf1fe94576318862f0aaa17528adc47720b945662978464a2af0db41e251558c3a02e28a9c0e7026d454637b8734a29f0de41dd514d89ea1aea8a5c45121f1452617a86709feb0a747fa51478a9e17528a2c5f10ba9450e2b58670a283107403f513f8a5e072289ec1250e8e087a00bd001002d44ee01583b8a26f1f6438586e90f1a44da89ccffb041544de03380090789444e09287150e1904a62538128a0f71f6483d50f9853a18c2879c7090f9e1852877c6ed00cd3e8606383e11f4143b61b683c6a1d3025c282818ea1cb17d436150c39ffa158a852c5730775425e38680faa11b1d5c11d506d80fa430c11d50058d761de41a34fad89fa07aa138c04704e210ac04b4fab834a1f627d0c6370882119a416c29d067520ae36286a8905301bc84b482780ae41b236ac0590da9147e089851e904b032487c4749887e1d22411c28521e5207e02c90a4903b066c874481b80b6444a409c19b21c9202e21e90ec900f01bc877480187c24012033c05300cd018e029806280cb014c032406980a601a22e3c6ab0b8d170e35585c28b8b1aac2e245c18d5617022dfc6ab0b7d138e35684e289bf1ab426f44db8d5a136a2b3c6750acd055e03881568433015c10c408180de020211dc07304750566038815882b701c40ad43c780b20f1a03ec06f00f90fee03a83fa878b01641e243cb80b20f2a1e4c0590791087602b821c843f015c10f421b80ae086a094c0550251049602a8124824f0154093412380aa048a1fcc07507f101fe037807e810701bc041448f8cee123a246c6770919122e33b848a847b01cc11e43fd80ea0ff234cc6730d31138635684e089bb1ab426e469d8ce61a72244c67709111ffe7d68faa8ffb0c7c7d045698cea15a22b1c6750ac5159633a85648fbf204c3ef47f99046207a0f8c82303e11d6e411875a8e5b208c39647bb90161eea388c80b0e211f6640d908c8da7206c369478f90361fe23bdc81b0f1d1de63bd87788ec31dec3b047518ef61d42398c77b0e611f5e3ec87d68f931f643e447b18fb21ec23cdc7d90f351cbe3ec872e8fe3201c3f847e9900e1fa23ccc8070f311f8640387e08fd720b43f547e7905a1f9a3b9c77310011f463b987d08f7f1dcc3df47a78ee61e9a3e7c7cf0ffd1f363fe87cc8f7b1ff43de47398ffa1ce236dc81d0db51dfe40e877e8d7720ac35d482190521aea40fc8210d751fde40f86ba8feb209c35d473f904a1aea2f7c7f50bdd1b6e3fb85ee83e31cfc0f840178db6005a369c6d3002d4346062805321a141ae02b906aa26b0394841c055210540f6281903ca177017c85d50cd8d5a4332899c6890d49408e36290229fbb013c7ee422780be089a115c05f045508a602f8228845b017c116413780ba04da036c05b00d944c634390269fbf01047ef512f8e6e071a896c5ff0d8543468688062a257156c01651298da21b0a3afc8070ebd427e063909ea24f1b3c7dd46a18d121a82892c6030859448e2b983b88edf1c643b751218bee09ca3b8c7cf0ee1447e35f8362a23b04ec16d47958ee61e5288dc3950859)) (q (ReplayFast.packedGroup 6 0x357403a8801087645b469d8279019e1e1c0cd81a11a3e4b8c68d407d80b6017407a80ad004201f468281591a3605940bf814a82b3016c02e8d1701ea01f468280e10162029400c81a1024a1c5c3918159012a024c301816f031609c4454849d25d635740ad86c31ac214d47f642718c06017425a86c306ba14d47f2418b80b610a41ed8d5482df016c02e80f50295056602d805d1a2e03840d081250e2e41c4391807d1a0a03d4058816701fa056401d8d5525d6357426c8d610296029413880b1015a062c36185350a4101f602d805d1a2e038403e8d1b0342444c0b7407d806e016c02e8d1701c2017c69480af015a00840b2816701fa1c3438887150df246240928d510136066c18a807d1a3e34d4127825324d634ea9a1c05b00ba345c24f8d5f09464d0c6b0416f806e05bc07e5343816202b42925331804a006427d93309ac7140423b849a9ab7358c1e78d5aa683190c7ed533f879e350a99ec68d0b294cee40a869ca2db0d6c8b693288dbf1b7c23453398a16231a997c67d0d2d343698c82d91a19380625388c69a1f031c11782790fb21e1c374800500c5343668683d707c23802686c05b1a1e343298cd32f07ae4c6299ac3d707aa4cd299bcf7b07be3e3a99ac05b1ad1220644082ad11694cce1f08f2ea66313f41db532f80b635141ea8d48a65b17f4361532b8336072a994c0af014a0b42944c4e925114c9e0128019077617fc1db530780be4c1c776532587c23e3a687c3d51a1d4c8e3c49093200242540058124a643148425a531f8a8e17742b2531d8cde19ac25c471d8a8a158a2cbc2850e39164e2cb866b0b254c6e28091daa6330f847ac531787ba0f847bc51ed88ee14048f6530fa61e016c9808d60a62b180c0488436a627009400c85fb0bf20ee2988c33b1aa520262818808a4cf068493350a5804a0064852530f87aa4c04422530b8bf617c4204487791863512439c87710e5019e00a800700cd4c0e2fc85768eff00d403283930efe1baa95cc5eb0ad13e36161836890ef118443b48d9a6062102461c3d707ba3d3a424d19f00fd0c2634583092571211602d8d6707ae3e3241fd301107d210e2378488907f20fc1888f66907f017402d88c3108a4c0425a8843097e1314420883d07da0f9c2d683a11092117441f48c3a61e0c3c36486a50d0e44cc98690352616230c46c84bf26054c3e02e805b062205440a7810f1fc94c36345830525f54c2e02f93011dcd4c26158834aa3230db48c8530780be016c1ea83e11a514c1698284bf0996222a982c88f098222f2981c8b1042621ba46cc87304262362461c8c310e2084c4215301816202b429052ff845e3c7a7adcf5b0af63dba97ec26705914bee02f805d05f94be62a68594a5ef08bc78c52f58dde1e241eb90888b9b172c2e6858e8657067419546d58daa086a979c36d07a20f12978c993098e2692877c46521de1e82977c01f004a00ac7d484988f271e043c952ed815602a431952eb884a4ba61ba8406a5cf07ec11352e581263f3404b415b89b2056a971c0d302fe024a970c47d25bf0df4338464f84fe087a325c64b0d7a193a96ec0d100d94b6e85e869c8f8f1fc43e352d9901e1f742b1472b8e5605e296bc47725ab1a4433852d388f20ee2968c30305b54b3e0d89234a59b0e248f952af8a9a4aba965c79b0fc547ee2bb804f23f54b2630385490b7d4b1e301809104e54b161cc83ab00591c0600d8700a58717ac18f92c18552099295fc04901314af67658ee30b7a3baa95dc2131dd14ae636486a287d70e9c1f552b79c5a3b341708f14a56b19cc26884f323754ace2de8edaa56313f436790e4a55f167c2bb52ad81ea122a955c4150826363a954c6870d454a9e0f38368a54b079c1b252a38f621222950c5f90d854a7e1f98fa6a53b1414219529b8c36192294cc67f1f894a5e34684b8a52b13ec8ed52938c2e1f3c38452918d761cc40bd528f8ce642e2946c5470ac94a2e1f984daa51311c4245528787e617122c0c5810ce1201640287f4a50b1fc42e0515da2ba174a85fc6cf217d4a0e7ef8368a5031ec440b869aa19f00c403290cf100d49fe373848aa3a3474439f51f9a3f2122293ec6730d2e203c93dc7dd0ff2197c2b2527990321a6293bc29303f208a283ad075024542ee06d927503e642ec347828d05920d4c16d813905f549d6146926ea4e73e9c263850b0f861f4c298527180e609dc384526f83e608a2936c37708ee0ef42cf83b6a4d7036c1ac82c8a4d315ec1e4526781ca1e1a932c075088a1f62931c2850356425275ad2630a5214bc75a52639f0214b4759526181b6497e0d880b8a4bb036c0d980b8a4b70f747a952598be2173a6fdcdcf006e37ea92bc5e3242549562a38fc4a4a713a423884dca4a315a4927cfc30d31493602e84b4a06f13fc23b9036a497151c2b15249809e453a923c415082635f2922c673216f1a6c18f90b6a4870c7c1568fd0a48318e43728814a47f3ac41e245d78bae17d4203523d89aa1efc379523b8062105403f43f989b20fe23acc7730eb1055e0d080e502ad48e614782c8a46f0a3c19d5235852a02e2919c5f50ba148c614c8226a45f03840728d6e8f0f01543c3522d809e00b2915c55724531a3c3385227815602a431752258582180c911c08904e548860da80ed026d487e192921d846e0c5a169c0d5012d) (q (ReplayFast.packedGroup 6 0x19fc85c53a7804a4e9a9d8c47d0059435e86b8696a35317748d453af826212d29d6c15523494eae1c09314a753073c05c53a78162103a8e3c505101e1eac8e353a58d56152433d8669272d4cce24686558f621f8a329d3330ca619542e287c709c14cce3fb91df20524cca9d1c37d06ea15da9d0c47f005912ce337866b09654e7e1d192aea73b0bec9cdc1b501da0592815cfa7205648429ccc4c323754e5e4078698a72b1fe4407869ca7274b8420753918d1212ca9c7ce910a5a3c7a5ccc4c709a22e629c6c02d271711fc338538988e246948158488a70f47cc4075385819e028a92dd25b1a914e0e365853c891f13342475153a2a605429c0c5dd24a94db62ee854726d94dfe3038c569f5f205c7d7537da3a612229bdc04f086d4de626584bf175d0e961d28436a6ef070c9bad0bd0d354dce2d483a307d14dc61618d3487630ec421b51df8d56477a9b7c5e30d754db62e291ff0ac94dae2ed8cc4a6d3132c2668bc4a6cf132c2668bcca6cb203c34b5363852e192a9b0c1c302ed4d7e2628c269767132c26684bf17654d760d681eaa6b7334c2f18cc0a6b30a5c3175357898e46ea877c0c921dd454605f9150a03b032480e4d1f889e347a97ac0c925e9498e02b9262a6ab03140e446e181921b82988c0db262149362ee924c895b19f4256415b834a056a934c44b24d145060619140a4c30a3c93053538d9619429a8c5fb0ca145c606191708e9303343a4481f8506207a6b5c04f1ad534160dc8d04a69f06e40b2534da52a03f20acc03702b14c562829314a6971b347c653498bba492a964c5db25914d1e0df882ca42313bc908481d80aa2072403c0bd100d47562f991d4a68b1b1c8995343821e4b4296ec03d25b94d060dc8fb0a66f15242e253358af6019a999c66309c14cc6228829701714c9e18a8366a64b204434c531983e6089a98bc5eb24254c4e146822c8e0b1c14001800f247d4c461ac81eaa61f07cc11553078bc6158a2ebc5d70ba14c160638066a5c71ba403250d1806643428a9d15302a51b5622782970b9618b2033c0670da94b66228927d837e1482327c1ef0c9d25b6274896ca49b0e34925518fa31e49342f285e3181549368c78cbf0bd2305a8c7c5db0bbe1774606518994ea179c62c44ad898611bc256496d89ee13d44b6516d89f6125a340c6810cfa3342889c0db0a7143761eb9336a14b2f243038bcea13f1a3c2a6858ea0e303641684c55863a099c808480198aa20046b44c5587ae4c92609cc55071a304a7fac05b01a23fd280ec3e10a5e11aa7d6c0d1231d380648b8921071a24626b5c2670ae635960fa820a9ac3030c22088289abb19c41bc8d538ab200b26a8c4ef099a49f269ac6cd0c99347e2e5840e9a1b07e480e4d05889a148245ec5f50ab6100c2e7470f87720ef41e6848300ca1c3c08048ab89fe1b2c996462b83760cea314c629016e18aa454c28d0451226e024809290e717a42b148458cf6151496c8698906320c445584c7115120c626684c3117901f62f48fc480a301f402883d700ba016c1ea8d188e4b14140ca470d8a02126a231c4e908e2122217fc80f09d211c417f445b84721d5c938442b869a0cea17fc7ab0911014603e83d700a103f605880ad00ba4c82028c07d07aa343407a805d00b6052c98c807d1a1a0f3402d9335079e10f46ac845b05fe4cc4215870d08c6038402d805102461b7438b806f00ea000c8388d091aca109407e470d80b602bc0678d3d268245b2231c3cd00b601f41e78d5905fe4cc468680f5016202b40d488451a3e1c32215c05b00fa4c6468680e1087a20c402f8d2d015e02b416e82e126210bfe056805b1a1a03d498c80e100fa4cd421e83cf1ab20bfc6a98831015e1c9498c807d266a016c1e78d591a1a038421e8831085602b405281eb10e6116c02886dd03524c3a22dc05f00b634b40578279050e34f486e8d6a8857016c231845b0186033c44d8d091a7a3414215916c85ff016c05680a5106207ac439805f1a5a0144192828505c2069c17f86dd08c6116c067889b1a7a34148b6487380de01c4684817f1a3920c602f805b1a5a01441ac834f1a7a354c13c80cf05c2069c36e830710610bfe1e6805f00ba1b049939313092e21cc33682fe9a3f4c9c8ed85248e1b01f402d86c30a6a49347008d66859f01740a7416f835203fe253812480fb343402e807d00b603d40a7407d82de01f416793331a3e343407f807c81fb02940128019012a0edc0b380fc81ff4c9438680e100660f34983909f0dd641c4852848301fd1c3602e870c9a3f4c5c03e4d1b855a0c7c1a542cf9a360d641e680af26824cdc05780a5004a006498982cf0c0618041dc4d1b9a364c941e680250032448c98b4d1b86b234148b693249a0b02b405285051f591c361f08e5881fb120c07e416f82de3432138c05d00b6052a03ec05b1a1a35149a1807c82b305c40ac418b84d2024a0acc0bf00fd01f602d8d5f00b60f3405680a5004a006403e84830996121c2678d55076e05640b7818b09fa07ac18988da83174c9c361835d1fca14d4363924d118905661e6807d0906009400c805b090e35541db9327099e132c02e8d1701c214140ac818b01ea06520c5c6c30316142492681dd2609062e02d8d610a6a20fc46d4159879a009400c83b70a0a4c9c02f805b1a52017468b91fd0122) (ReplayFast.packedGroup 6 0x22245ec904528f2536c33b904529be115c59f8c2114d60c7c9db54df8cee2f54a6493b6a9bb055480854dba95e318c53d8ba9169e19cc26890b729b34d0c57954d7a16e4d0c58254d597fe115c5dc54d388c2307aa68c2ad1009533e18282daa9970804a658fcea99b40a426e54cba61a310aa64cb33063e295a621c02d188602bca1a54c796d20c7c548431386263faa597c45d08ae2cbaa62c0490325481618e92050631530e1568638a983181c65654bf83e61652a5ecc072952323aa5dc44d0811474e33e91d3202d52e61c29016a96f15349ec51ef8bf247baa5ac65b23754e660fa948a97eb19f49cc4bd997ea2f62a59c67f23a6118aa58c38508c552bea5785ed0bbe29d2a57cbdf0bc22962a56c18f0326034c04b54aba34a30841f98cd6a95311c47db4c2f803a00ac1db4b35870a31d2594cb29070a2cd25eccbd909e2139c5eb4bd997b213ac61754a78cb647e29dbcbf528f252249db549d8a9a48a29dbc7f926fa203c9db54798d5651e29becbf51786323c8c484cf28412a5654a85df0bc2297a54acc030bda2a528c4cc07070a2f0a2a9c5530aa25272333d1890bb6178453b465d8cce19749be54a58bce5142a50c67f0cf62bb21d8c5050bfe02341d85495988a13445d4538985560972586cb0d09962b4a5d9cbb3168549ce33d8c569f330aa41a24bb389a22c925cccae9099e2b3a449ccd70bc22ac2448c89317662e64448448f89de123a63ac4e92711308e762852d1f31224e6118c751125310ea50949c9847308c62184c9173931d626184cf1755224e5e084c118e9224661584c5174d223633f867b16312226822948307660e9c1cf83ad0a0604741009495293a070402888891122223c449888d09e2476c1f99273111540f62818111207a421c0c954a38d7a15daa50c0af0499527e0d8818ea93b00b4a4dc16120195266055851ca92f0ab43ae5495832a063c8438161014a00b2756cead0a5a3dca560c1d9032a03440a54abf95822afc9648abca92719fc33e8ab6a92302dc05582cca91f1ab43558c9896c71ab43558b62a91b13c42738adaa9170a2c1265489a912177c2f08a6aa9132aac2f68c1aa8df51bc2f085db155d51aea3585df0bc2176c533508f80aa423aa43d487192e178454654878bb6179c5455471a8e217842ed8aaca90b16743534a2d8bc2176c51654838a06044424e4f639ec63d5420b8dcca903176c2f08a96a8ff06fc18c539f8bfe4e7aa3ec5ff1f9951ee58084eb15b91d763ae8777068a0d2c19281c1062e065411b807704c10d2619281c1069151e63568c9aa8ef330c1c68c1aa8431ab4a1054758ff21dd41a55473864a3f42a38ccd30bce2aa2a37ccd50bce2aaaa35d46b182e17b4553546d89e613c44ba546b8bca179c5324cbf997e179c2f18a9ca8d319fc58e4cbf997e17ac553546789e2139c5fc546589e6139c4cf5463955617ac661536189e64d82a30c47309b5517e27884e717ed323664684eb09ce3012646cc8d09e22ff2a2ec68f0ab219c2a0ad41501d20c72a2dc501011a51661d78436a01b0c748068318a8af30042758c88a8ab139c48454539292139c4a554518ce646eaa27c381093551361c0924e9f873f0c34b544b8bf215342cd8576a89319ec60a54478d1a19c2a09c5dd2825511619b8316a887113c3255441a88213c42798970966f510c59b84f91295510e27884f31285510660084f9134950fea1f8c0709f226a2a1fc4f109e625eaa1ec2a91fa14ff62fc93fca87730ec2758be4a873177c2ee8bdaa6e317f49b85437a86e139c2768980a86f30bc279897ea86b0cec18b54338c0a0a7c326524f8bba493c92554318bd61fe2a17d24b25474a8c3f1542d89fe4f52a15c47118d711bc635542789ee509a82ac50520a94f1e9e38696a8530e348fc542789d213bc4cd542589d213d45ff54238fbe1ddaa10c47123f1507e33d8c94a83b0e348f9541b863e20825fac4e909ea13bc5fa541989d213bc647540d8d8a5032a0bc4cd160d505618e93cf02c9504e2f08a3ca823113c323540f89fa14da8d4c237235150362d686a8a81713bc49c47e78fce2032a04c5450cf63f1286cd0d90ca1437e86f8650a80f1a3c17e51f98cee47e2a02c325062d500e267869aa803168c32352cb88424b2c2b153ff8c0a193204cc04701314fde9fb873ea5bf0dec96f53fd8d8a169c32353fb8b36164c325909f20c54fe626184cd18dd4fbe2ee93eea7ef1f7c92653f5853e19429f9c32f06314fc69f885eb0bd229929f8ca9d0bda302a9f7c5e10bbe2982131cfbf04c54fb603d88210f3610829f5d3eb27da25a42788980a7db13cc27c8bd8a7d713d427784f712dd4fa60238094a7cf262c27c8be2a7cb070c80251af8e621de40e18321063a0c5c0aa8325235e0d2403b829f04e54f8e2ef85dd181d4f8633e8b5aa7bf168c2c953dd8386435a9edc44f0c994f66346858ea7af0f9402183eca7ab059418e53d38bba1fe29e8c4c313214f3e19c8316a79b0c5c0db8164a7971aac2a385dd203d4f2609c84b4a78f203c3e18fa6a78b1a1c2cc53c38156103a9e0c68d0b314efe05a833aa03314c480c8696a39714041d791caa77b1fbc3ef924a912b014444a53bb80a2224a43fc05110fd4d5e33e9356a773178c9ca51c7899a471c34e53b7899a1a729dac66709c14ece1d19314a173)))) (q (q (ReplayFast.packedGroup 6 0x2a162f58547253219d4a0d8ab68ebb131c8d646d3823a140c1d88a03071e2a445b494c719360aa43ae4669a6920fcc3ed902909bd0fde08e82db061a4114808948f2a26055433a83f719322dfc55484e7063e1fdc81490cd207631fa1fbd04507ee139c64f43f78a8e4114a89901102aa19d42b293cb0fb640a41fb90cd20762d6418f8a8487ef2d9c18f8a8e871f1774a3142d79126543c1d894d929e64d0c26694790ce60b5c5558b81163a518c85b42d7899a51e42ee93a7202205542a384cd28f219cc0b394c708e2548c18f886910da28bc33f869b2356203c3e287ab0cd24694245846305aa0b5c1fb838f0da6425aa91c4cd0bba2b1433f9504a9b32d3c339950728f253cc53d831f0ff2203ca6c95218cfe1a62a87d50f2a3f41141d88cc8aa1f4114a878cb4aa3b17ec21b551b8eb61dd2a87c8932a1d54661558234aa2f11f42ab9446aa2b11f491555138bd61774554550fa08a2ac4822950f19ae13bc33a941b170d54463669160aa1f4114631550d8cfe4942925c5eb2495542e33a8fd0a497492c3fe533b8fc24ceaa84c54725314ef69de85c0aa07540c34e445b84ee116a9fbc6750d564fdaa83c5eb0bba29d2a82c6972a07203c946c7dd2519540618f8a20a9ff195492654fd8fca1d447cf54fb860a53e62d28fe8a8335064622549b804e526aa71cc45234a323a3aed4e30eb953de08c94f5811a1c92a60d4c119654fc62ec8fcd27e153ce27784e7187553c61c48be4a9df0aa412e50238d12408aa76c04b223153ae1588638a9d30fc4156831f0cea1aec3b0826500ee1fd43f09349070210ba65fccbf0bb617842ee8a9e8b83151c2e0524ba9ce4a327fec6ab1ffa492aa73c7610fc930c627784e718615396265838908c5538e3ef928ca9c31ab43558c96a50b1fd42a39284a9bf1524341860729bb084c2be54d78742520a28ec44d0a3946a65af831f151131d681490cc8fe30fcc1c6846318ea1ebc0aa87f123520c72a65c379077153261c69420a7df4fbc9f854bda0521f6aa55c675279551ce1c68463283f19542b4541b863e4f2a6eac3851efe10546ea53b78d561784a0d53a78cee13bc9ca51ad8cfa46b28e1c2a90d763f443b090d3864a487412e48e985523e7a444c47d1f9d19761588a308aa71dd43a643b18cba0ec428283a30bfe434c8e183b191d219741d888dd0aa50ec64448bd911d20ec43398c4519664e9c4498b72a74f2a6c6578a9528f20ab418f87f7205252f40aa9473063123a632e88e90a0a0e8c2ff90d311d2470ea3e83b10d2a224c36848ef88fa0dfa474c3b10cba22245ec88e9238623bc2a951c3a8f251ac62e8aab099a470c4498b80a38719cc85b9343163923a644483b10cba470c2a9901102aa234c45288b907e61334a548c750f8a0e048d5944b0cf623a28e1c88917b20ec4a3c946b238630ec54884cd274e224c5b453a78ce6535a8e1c88917b20ec4a3c91c326cf507c5f251c391261334a358673238629ac59f90b726862b8a8e1c4cd20220554a5487c510221a721d8d3b707623ebe8228cb487630ec4449c30d21550ec632e88930a0a0e8ca3e83b10bfe3ebc36890d3885a4e9c2a94faf8b5640442bb816102be1544a65489389ce51e44449489208a2e1c5588c63063e19dc3fb902929ba52aa2a9c2090aa640448f7816121a519764498c9b2386224c822865d111232bc62e8bcf29924d9c60d838508c61ec47d751c39126411466b48938cba470c5dc8c8f112651f436684611939224e5ff845d11263272a69c2ab0c714ede8228c9ea387411432e8889276e470ca3e86cd2992281c54d8bc3188a32cc15584cf0d3a203c40a87ab0e9e118c1ee8234a99351f436685ff11125324a69846118c1536e23e8670a9a711c444485ff2992139c268937da6fa1a72a64c5051752133434e880f0f561f0ca6f51c3a08a19749db88892386301c5e18c4507e60e14267846318ea1ec40aa881727e61a6c58751c39112411432e93b72386224c22b94d2a83f117463051c397522e5c266845d17a61b342fc86c3202206140aa82db29520c043e291c315a94ede65a8bd508ae3084a3e86cd275b118466c537d901e4b063d5848b24e703d485948938d9a17e43619011030a42ca32ec8890cba311432e8caf0cba41149be9479191e51f436884e9196a2a6c5e18b7329b61784267859b29c11976444865d18ba1974822937d28f2222461d947d0da222242738c6314f62ea45a794db0bc2134418f859b24e6514232ed04526fa197464d936709de51f436885ff0a0a11c466b8b81179e2aaca6d859b199a284c33d90532356203c3bb87c50f561d34231848b03820e0407a818f275a10b2435c3f123491976277904526fa51f436894790cba327c5b48bb915221334a6d85e1063e166ca0f94508cbb13bc96088930bc2133443594c90b361972960c4ef0bfe141496084cd276e536c2cd94e116fa19ec82991ab101e1f143d594dfa9be118aa70c6770cba0c7c9ca465d88e219dc2ff8505154a19ec8d593a50f8a1974a6fc381085a40449d6c3f12759536e02894c98bfe40440b082090aa615dc1ce8fcea76f19dca64873f284246ac1c0867b28962f22960c4ef0cee17fc2828b8717aa2ac4265831f28421aec1c08761086e01dc9608a18a6fb22249db8c45276e2a548228cb515362dcc18f937ca76f) (ReplayFast.packedGroup 6 0x17b485b4c6b991e31148c48462987330ac6358c3893c315ec8c8415d82ba0e7c1d685f92836012410282d7210e153c05280ab080e1754125947682bb47f42fc941b040a0b5c2a791d50c3a187c2ea857321aa1afc85590c105ae092c02482d913c20edc043889502b9278696e839d210e029c0698521100250ec4f04b2b95922b3c2668ad293c3308c79d89e116560aa45265421863e17b4a1050d58ca2436486a55278bda0992a91c19b0f0d53ce154825aa83353cca0c551f93ee118c501550b821200b2525ca4d099a292a54cca551532132c53c53a58ce64e92a74ca5708ae29aa41ec0511079536614d82289a1f015c68754d588ae2f520e7c52f1d39057601680b9039e05740c754c98962052a99cc8dd2672234aa5acd4d1e4208bc77454958d224e2aa3bc5031f5200b40858496a87751dca1d9494a9372f541c28c62a92f2ccc59f8385169d415e34890569767203c3d58b0d08c62ea45f2845718892c36a6a8c8e95e32c345784b7197662cc45a684cb16e12ece5d984cf099a2caaa3bcbd518c6132c65a543b899e13345e142ff970e2df45a78b6905fe414aa12cf471e3a0d04751470580b21c1294ec09125394ea6075867083b307649d454058cfa19ec63d53f785220b428b1c33122c54fc61098232a4a713fc8d342c1810a0b0413951a1a84a50ea8b0c6cb09fe544a81bc019004a016c1de83e6871f224c9a1838e87630ec47f8438f85ae50a41c743b1a3420ffc7fc438f87620e3a5fed44d09390ec616b903727ed0e3e5fe8cbf05ae13fc1d8838f03ba043c0c7820b02be00ac9f880b7081e150435e842d07025434517438f85ae2ff465f93f7076213fca0285390a821424a6c85170d7a48140aa810f041600ac207842d070215a465f82d709fe1f6c3ef9029071e494c5a7916118c1512659284c9168150d61c48ffca76f48840a54bfd97fa0b5ca0290450a72318c28494d9240a335c0aa8ab10cea327c274847109ba1f249db8b86a80b077416b53f785ae4fdc29c94d90a4a02dc9f853f785ae13fc0e8920502fe4fc405b85250a6e1af48d08432a7e30cec9dcd1b7062d492e33f8b1ea35748840c7505d89fe0e8482e849d08f246ac35e8437085a06247fc8538a35713fc2a0853703123fe42175161863e525a42bc05110ad32660a183e6992f02a4053833a8693224c1a4934317fb0474808815f29360b5c81b84ff22da127464b8479009e2ff264bc2d71887077429c4bfd8a4a310c05b81f528691fc644686968693224c3f8834917fa3172618c4e909ea2fe25fec2d70d9645849f88aab17020c7ca128c9b28ee50821a4c7f106922ff416b86cb22c230c49dc85dd0d5619d418f8c97193213a4a10873f07020e248d59449172e46ee2d183e499330c7c5ff8c978bba13d49fb4c3185ae1b2c8b091bb16d12ff63f88bfd0691305e19c80b897fb0b5c5a78c3b14f61b2c8b0943b063e1b2c8b085470bba1aac33a93b70f922f941f991df046e0c740aa94b509c12dfe33f924e951b1aac62e47f1997e0d246188bfd284a492c5bf87f1182e2a9ca648c968fe32a343f88c1e951b2fec546831f27ed2dfea3c8b7f19324ee654887f114d5492e5b48b8123771fc459f4bfda8f230c4a1d8bfc986330c48dd9503279546ee8dd924b19aa46ec9258aaf2376492c33a82d7276e0c7c3e48c9d2a465082925d24b16ff2aaca3c8b7ea49751e416b8c99152211c4a1783810d3a203c3e1951ea377540c5c04c99863e492c1568237280a542a618d50318b92ff653d8b4f18c22dfe18f867527712aa61c691ba86930d249f795272a5253a45548c9908e22dfca478bfd186153a61a4952729d254a6631952785ae549627f86c72a2707742a04349a08a0d225bfc2d703c31b3c0f084ff0a810d26449948f2a2619d416b8c6306922aa45bf8c99063e13a43fb94212052548e1c0951fa022543e23884e909fe055426e91a50a120fc429c817f085d0d2616b942918c6327c2388348a9d3327c3f88c20a9930c7ca6454d982be51faa66d4cd0fed531e3d592aca8c7539c132545d85ae506e365941aa8531b2c8b0541b89fe1b0a1a4cab1170e0c7ca4795130cea0b5c27f8cd9055a327c27493b70ff21ec43e48775091603d41a4815529d213829e5cc9b09d2317295cc389285d4a66055852497fb2ff427484eb17c52ff661c84f517f946ee1c48b94a3530e1c95c4c3198b62dfc60c831f28510d2618c8349031d30ae238847318550ec608c808d03ba1c9216bc2d70762329c1d882d71986224c8d491bb20760b5c1d88c30a37746ec81d91a8a3774a6416b83b10d562a8c2f0934327962c5c33f86732376133462753cb96f20c7c55151a985ae0ec48d484e7192546a694c86ab05ae0ec4808815523524e9c99d8c78a74f17845515357898e309299dc67326ad46a68d4875d16a60c7c53f529985ae547a8d6c6cd20420da22dfc5bf0f8e137a85cc4eb1805425e34686711aa7155c6a94faf898631da542d45d00590b5e16b8caf150a0b5c9a18a8f161d31fe1cd849a96cf013c1dc8b598056082a542c2d71f5d29b62ee8fc494474cec2b243f7898e133453642d785ae047416d830d07ed0e3e1c78c9b2a122c12369c5dd2a090fde1fb901102aa1b4c35684e70eba4d0c81d8a851502288c547c5dd2a112a1633a85eb150a2d5457d831f2171)) (q (ReplayFast.packedGroup 6 0x4cbaacac43b08cd564e36386a0ab231a24353558f805a041416d482b862220aaac6c5570b290976181825d23d1562e08b8498ab13047416d558785c60b940d38124ab0b11342035583821e2b02906c5f5241956067d48494aaff4f6c30e85ceaafb11fc25c557b86020b6aabcc5470fc215921b3c2c30d9a0d9a9cac67309f20c849ca5577809e54ba8f4c30323d14a1633a9284aaeb17f48e755738af63d72982c2792609330666085e9183155c6124823f05ad4436067910caadf060c0b2556d88924bcaab5c43d094a4bca9aac44306e20f128cec52b033e4d52243c0ed269d0d5e1ab86c2825306a4094439186da0f442438390903b05648ce881ca6b3172c9ac55698a9e1742ab3cee505c23d1aab2c555237911d607084750955558e34888c6aac33d342bd8f42aabf172c204555d874e47baaadc4ef099a4062aaccd250af6351293fd27f0d2d555e2538812aaab17f436682c30c9146f62fb91bca86f0e9c95748db893e20c445b84bf11b54d861909360a5eb10f497a4b998a122e626d3c5f11b4d17062ee85c0a647509ca1b4ff5837e3fd27dac68b1f691c3e019870e8dbb015436e5197833a465a218c055264510be21886c1085d48fe1ee803500c9204e97a83d72002204c0098005247d554e020904aa86319d4a18527b8cea49eaaa8c4eb0e7d553e3ee8568aa9b1dcc30c554b85623f42a5cc4f529710ede02683b6863708fc18d50bda17a1a62aa4c29124b9551e0e184f30a61437e86f8646aa8b551466985e5183155162ed85df1839550e024804d0319550686e8d68aa7f0bac338553d8cda03ca94dc02d0206058423f929aaa77034404b55398aa20e7c2bb55378d2212e22c6c58d0ce154c6238848c96571a3c2ca4af196562bc20aec20502b953a60758192a9b7146c229549b836206329ddc02d02c20c6294dc12b01e5223e34894da91170c640d8920484bb07cc82b415d82ba09742fc949b023a476ca0d929b2776014444784c71115526e8b0943b02b9512630f8f870c992c9ea2484c3099e2c9aa10c06d02954e2e1e08c8682bb05742fc941a82bb22540ae929b84ba047494d8f0507660804a3b529b9e0a126c23d8fce9e0b0e7c23c849a9b4f186c2e842ff8bda178459d415d84ba057417f93bb05ae369ca25861b041208048ea90792a5d369e4498b87156228645ea8cb504ba05746d385f9086e0aa42b98f3b1fbe20026d3cc6309de369a5d9c68d27152c367828f1d04a6372a320d2ed0c950bfe16b864105fe166c30d864a85ff225412e85f90a9e057483c820905fe15dc10083812a5e00b421983790cf22ecc34b42ff8412057412e9079112622542fc86c30a9e18f434e85d123aa092c1f8802d08060dec17f86712536153c4448b0ca5374d0c34950b78a423414a3f507982c204240c946418c820b5a7b9c0b72a71190612e889302ba17e42a786411f0e409416480a50866100c0c88f7303293e1e14582910ba13dce0748fce8c83153c2fc86c30c8a190443fd1fb23a9097612e8181112621fa6d3c2ff29363e1a12ed3430d7e097427f82d71d5a1414281889302ba043c0c6815f1b4d3ab62fc859b2535369ea9b85210bf2194432685730c3e0cec18b85cb28760bfc6d38c45180e37545e14da79ee63ab4a74907906820aa46d38eb3083a27aa83cc52d1d31215e059907884bb224c12e828f2a620b2212ec8930a0a139427f82d70a060c5c0fa828b05920294055953b26860c640b0802d0a9e0a7c2fc825d23aa186c31f91dd0aee19c41c0867928760bfc42b8f87956230846319421193d215e3398697101e20543d5874f1f0e215c356846314f642dc5f2485794063e7c64a425d862e08dc2a785f907e247ec1bd859b0ce219e4a1d831902aa0bfc12e880f0d2e215a12ec75b0f8654f4a9f831f0bda0972a9fcbe5234a2ffaa9eca7b234a2a42a9dc54f0bf2007c02784070aee18fc8ea553981560b228a0c039228154de2fc861d27b64752a9acd6722e23e02a99cd671de608bc79c552f86ea00b2a96c12500161f620aec89302b9526ea4d8c20a5ab115c52b4f87960a118c5794b99888a3e1a59ac5bd047520f61bd840682bb057441e8503023a126c23c847b112a3f3a43fd52f063120f62fc815d283621fca1d883c96572e642688b2a9113222496a487f8bf2506c2bb82050a9e0b5a41ec2050bf2506c0ae944b05ae153ca96815502c2061c361863d0ba2475411b83f1107a4eec7e788bd10af2f546318c21166a327a41ec2d723aa0fc403b869d101e1d6c41e8fcf117a0bfc9a18b0c907b215c41e887f29e70c7ca79552d863254b4a97c1b126864812a96c5f928360b5c18c82092a5a4eeca974889a92a2222a96c5f928360b5c18c832504121a7440c87792a5a54bea97863d2a624b92a97c201041254bc04b9531a686325aa97c505117a542c0c7552d90ae20f443f8f99863e3e62a95cd491e3a08bc7725299814e4a62a94c10f029d535624080eb05b547a6098905723d2525e14c8228a4cf0a7431950d1845e43428fec4a724cd462625a8890a1ab19cc9ca50c1996a53546104f739d863dcc1a08f3898d71414201842c85ff525c17f4b0d901e205440c87ab0e9e1de46358b0d21822f2452b89e511d22b52860c52d08ae29ac3a689ea961b203c3d58c6b0f862f6458684db08e22f9422b8ba8a16f) (q (ReplayFast.packedGroup 6 0x3614307819d033606646bd8d6d1ade360c8af91591b121e848499355078e127c2bd922105e235ca307d6311b0a3f749238d7d019a0dc402c843b00ea183c1e3878521261e443d0909507f6565413a85bb0c6a182c6c484510c5d183e7ee924701b2360c066837100b210ec03a852f22b21e7c3ce87a30f221f6439c83fb04ea072c307833d21b63622b18cfdd248e033421d852d08ca1e848499630ac6f18c46c45635ac6a066c2c28d6cac6b56cc02c8075087603343ec879d06e2424c1e38579019a10ec6c191592c26491c31a863707c657fc6c49633815202ac31855b384ea09dc13c827d1aea35ccad98d88ac634d54b17c4a11b0558b61a68d78aba304dc6b64fdb9fb635e2938c3591af11fee1ea8d8284a3121c6b981f3019e1e3c3ce87fb21261f3c225805907ae11ac128857924ee49bc6ba829924e235ec0d38d6d04561e5e1768d7884a30f5c225880b21d60f241288d810a221e5c6c24759850608ec3ac8612a5fb0a2c97e52e7889a57428c0c2e71af142266ba83151add34160a48d78890f0a1c2bd844b019e18dc3cc8cfb1af205246c18d712c260f543d087a521261f3c1e383c90c260dac1b88251094216ec6c08d85089a121c2044799819e0a1c11783d72669121e0e0819b033235b46b78725090d026e208809b1af6068c0d38d6f1ada121c0ef8d048137113404d809f2296499c31a85bb0b96119c6ba91810f3d1e5e21e87970ff61e3c849879d078e44341b684112b6a35f23cbc44d00be065c13e8637019e10f430985bb0f2e0f1c84987a108d6149c6828d6f034606640d08d7b1ae235b414c82f10172078c315479786d63fe222dc02f1af10946007827d0c6e033c21e80590e16028c3d3877308d6094430a4373a4ee35d2128c4f106e20db41b98015019e10f402c8cdd19be177c21087970f321fac3fa85c504a2116a758c7cf0c2d1d9e6bc853f828233ec1ec8d82805f58a40cc819f033a35bc6c28d7b2442050424f8cfb1b0635fc1ec802f21261bb4844402fa44212bc2588767005e4b9c6b9402fa4420c546ba8d7f028233ec6c183d9093e12bc258805d005e36248af9347067a0d346bb8671045e0ae431a853e805f00bc93480091d6100be225857b00e60a1c02e8057078e1e2c849878d20de1bcc40f82dd2c56425409f919100ca35c46be802f0332067c6b78d8501da488425884af1ff60de4016562b818a58a609f8d708b0b05046bc45818b0a16026acc3cf07ae3562b13c5eb0bd229aab12cb6b099a2d12b11c4cd144158862948e1cac3f1a6c58b561d8a8a15fab0dcab11536133453d41c7818a071ab0cc43f1051585e282842c8f27104c3c95615833612940935613887a14bc1ea846a9ac310746b05611809e0ef2867c0bd219d5836b068466ac1f104caca85bd2c1b1e7c3c883faab2b104caca560b81920f8423590e300c958263c384312c0f004c1e256059d1a3b9c7118ee11a4a10fcaab55bb863a06dc18b4df983aa14e2685cdc52b76342a6f7c5c9063934466fc8d11045e37ba254c473095119262f88f870c3e1922b01c175258558062f48a48a0c31a2c8304915863e0c8448a55ff808601b2afed1fb0769108e21195b49bb70fcc03d8ddaa88f11dca2355fb88de130c245520b8d96482aafcc4fb23c54c6e08b931aabef17eca0055f586225642af9c6031f99490e2f392429a6334842de8d30abe305ac0e455efa1260f1aaf6c5ff0aed57ae35585df09f21fe2af4c67d1f85519e5a184f312893f0e7e19348a8a713cc2778982a64f268c2798c8e96bb514c27984ed16b942e699382729917519c85c8c8aa8cb51944d384ed1915579e35585db28a120163398804abcb0b6c02594dcabc70c8c27987f8abc3178c31c54e78bd60994a738562abbf113c87c55dd8bc64942883d10726a91df63c1877c9093030c9aa84151091576e064923e9ffb17747fe53698cfe42f2418c83111893296626936919492eee26795da973f2eec9b48b9eabb7134461e55d9aa92191aaebd2dd02950e4601d83908b7f177c1f984eb0b7d57562aa85d0a9bb091c125820a8d071a0ca6e55d3ab364c4c32453a3a7461022903c305240d3d2e7748e4305c23d2a973c29925cd57461bd840eab9f4ea401651f3a3e64d92ae6c243063944ee00e913aab970c7c1a255c9840a0b2aae3c501075a1252a4ad495005955262289548a8ff06e4a3f4d1780a6345a76dc28304fe09dc76d4d1780aa016468b504d8d224132ac0c4ff02c954ee28195808f270dbc1fd8793072500f601e953aa9671334a5955c588e64a2aadcc4512b71369e2aa8da6ab8718fc36a55c18a06126aadfc61b233148c60f982f124614cd62259334ab7b0674066870a9f2f140424e4f898cee13dc3fc4ef19de23e242bd8f96ab7708bc6da55b9853a18ba334c4eb0cd156de0728124ab6b113497455b383f2161c11455b18d2a16e2ad7c5830ce138360ce8e0cab5b1ce40e555ab86e2110c1e355a980620192ad3c4fb0a81569600d80290771568e3638540a27f033489f4cbb83f20a4c1134ca181b20a341684c479942311c2668cbaab434464acfc3012b3b012c16d5587a3460f1c413c00f002a209aab4c29121e212ea8acc3d522b10b962f99568802f0b94ac38055002d566e14d822cab33458c18b910106c5565e0988150a3eb142c8fa46e78dce) (ReplayFast.packedGroup 6 0x33ec29f813f00d235c437483410eda0cb23b3c22f2cc51d963b385c90eca35dc1468d7300ae03b46b7871b00e20ff43ca87030b0a35e4b158cfa8ecf17243b28d77051635d41468d7303de02dc1fe8029213208f42dd85bd2cd51d963b28d73004e03bc6c38d7905da08ac2c495ae8ecb121c6bf471b8b9202dc05480ed1ade00840d28199034636146b88d7b22be341493082991b1233ec6bb8d730f3235fa2e4cd7f0eca3624b34802101fe1c6c05c80bb0b9235cc0768d6f07fa15ec22593351ae206643b35335817634143fd933519f537be3e685148ecb03b4077966d0eca37bc33847658e36561c318863501fe03b4b328d7b2cda59bc6c09669004202e405d8d6f07fa037c17a833b067a40846bb82b90eca1c8c0ad8d8509625902ac3c0ed2cda59bc6c085792b0e35fab37c5cb063959b638d96651af600a493385791afe561cb35c40f1b01561eb34802101fe1c6c05c80bb0b9235cc0768d6f07fa110c3b381991ae234143fd806719f51d9e3b39586acd335fc01080ff0e3602e4b328d7b0b9235ccb348d89090e35dc6bc82e9069a325ab34c5c91ae61c6c6c380ef0b0259a46ba86310c6618fc2e58d771b0208bc67d8d050c1e35c2b34c0ed046e0c72b33c2e91af11c6e07688230e360c72402c44d1b011c6e21c96651af60ff438d8d790e530ba4017471b887202acb328d7b0b9235cc02b80ed1ade01c41fe87070e121c6c3e787291b1235fc2bd84871aee20142dd86130c6a58b41684805804e2012394c0df08a2113c3948d84accb03b41928318a30315ec6bf4795889635fa2e4c7970f290ff68c08d8907fa17241fe8275004e08a28c0c3fd04ea009c11382891af646041fe4795804e089a394c15b1b0117262c38d868b1b162c2c643fd84ea008401380ff1ae60a1c13c827f1b1235dc6ba966507fa093487f862e87fb35cc13f8d75050a35ec18a80290042006cb3282871b12009c2e483fd1b0a590423f938d096203ca1fecd7304fe35d41438d890b9636042dd82851af60c546b780a101be13640ad87290f2a0ff41b88d7eaccb35cc1438d89089e36046bf837108a2361413f8d7504f235dc1428d7b0142037c18a8d6f09b2056c394879507fa16ec62a566183e635cab2dc19f1fa958a62de8d7486e7069c02a88232c52596c37486ed0f061c5409180131afe10f440596350af20dcab2dc8232cab01941eb8d7eac53069c004800502461c7c93a878d0af257be4058d7ea45f015c6ba80730dd21f646bc8fdb9af6069c6b6819d2c512eae296819f1afe10f4b2d8d82850335f46bf836d087a01641e6882301fe11341408d89175635c47ed805b01b2443c87d9101051e35cc6ba8d7b0af60674af796349fb70a046c48d7f1afa33ec7ed8579245d3f6e21e882323212eae6bf843d1afa208c07f8d0501b633ec87d89e11ae50a062268d7f1afa03fc148910f07d218fc1408fdb1ae10a0631f80ff089a0a448878cfb087a208c140857923210a0621e805910461b548a58d751af601cc0ce82811755439e07f842a9faf031403242f187ae112c87381ab0352067c6bd8d6d1ae20a3cb1682f10af23f5a178c28f07ae112c1788fd781b6208c16886351b0612842948fd707910bc62bd8d7305e24c4a873c44b050601ccb2a90e7245f15ec91750e780e60a0c225805910461c2c3c687d90dd20f5c873565580b2208c385878d0fb21ba41eb857921cf439c4055637851a0b3421e844d242e3604875878b0f9e099c6ba82830b7a186259ac2831669485e2bc9217245f49d46b952178af215ec90b8d88a2af10c41e240ff81fe35fa5d5d0950dda48fa411c0c9019a48ba402c2670499065e0328009078d03fe0cb80fe8f7f0f3c8ab40ff81fe35b40d78d71037a36142968d830a720f54250812f1755065e21e80ff1ada06d46b78071032e59546b98057035e35c406681bb1af60a1484a9093037a361405a80b3079a3f5431a8d8309420f2493485792c6d03fe6c1843d2caa35cc25280ff1ae234140d681b119f635bc6bd80c9104503fe25283d5087a59546b98057032e337c066852f01fe1c7c38c878d0f4e1efc39b83c524d21194b0984d309aa44fc0e5800f0bca13d4190909504f2201207fd6551ae6585407f9660acc7161467d566185c235ea917cd711a0a33ea07fc197037606dc0df8d6d245e03fc6c2565f8e3e1e341e4565da006049ab2dc4a12ada144c3e68788acb3129c1e45657801e35d41e5857924ed595605992d12631594e13382ccaca30b74113564f837604dab26c44d1b09592e21d836f07f54a4e2bc82931aea01cc1468d770536362402a8275019e110431b9292a27b069c02a82e1001a425485087450022087a006c00b001a44f2b24c2992c8f121c6b953858c6e4e12b22c34d268d590e03580dc9fab10fc7ea5641837e1492b1fd08b1af154b63d0879d0e3254b2b1ec5790c6218fc6c3510f80b6443ab1dcd852c5e36143b3878320e602ec1e2800f001235e403282ed05d21bb46b992631af558e60ce827b0fb158d60398281212958c609f8d78a0e710f46bf4219843241cc034522d9af20bb46b950db86f248b2307c7fb019a070402c843b00ea183c6bb95b32c6a1e8484a819d033e066c0cc8d7b1b0a35b46b790db2c26360a86dc6371b124e6c8c992d88c1f03341b8843b00b603647ee92472c62))))) (q (q (q (ReplayFast.packedGroup 6 0x35b417093fb060221d2178cd870c7e362432186450d860a0467d92fd1aea0bc46c2843d1046161421191911af90cb66bf85851b0e0a0467d80b708720d6c391832d0e060b446c486350e3635cc93a85a30b361d646c0844d1b0a0bc497e8d748eb30a0467d83d7104603fc87590930f4211acaca84670a4e35f420883b50a06360c0f596131ae11c6e1278439050233ec1338d7505e207bc38d432d8e4610e42c2828119f61d646b992711ae203141968d8908a2113c3b18d851b02424c03a92630edb58b46bd432d850233ec1438d7904ce0d346ba8fdb05e21b841964763850233ec227876c8eb31c8c1618d8724ea161c6c4828119f658dc6c282f11aea056c65d47238b0a02dc6c39165059a362431a8f730e46184c6b94723850233ec1eb8439050e35e41ac834d1ae235ec0ce86e11b0211346c287491d621e92309d27520c6166cad0435b816e361c30982cd1ee6190c1ad461384de02dc3098d868e371d646c285bd1009184e361864505a20d6e1ad8d78885710ac6bd45859b0e184c3818d890b0a46046b947038c7e4fda309c5851ae6361c309863f0e05184e2c28d731b0e184c8b28703a3023622309cd7f0b0a35cc12785790af610f490b8d890c26099c6ba46139b0a208c1408cfb00a601cc13f81ef2c5a35ec0d586290e1216ec846460fa216284a2c2c579050208ac67d41fb83f608a229fcd7d090f07cc86d442b86a635c21fec29b24dd0a061408d8686e709f484a432dac9a3602195c78f0ec50a066bf82811aee56cc2c28d6d1a0a35c44118d83001f10f40cd83d5094a0cac007960886570f54195428181b244547ee8d7d1a0a35c46bf8bab0c1e36141408d808657066c252915685db10f41e790ec802b35fc6b9827900b2208c21c84871b12113c2288d811b0a01d41b887fb002a4254849962f078900560cf8d711a0a58bc67d801526a908ae989815b9af20b7417682e71ada0dcc6bd41299b060f64845930f1af60bb46b684a5034e582204dc19f24c900366bf843d001a10ac6b8400d8c26208c6bf8d050ff633ec00680158f1a1bcc034400d9afe04a46b987fb00420cac6c4800d1b0a55246bb86131a0a33ec9828579065a35b41fe805502b608ac411853f226e03fc22880b900524d541e28d81002a026c2034613865636240948d73001a3614010842b1ae23414aa48cfb045e35da215c32b1b1214fc411815b065a35b41fe80df2a450cae0068d850456208c0ad8d7f065a35b41fe80df01fe0cac6bb842b1ae2066c4098cfb221e11346c080750f0d10ae115800d1b0a00841958d7702b60cb46b681291ae6208c1fe8d7f0af644f46bd925d06a6036c3fd844d1ee60b449348d810c6a1e2c3e782672c52184a195cd7f0252591a115c15b025235cc6bf832d1ada0ff4411822b1b1215ec89e8d7b051e59246bb422b82b604a46b9832d1ada0ff406f829d052e35ec6ba81a705c244220adcd7f065a35b42528d82825304a40068d85052635d403983fd051a35dc067832d1ada0a646bd81a7016e037c07f91030f0d04a60ad8d6f01e2009c11382292452160c6c3400d804e00346b9812905325944094832d1ada06a46bf84a702b635bc1fe80df104642840398746825335ec6bf80df065a35b411581290e3e1e3438c800d1ae606a4253805507fa208c85096352cad08ae0068d7305ba0cb46b681a9004e08ac9498226801b0cb46b6800d05c20cac6bd400d9afe1c0c6c4857b065a35b40d484a707fa037c411800d21410cae1958d771afe1c0c6c4857b0e3603fc16e842b1af11c6e6bf832d1ada037c145828f1aea35ec170871b02511c0e1968d6d035235fc25383fd01be208c3c3853f80521c8a195c32d1ada06a46bf84a707fa037c067853f19f634146b8878700e635d40ad8d6f1afe0cb46b680df062a35ec17081290ede0caa29fc0cf065a35b40d48d7f094e0ff4014822f0a7e15ec6c487030e4701cc03a8d751a3e3602381c32d1ada0ff40d48d7f094e037c3c3453fa346209c1e5415b9afe0cb46b683fd00e2056c6bb80cf0a7e36142e4c44923f914fe0ad8d770b92008407f80cf0e0602e419681550e45056e29f8d8902b635cc1968d6d034201c46bf83fd01be208c21e8d7923fa1b746c282dd05c259146bd47038a7e36241968d6d034201c46bf805507fa10e422784510e1636046c2878d06e2129c3fd83c48b93033c29f8d8902b635cc1968d6d1afe0a746bd82e1087a172229fc15b1ae635fc3ca853f02b635cc1968d6d051e35ec17088230e0514fe4118d7f02b635cc29f8795890e35da29fc32d1ada056c6b987031af20b846bd853f21cd1db68758d808e071c0c6bf453f9afe112c1968d6d034201c41fe80df05ba208c36e415b804e056c29f80cf115235da29fc15502b61db4013853f0b911db66bf832d004203fc21c844b089236246c2829b01721c8e079847f2531056e41185791b0e160c2c3815b1afe3624381c44b0b930cb46b680710342037c1fe86dc82b735fc6c4844b065a35b40d0807100aa0ff406f8029004e03fc16e85c91aee033c1138cbb0e061c2c05b87230f1a175c2078d8106e2056c1e591031b091d9e22885248ecb43ec6b94747862a35d238dc7470c9d172614680272ca114fe16e822a865b35fc2e487651b120a446bb829b1ae61d9c14e8d7b019e1c6c1fe8d790282) (ReplayFast.packedGroup 6 0x11f425c472986061c9c0258041029d1c9e016810525a11c8e18190568e371534444470586020d8c1b290bb05f11c0e0f285388de313dc4af46458a163212321cca70bc632ca31ec68f05f514760dc851c8c7719b417d4617a9b217422cbc2c306c516166ac83dd1abd14fe23b95c68a270c8c2f693ec84c70c8c2f6807b09f2098a243c3a11f2d116e1d384990cde47ba215c16102110dce30282e486a316e42c9432d8b46555215cc4c305710bc61c0856885df43a40c642b988de0e3427a84888213006c08494ac856717dc12385d485270bac1a8833a852300b47d4839b2b810a162fa860305ad0a0635f82518d7a10b2115c6032539086e21f81ab0fb107e614e925e838f03a4ab7419781960dca0adc4d9222103fe35f8194805f06dca4d4015819a45d2006c6290c62113c2ea4007818a555a002c005000e35cc13c8287050a09fc6bb8d891af635d46c38d79069a18fc13382ca800f00141408cfb2c7e35ec13d8d7702b6418a002d073001a0014b1f8d72800b0014006802f1ada005405d828119f6014c66e8cdf01fe35dc003833d032e1ba437786f103f21ce43b48d7105660ae40cd81c70396179c3ec84f3064601c49484197800a065a0fcc34f1af1001e07f8d77000a00340178d6d050233ec0fc8007034206a46b78d85032e1ba483f8d7f0f3236249a382dd20d61d1a0cbc01501760a040cb8cfa800f03fc6bb8005005e35b400a80bb050233ec02987d9212a41a468786e90e8a001c034821b078235fa07fc005001a07e40178d6d002a036c6b8819b01760a0467d80530fb21ba40cb4005801a00bc6b6801501760a0467d8053045e35dc06d8d71033607e43ec90950dd2424c07f8009000a1b7410995ee83f301cc038908881ff005405d82812caa33ea006c02f1ada005405d828119f6014c6bd81a7001a35dc1158d7305c203fc6c3400d801a0a0467d8251045e59840fc4251802a02ec1408cfb005e35b46bd81a70456165c6b9422b801a07cc00a82198152089a0fcc01501520a0467d822f044e35ca006cd7b043235cc11582511afa00340398d7503f201d46c08015014a55da128c22b0016000c16e802f1ada069c00a80bb050233ec1ee907500c908ae0178d6d034e005405d80a9050233ec0299095212608ac6be926f1afe15e4176422b802a02940068d7905de121a10cc2dd005e35b46bd81a7002a02ec1408cfb00a6165c1178d871aee03fe07f87d90dba1ba4002965481ff00540178d6d01760a0467d8073001635d40918d6b200235f4377923e805f03fc098802e80cf14b4289402f805e08ac6b9402f9afe08643c1801500ce036c07f849f01760a0467d83d7087a49a49aa83c91b1236042bc8d872b8635d413f8705005e054a115d06300cd086607f8015050233ec03382191ae608ac34686e901760294006923f0a7d0866374801500ce03fc24f80bb050233ec6c38d791b060f8491f8d7d1ad635d413f8d7f087a1c143948fda832f35fc1eb806881ff003407f8137245a065c6bb8d7f001a03fc09b8015017602ac1408cfb045e03741eb81e500d21ba4291963a832f003407f8137032e599c6bd4197802a35fc00680ff026e41cc16e80ab0152065c6b982190af658f46c44219802a02ec1408cfb01b635c40ce8053232235f46c38d6b0c8635d20cbc00d01fe1e5c09b4129898e13345a040679aee0a0400a829f2c62037200acd7f032e04a46b98279050233ec11780cf01fe1e6400a83d7087a362403385791b0e08646ba8297017201746b68291105e0942148c1a7052635ea10cc1291ae60a0467d8197045e09e421e80cf07ae019c6c385790f32362400a82191af60a74148829322e635b2149c00d01fe06840d4819b1ade36146b8914b0c7a18ec361818102c90a460948d7300e610f41408cfb07ae065c13c822f019e09460298726843304a46b981ef00e610f41408cfb07ae065c13c822f019e014c393843d050233ec1eb8197025235cc13c822f019e08640d38d6d032e04a46b98279019e0b7422d4129832e0a0467d829104ea0a6c6c484410c6e35fc12881290af2185a094c28119f6065c067829104ea0a6c6c482931aea35fc2208073025235e2148cd87032e0a0467d8d7f087a49bc2bc85871b1209f431b82510c2d065e6bb832d1afe16146c3828119f603fc41183d7087a065c6c090eb21261e841788d75220243ec6b9842b052218d42338d6b248d10ae02e8d6d050233ec21586e1050a1db2215c19b034e10aa178cd7f0b0a0a0467d81971b0243ac3c5906f087a208c17887031ae609fc32786450dc20b7422d8d6c8e070cb407f90fa85e3065c6c08d7f065a03fc3b28585050233ec87587852132361c0f7827f0dc21c0c6bc8d891fb62cd4147907c832f35fc21e828119f60f5c411832d0b0a361c029800d01fe43ec6b982f1032e0a446ba82d10e0635e41478d891af63f6cb1a90930e8a0f2440f849f05ba0b84ae8429181fe4ca48804197865a03fc87d8d731afe16140cb8d89052202e402e8d6d0c8a4d646ba4645887a0a0467d882300a635e41a68d7b1fb60b84321d6350e8a193a0cbc43d050233ec1eb88230b0a014c1438d7906b20d346b88d7b033a0d6c6ba922f2c6a424c0cb435b8516594a178c32d01fe43ec6b98d7f0b0a361c31f8d7905e20b0c810834d0046006402e8d7b0416)) (q (ReplayFast.packedGroup 6 0x130c26689f8aadb016c1f1955f0b1e162c34781f3060603aa2c7c68f03e6163c2ab907eaabf32ecaabd065062d55561868360a10305248405553887a110421d8f8aaa97003c79a55238276548a50ac44b2cbe049a4e1ca1513860ab44eb552382820b6aa89c63718815416220863708d53b1e0a48f689d7b1294b2f4e6fa4ee0c5a31ed275027618f2735cec71d7a15ec7474e1f8a8206cc29b4e1599324782214c42921f9320e159844f2379317e0f280dc988331046588c83097e317a11dc1ef04fe08ea706c5f70aba09142e84e09801e39e20d1c1a30342066c0d38e6a834738240cc81a31c2938267068e089c1f39bc70f81991c1d39be0d0819b1cdd44861239120a9db113caaf519f8f7e43d68cf91869f5701c47d54bdd8946474204dc43b019a026c87a4b9197222f741c48c08a23f447c1b481e303f1530e2858bb4a97b133c2668a4c9c4b015402b8e24984714a46114219843201b2a58c05b007e573a9f3c5af1ed14e169f384f709ea25e28bbc441270906be05980a7037606bc8bb8856a007400c8e840eb8ce20b6c07590daa93719c4248914ea8e7013c0f9805f05b6436c086914ea8cf01cc13b9094a7631b0435e95128b7f335c64f8cd10b7e3082300c6010b524ec40ff92c48e5f4d84279872e913752f47db44338866226c2165463a8c6303c2f68aa0a8c717ac2f48a68a893113c97447f78bca1fda7e5c5291f953ff633a8ffca11b178c84654358c3657daa17c3a322d150762669288a81f035c88a52d7805a157496b53fb8cf61a6262ccc590bbe2f82341c5490d054fde4a584cd12894fb622784068b7f15242df53e58bca178c60853b1a76215da31dc6910c754ef6a908ac4a763081c8e4463b897218ec14c8d589d1739e431b8e8aa71311dc904538789e64f929acc4f318894d1ea3384f709de252a99acbdf0bb62f82994c037018220a258dccd50bba331a58acb150bba2c6a989c67f15fd4c163428b20a59719f463652b9820e045401651d98332476294ec5e7298543a62f490e8a22f41ac88b4445806a1112949c4492cb1003e066800ea5230334b09528589d65712938c67b2c394436220910ca4d317c4abf438f8ac20e3a1a4c561069146c627991b08f83104cb2547958d921f02185c30b0f291efe21e87bea08f09a482352678082446263fc50118fd45fe2fd917ea4cb02f4ad452638d1a563292fc4a12ad921d60c4887491a705f446951698be645a2923c5f12b7d490602d955297eb19dc5fa46538d5a194a85bc44d216d48fe2ee92b8a45f1774a17522d8bd24b2a8cbc0cb232d485e2f49472a41f17c4a2451fd89fa15028f9c5dd2779412e025904aa3b302fcaf851d1834256da128c4fd04a215028d1c04906ea10941dc5183837203a40c28164a3030d543614f79852e172c8db4d598cda0bf26aac62127f516162c283d51ab116162c283db07c235522c2c5851ef145d627e85ff074610b28b2c6cb281d455e8c59152a2ab13c41c684cd23e544f608b91daa26f4e1c34e4eb19d6244ca897c5fd2305445eaf982d6a1631a141e08545042615fa388c6cd058e17e42d48650895742c4997447585364c620b6d0cd02da47d207dc46f0cfa133427786972ab6203c40687ab0f6a57ec42184ab08ea00ec0cd80fb019a1c448975111822a0ea424c510ba62e508c3a6510982ba16d2881c67723a143ee7da8136a1db0e5c24a50eba4821a623a9c19f0ea543a627a941ca1cf133ca5847c18d0e1f0285dc5450d05428e19185e70e7d4286190954aa11b0c8439f453d8d9613f429e5069875a512a777c2131ddd165e36685969e13179c9c44dd19e1237441298f22842f334466c860719ad018e05e803100c61ba438a878300de014c0d4844902de129c8348013024e085c1e550898bba17ac520507f86065674ac74fbf864601ec27c8fbf04c941f62a7815d20eb0e8c8f750738baa173c14b8630a0df5764328475380e61d4a0e7c1cf1e8d07ee17d82fd053207ea7c6ccbb062e0c7414c81b706753ac623b91db027a12e2727ce4f1f1a3ac453d89c5062241bc83985a514ad41ce552863522661b24165825d145e084c9878ecca0df12fc543506b8bea3f327eec32f23b13e3653d8eb1097e2a1c7c68fdb856227127c6d031148d3ac6293961a9c9f132c53d4d89a9da0b6a6c3c30b2265361626395049b0744ac8a24d818d9a480a6bfc46f0cfa49fa409c43d102535f60cd81c89af71774a1a4d798d92483a6bbc5872b3528ee19183211475355e20a8d569aeb4aac7274d73809a453a6b8c40f085d35be06c90b325f911161ef919d21463f5a1fcc44507f135b60258047032535ae39f8d5f8cbe158a68fcde31f0645c46b44d0f81d64ec2682c5170a7133ee365830d03ce3e3266fd11724ce0c5a542d22b150933762f485df19852eae074816491a703a40d6816490eb034c022c045012920be18f8265055a0aa450b48278d96480a411c4cd28a1207e1ee8f16900b009c00d820a8ff7518c2b247cf8bf61b2c7dd47a58bba4a122e6c5f12b7e17346d347978d320ac486447958d161a9a3c7c61b2ac91e2e36685fd058619423c3c61f22a91dbe1c688728edb197c7e247658aaa007c00e8599044e32ec05b85d68ec71afc21b4759860647623a3c67b192a19fc582867d18da234c33c872982621c8c11187290e8b) (q (ReplayFast.packedGroup 6 0x1c7c3c683d507910276020805b079a55b40d1881b028e08a414c8275013e028493793190af216242cf85830b0e0b7488c810f19420cd413682691f5a147c208836b1aea027438584a52cba0f1a385c70b1e6a0a0c77d470b84ee09f4787409d8142027439d870b1e5e09dc786473b8f12424c80087a1226a3a2c23343358082206c0a38229053209d493793190b12160c2c3859f021e068c65083cd00d6168c88c824f05ba15e4050809f028655b419a8c170e2e3e447c28de521ea1c2a38bc73b01ca44d475e87171efa376437b91868e773a1c741873b1b35305e050809f050609f460b8d971b32129450a4d999cee0d6c7394d9781ca44d475e87170e321bdc39b957f06b636dc8c38f0a982f305c89a871f0e321e3439b870b2afe0d6c7864ca19cd219c260bce7906b639d2385c2ed2b563dfa19ac29904ea49bc98c81f300b6536a179c1a9094e59749494299903607cc114870b292e161c2c1906505e60a6419a850900d6016c6d58453182d1c2e0d18121062e387493b433583e65634114881b028e16242c1810f0ce20cd4734955e866b0cd42088ca100820f34ab681a31036050c11485790b12160c0f9810f1f5a11040908da103363694066814700b61c2c16e8227016602dc73385251ec51c2e02a8e091b321c2c36e878d00260f1c74284151b2d366603780751b313826038908e9b4b206c0f982290b0616246d54da19b4236946d5c67106f652c26d0c41508263682650c335082208a440d8143034655b4acd8587021e3eb431e8771001e3e1420e8de48ee33df420e8dd88c7b3ae420e8daa866b0cd431e82291036051c0d18121008207cc02d8d77044e4c3c05980b71cce14947b7463d866a18f4114881b028e050c0d181f300b6563416e8121079a07cc2bc85890b06161c087867129b639a4aa98e0f0ee2033c6508f951f16003c76047718ee23cf2650c07500aa1c2c36e878d01ca56ac743463d845201ac93a9063051a168c838835b24350cd6114881b028e050c0d1956d00b6566c2c485a30b060cd4704906319420cbc31e4e09879a07ccaab8441021e15e416e867129b639a47308e09079256ac17684a51efd382670d8e851d020dbc7044e699f722eaa704c4411c1239cc7428e810c6e033cb074e1b8882015403881a101ca45dc36e80cd1d2d0cd6220881b03e60104114859f2232093c2c185a30b1215e403581430346048402a956d079a016c1ad8cbb04d6411ca5882dd04a2536c217836b062a0cd42938e61078e386c03881a101ca45dc36e80c31b81386e7048e851d02365c0678e1a9cc31e2484990010f4244d48868e089cbb597c0924e099cee3824734409b8a5a026a72cca17155e0aa45c24e51a53214e20adcf2f1e523ce479b8e790826056a6eec2ed0f0a424c37b87a1230e56546ee4e49a63a223a723c2a905622ab271dc6750cee3132714c67d262538761288cba9c3700e470cc43b082a1194632d0c5010123fe15882ad11fd31062fe9352932313ec24e48bf9f52126a454cc8516b60ac44fd481ba5a2206a447c88f2929220e6e18e99233637da40dc2db211632ec18b4771aa963a6a2e4c0710b911cee252919e84a31a3c83b41a3834608a6ab683e4834707cc128930f045202cc05b81a30a4e1cec3b886910a46420470c8e1d0a5e39823b8c73b03e60944a4b9077261d1cee128930f0c7704ec96841a384a24c3c0d192d0839b00a49a741a383e609441148275261e0b74a6c949724ee22a4ab683cd028604ec0a3863b103638f470981a31c760d0471641a3819a10f402c873b1c5e392c7148e492a0a01cc3ce87a30fb21ce40d181cd01d2059c9a7473b819a06740e587710e75206e1e685090a72206c71e8361094222fc4fc8b511c26067c22484a100b2033484a965b21260ac49798e3090370d8470d8e651cb250947238e35019a067402c88830c6e3f52128c06b2ada0f3402081f300b615e42c4881b0b4a167ca91955f25a2050c08b82510a1212d429c8e1913223964728843f29b60bb472e909308261e8423280cd1c3526466208cb506060bec19293430ce64c8c9558c65132227e463786ad0bc60cbc8508b50a557128471e4e198a124aac295962084a3557ca9181f30082167c2c492d1022e050c11291190b0e160c2d2806b103655b402d8251274209b4733851b1c31361633e8d849c2338442978e34a74301042cf91192abe4b449d0826b2a2556a619094aaaa274d0ca0a53a1aabe07ccab6805b2742536c21753a183e60104ab685890b3e160c88c95232abe0894968814304a2016c9d094db9aea41fa9d0d55f2a460cd62c381f300824d0c96881170606162417d82250b4a01ac40d805b066a4d0636885070d850cd619a8e6729b602e2128c30305f64d0c03583cd0a7206fc338934104a2099c18e4251849e149c9a1857900b641fc05c836b1aea10e41288fad1caf1bfc726ce4d018603346c54e4d8df211943d087a321261ce41e3957f1c9a36448ca8e56a55714b470d4e67a52e11f49d04e3783ba13fc0c74e199cc238dca898e669b273dac31b8f1c9aeb0dec91546ffa55635d420e8d928df31be437f90930f4e0f1c2328e590a5e3862424c03702e22122091c19b024555b6ab6959b83e65636a4b8e6eab0f25a44bc896b12da2fd275ecebd024555fe7978e971cee370429791d8aadf) (ReplayFast.packedGroup 6 0x17c17b92fb064a558c261932f101e20643d58779209e57ea31ec19f0391163eab38e3e8b1722c442d9409040a22b2248d30d092222522c4c6870d49124605784910b5a02941688885015a017c02e833b11ea21ec42782b1256d1246ac880ad014a017402d952922ad11a6a6e831688cf1b2c32643f7a15a4a221e5c4fb0a6d0f262ee928c878f017c02d953286db130c421433584960c72179c04d29890b3e33e867f10e10a662dc85948507016c1674219a1ba356a0d3c3a32bd9068e281849c82b74ea4248904a82830fdc53e84c314dd001e7b68f5d08923d747538e43000e353201fc03f00d9049e2de8f1a824713ec240409d8186033c6dd401191223da2005c1f30082027410c806d015249bc347857905ba02ec0538fdf281e4b7402d800b0b0e162c00883032686223c3388fb1066a4a6483f831d01d6536c1b580e1244e403431a824f01423d640918b9917720bcca618e56824737747c040e1a2d25372050cf83079e3e3a04fcc6508d1004604e804100da002c054926f0b16161c0f98219281e1a3c02d8303111e19c47f4815a801707cc020809d043201b4054926f0d1e15e405d80ab014e3f7ca0792dd00b6163c2c1809f0532028419a8e49001601641ea801101c2048c7188e171b1e18dc037965b0a4a394a091c3d505da049c8498d8d1b161e84297950481c336540938e54802310f41ea82dd001e129417983c921261e840708465002218f2070c5270a4636a40938eb4802354142328e95083a3672005c05b0082027403680a924de07cc10c858f01420cd496e8fdf0d1e160c14c809f05ba02eca0780111b22368c6ec8dc11ba601540cd852f08820f6ca8287a10f3a1c643ec800b024500460088041013a07cc10c92d10276051c71e401180de0284020809d03e608647ef806d015249bc347805b0b1e160c14c809f05ba02eca0780550242004475f8e971d5e110431b83db083a00e423380a31c361e7c0d38e6d0dee3aac03f908b0ce2059c734814c8023010404e92dd03e6086403680a924de1a3c02d858f0b060a6404f82dd01760f1c0088e03028e3d7a008c09d25ba010403680bb03e6086416e809f1fbe02a4937868f00b6163c2c18299078e0284297819b0242015403784410dba38243ec870900221bd4399879d0eae44fc0b380e11bfa37d41ed950481c3010404e81f3043201b4054926f0d1e016c2c785830532051c0708141049e461c7a740e1813a051c020806d015249bc02d81f30432163c2c1868f1fbe503c96e82511942068c739957f1d0a094c59a40a1850602840a38f5881430a0c04e92dd1bae0a0c050809f0082027403680a924de016c0f982190b1e160c16e80bb281e01bc1e58deb1d7e038422086dd03520db475d43cb8506028402a8041013a4b740f982191fbe01b4054926f0d1e016c2c785830532027c16e80bb03360f1c7018dfd1bea110420e80391052093c12981411be10f1e0cd806f01c2207436e84410ee10a0e020809d00da02a4937805b03e608642c7868f0b060a64141436d911e4a6214cc57329364b42141c041013a07cc10c92dd05064b440a38dca850707cc04e80410432503c03680bb015249bc2bc809f014201bc093843d05ba3acc0cd86dd01c237fc0a38f52824f0bb409387850ac21bdc88c824f230d049e20e8039079e0db4176877d0725028619a8041013a07cc10c92d1028e38fa04fc09d1fbe049c04f8f2f04fa3e4204fc09d1fbe049c385804100da02a4937805b03e608642c78583028202ac05392dd050608140f981211c92093c050809f0b1e160c347857905ba4b4416c94732686536c3388fb10a4a0a647be83db0e2d0a6613e8e771e5a3c9c79883db09b22ee2141c127008202740f982191fbe4b4409d8e5b04fa38ca0d1c1f30082027410c806d015249bc347940f2462422c6d5814c82b73ea47288890824f016c02081f3013a01b4054926f0432163c2c181271fbe068c0a0c041013a01b40f982190606499c054926f0d1e0b6c6868dab23a9049e02d8041013a01b4054926f03e608642bc814102b6049c04e804103e6086496881471ed5049e050809f05ba1294093871f0f1a0f2c1b5907e82b70504020809d00da02a493781f30432027c2bc82dd02b612941ea8a1482b709f40a0805b0082027403680a924de07cc10c858f0506093c2c1868f05ba02ac0538fdf281e4b7414c8671111e220ca588dab06ee10bc18a852502b50a6613e82891e49050604e8fdf02820a2413e8299078e48c479243c7813a3f7c71a4299828209f4144805b0082027403680a924de07cc10c858f0506093c05085830d1e15e47ef940f25ba0a647178e11211619c41ea814d296236ac1b583770dfe0c54726429984fa0a2404f809d1fbe503c96e9231027636f47498df30a5e00dc0b89150828302747ef82991c7205047914299849e028413d8299246205047a642998532010404e806d015249bc02d81f30432163c2c1868f0af202eca0792dd1b2a392c1ea908b0ce20534a588dab06d60ddc72f86ff0df2465472a42999cca48c47bb4283813a3f7c0d1c1a305320a0c13e8efc85333cf413b8f128347010404e806d015249bc0f982190af23f7c0d18299066a38ac13b8e38866b010404e81f30c76086214cc09d1fbe0a24141827d1c4e48c477c41a38142027c16e84a5024e)))) (q (q (ReplayFast.packedGroup 6 0x2586402816492bb2594261895c82b719f494740198032056a45fc019117d250600c933091f70064724488f8032223a47ac01929b523ce00c8e6691cf006488f48e180324b5a46ec019209503ae00c80ea91b7006495c46018032180246cc01920fd233e00c906e919700646c1472980321ca238dc0190e351c9e00c8726918f006468748c58032354a460c019212d22e600c8a848f0f00643c348b78032436a45ac0192aed07e600c81f88523006414848b380324722458c019271922b600c953a914b0064acc48a18032563a44fc0192a91227600c93ba9133006494d41d98032076244ac0192a5d222600c8888910b00648b14883803251da440c019235921ee00c8d5c90f30064962487380324b3a438c019220121be00c925c90b7006491a484f80324982425c01921fd211e00c91c4908300648af483f8032408241cc0191fed147e00c851e906300647e940b9803202e2016c0190059207600c8fa88fab0064639478586aa46f23bec5dd0bc62f2a3b8c91512820c8c51847578bd6580239dc4f709de2582389c6b9071a1bc432c865b25464c1a387d1f90cb65142385c10f24311be627a838d0e2e196432d92a310e51bc68749364886710cc049801f1ff11b7627486f08a63141490644ab8bc655e2248c67f251d123e237922e87d71ab45dc43c79f322cca1b9c0191f9d0d7e03d8ce686bb2e9c5548bc486b319c41aac01922550b9e11b8372859f090c2828091059e0ddc1bd918c859f00649dd802d062a53a2141c6ad1f9109c61738cba82330e6c82d40fd894e467a058c0190232542a057c6cb0c8d00866ab8d028033008400c830f00320fac41f802120624ce2056c6570cc249fa052c46f2205017e18686cf254901762ff912680330064427405b9eb23b942bd8f6a80471afc1b44019912a12ac010830d0dba006407e870e80330084186805b00ba054425580b1015a006437c852326720d6200cc021061a0a0c07a805b00ba05440e086dd0956237401188b70032231490887ab0fa647d4467401980420c3436e8023116e21e414180f500b601740a881c10032139425588dd096a142429887d30f56122c236929711ce084c385402380420c3414180f500b601740a881c10dba006427284ab11ba008c25a85090a621f54408869b239a21ba011c2cf0382008402f805d00b654ac7ac8ee51c7e0d4c7a3901905c2129c438401989221b7402d805f00420d5400c835d06be0f1c255870f2a550066010830d00be016c00c80230d860294a5a85710416180c81b40a5815e0294137827105990d56010830d0e260f1c24780ad095602c429188dd0e7608bc9c780210d9a02941aa835b062d123e01080af014a0064011848f0d851cee02f8e8d018a017402d9604891f0da4137848f05991c4e25583c70e1e016c010830d1a911c3e46d8830878f01741e384b48df3008402f805d060e356437c470b80be3b921e3c4ab26010d6601083c706b23d9a384c0f52af51bfe90182d68b1717ec8e744ab87d612461868020891f4a84105445f80f609921f5c02100ba016c0f3815084e317ec38541018c0e4a7203cc5f70d85014633d805080431244181802080a3176c30390ea8043008444a40258d5a5542010c49110f609c401080250ce619fc16c820500a201e41d388390dfd01e6442805f108222d442d87570f2e179c87588d90c0a167c2c94051814a02bc1648051110a017c02e805b00324dcc2fc85a908b6226404b93531082216c2f68d0b11ba344418f82a9006e01e403d84f102021c4c37780651a2a336c69182e11fa100960108271004a1c242d483eb116d009613884910ee2008443d849107d6167c2d588e7091e0b649a6402189220c4447d80190046082c127849105b209c443d80ad004219fc012845f115a1a6440787dd263e22cc25588b10b1615142f485671132475c1c0931502c912ae02f873a88bf17f437f8487269a482c0e0883911ba0e0499c845f1182517c26384aa88bf19fc34c880f0fba15a42f488a4804b21ec33f849105b202bc05282d1103a1bfc243934d10720e04012889f11c217a49284025870219fc442802500321df4aee889d1182232c42386ad09d65484158928f102a1e14190874f08be1c3c11a4839a90626447f2481d84e222e21f5c05b07d51bfe02e805b0dfd1df62f185e51139123e2488311091e1df23b8c311116d1d5e440885a8e3f178c6af86ba891f124444283110ee223ca138c70910f6123c47d805d00b619fc13881c103ba237427784cd2ab61a5c284880f096a1eac1f383811086231a138c10f04e1123e43d871f091e20e4442867f06421d5c1a5881ba64a1dda3abc49100ba016c0e08756891f123c4278885056223d23c2c05d1bee37a42528df48efb231405780a500be017442582d10426388476884a51da91dc6158884a8e3f1c2447d448f90f61c7c24180ad014a017402d870b07ce0e0424787710295123e07a848f0f9e237238fc7090e3e124402e805b11421d5c05680a50ee31f3c0f5475785b2052a39dc61b27bd1c7e20884830e15123e2669281091d1c5e2f491548e17016c1f685a9206d1b9e26186e706db13dc1b647098622124237fc11702951be602e95368923124445c86dd822e0a0a248c49111f61b74141805b00ba054405688d324091b7602d805d02a2070414180f5110a) (q (ReplayFast.packedGroup 6 0x125424e847911b53f3e18f8a7a954f2af4190893c936326c41918aa69f9b433464949a5934a0c845b54fc9874e57e49048fbf821a11e41b94e2f89d238ba741c11d2b8208247414fb9840a0b5a169c26d05a5098690e82609f5f01ec7cc82a9243e098277cc1511d4a593a14dc1fd11e5089ea5b8e97053608041134e759cea2fde27c8bf69d3f1b3c57bc1e723f92ba674f8af715d13a7e26684c715c91ac64b68ef90d6136de6db898709ea25d26dbc4f709f22f7a358c6b10d7225b46db95869ccf399c74f4fad83ce054a7d4cb0709e624ea7cac4ed19113e4633e867f15f131f65f785df18f93a960a980e702a13a7e5f084f91311384e7528d9f1d3e3a8407e8e129f0720747c14f8f836e20b27c5c3a9009612727c1c49721da236a7bfc3172b760cea7bec16100593dde18c831702be55c405c4b118cf62c4257bc4c315ed2d0e5a184cd1f5d3d8e2f48bde9097212c13395ba9e9f0c5c18c823f02c602e279ec51f05b504ce23f813302c603ca79bc12f28fe12d279ac1e3058e590a761cbab202127a6486807b13d1394e7298aea97b73b0c5ed49f1a7f227c2798c87923dd3cbe238928a97b72f6c4c14e73924239cc4a64f2d8d562a342668cae9e4b315c2668cac92473c4c491831f129d3c4e1908323147d2bb658484cd15d935c66b88641808e1902787d09d085d3c3657184f515e53c2e58784cd15e53bf60df81bb09693bee77d898d09ea25ea77dc4f71df313e45f24e579cae2ba427989329dab1b2c9504ec389ee13d44b84ec186420c7c4954a2b9d8228a42ee8a2a9d8317842f58b129d7f4224a098b749d7b012c0164ebb82860fb275cc5e119853ad6059824d1d651f56a5f87d49d670ccc18b4eaf8cc6158a755d46d134d3a6ea838a710bc2312274cce9915ae13e44994e9989ee13d44984e978d1a4be26c5d4531b1630f274ac12b11813a4e0e1874c9d172b442f08a1c96f72dec2f08a3e9d13034c1394e87822e13ec8b68f0517f53a1627d913c9d07080440e4e818a0639e608e8f05092e2fee23d837297272e4c52485df14a12e4e2f085ed172526861f58bc312ce578c52b497797f625dc27589a097f713e42768bfa9cef11dc280811911b6476a56dc4f909da2b6a73ac99d09d625c2739c32314792fde2768bf69cdb13449bb4bcb89fe08041b980b103ba06540c792dd01da052a387ce650e1d294e7368bcb0bc2294a736c5db0bce2942733c4f709ea25da732c6610911398619183211375397e18688a09cb702cc19993b89caf13dca054e5585ae2692729c4e9160522061868333110a078c4404e4d8d9a0d8c1b281d3107d392e1ce95ec9c9308a497c4c59a66a179462c4e3d808e012c0ca4e3983b206526b8d075074615446b84e35875a57b2719c32f06c138c63558ccc9c2f207470b4e2f89ea2fea715c3251f31389e05980a7059938763558a1293db55bc4f64e1b86f237a270bc8db22d938466f08e8902d63b0a30bd2770c2d383e126828b26c53826487832113b1380e51c83231291188e1d394828b23187497442258d1e188c1128590968731142638c2c825304a45a884c3168537fe54a84cd295d37f69e889809ae310bc6b88f7328851906049909d0c8137de9f482729beb093414586509be735c4a08842e9be3142c6564deb820a0dca6f4c20111b10bee17e905f05f5377605580b503d537662af93a892430c7c19089209ba70e5c4414dc78bd61cfa00fc02b003e082a5edc4f917b537061b295a11b7b04e417b4dbb858e19426dbc4eb12fd36ae05394989b5317c430d8646845308a41f449f1a6ae30f24f6c9ed098e27c26d2c337067202e26d1c50108f2207446d83af09393686aff814a9b3b56049c14d9b89d62fa26ccc32f273a4fca47dc13511f5365e2f68fbe9b2b03d49684d9189ee13a44ce4703a5321c0a6c7c2231655042e08588be9b1b1aac6614d8ba8a613dc4d24d838a3e4b425cec3211f11256e23e88c08e771cec5ce895a92b32e2c4ac895e9a23221418b44ab9b06259c5e38bd30bc62b5433f84ab07d6344494784e509e613e45e18b97234e17d45478bce9a2312ac81a8ba91b06259c1918a5717a6344440787dd15aa19fc5e384ab1b160c3416d851f2bba4c7c2ab838d179e0acc2018b969b172f4c5e392571791360e44984ab89562b541f58bc717a6259c59985e3064212442768bb89abf080c8eb81610f0912ae56a867f178e2f4c2558bd3023a57741c081a2895719fc5d48d11102a203c5998bb90fba178c1f584e9251e0c7c52b82031abe024425586050792141483c8785179d12ae37295e109560a7c8908bce9abf2e5c6aec38d0ad12e7639d84f31739356e36591fc9aaf024428281909aa71b447e64d159976164a5cdc6cf254d1b7636e8b9b12b5344634c867f15a925764ae895a973713dc2768b9a9a1f189431380b88f8f1f1c9424d0ba9fa4c5a37fd12f0dfd341e279928e8dff140c37f4d0392c24042673c30320651cae39584e099b71f6c3f585c09943207424b4b8b89da13e45c5495989d62562639c92f09da2b3224dc49b18cb11ec23c8203182f07f40164ba781523f8a5cccb99082a104c6e34b999ea210746e440218042104c20e8d068523140c048819302c2080c0fe8290966b04740d1916d009e4b4a554cdcf006202f48364a858cde166250ac1b7293d) (ReplayFast.packedGroup 6 0x177caf58025092213c44cd4b8d971a13442648be8971b2e242638b8c96f730a42648ba48e8317fc1d1874096d7351c6a785bd1a652d1e2ef9394964b38bc5f084eb186d2c8e064806495b739d424384ab0992264c2768c66948704447e188da946f1f3c73a49cf939e31bc2688bac939f13245e3436d9802131c5f541298cfe2c8c0948b6b06da3a1c3558699101e08145218957169e423c7c4494989d22522480c90114861aac4e78f890ffe3984a6f8f12939f2d2c5a394df139d244e0ff8da32b8d0db633f891302522dac7018b270d2e203c5918a3728960e045a78b5b0f560db44ab4a378cfe2c9c34b880f0d56255c1028b25146e178456d4b258cfe1a5c40687b5102a1fa43558b2509ee2deca28877105be248a5bdc5e116f60b7c5184e038bf21b2c2d4820526a643644a3c7030591244e5b585f9241604a2210c3f308411d067f3874107cd04a60948fa516461aac33f86730d2e203c40a880d0fd21ed45b58e03268e41dc4a39097251e17845218913146a28c437382df0702512c5bd5077840a2daa592cb25168e461c4e74e03822e2d748ab82050f861aac33989471c0641da8abc20514662fee1d68c7f17f61c32701c205129640440aa90cd1c0544ae5ae8fa522ae1aac8959076a2af42246b8c6b72a0504a65b58b23235e04a46b893470cfe1a6440a87e9101e1aac1029157040a1ffc4a5919529be248c9cf845d128535c69a3867f0d5608146b891c5a12e4a3a6b8c5a914664e7c6b851af96d644b608b83a709324bbc5fd512b8bba2de259ec699101e1f0c3ee8117090e4c7c59e49538d5644aa480c90112a6537c4a74fc384863afe18e8b29ab762eaa591cb2309fe0774355867f0d2a2ca45b58fc3021e063c9108ac102ba3afc90c8a43251e13a45b450e99c960dca75fc67f16462dac08784ff03ba063c9108ac10d2a05745948fc30d563afc59f84f5251d2b0608784ff03ba063c0ca8205029600f48ba8539037242420d1c4ff03ba068c5608da09fc726440fe8fe296c3077427f81950116486481c92d303452ca659181dd0cfe1a6440787c30fda2dac1d98fc316c22c9c0878b5b101e1f0c3d586b910860e0459485ff09fe063c0aa842d07e246945b44b298d72203c3d5884309fe063c0aa87c3165252a459f4b6189fe07748f0810f032a063c910814b040a00f41d19175273e0fc45c2950f25922d827e1cb4f076713fc0ee811123c6063c0d1922107662b04a104b6b8cfe1a6440783c916f12c8e7dc8b2296a702448744b23964604a45974b238cfe2c8c7d2939729060e043ee87c326922d4a591ce810cfe1a5c40787c30222068c1c08fc316a62c8c5b54b53a9ae188c59ecb3916d62d4c94f8b5e9647140c34a8b2f02ba1b448968b22965f46b45bc4b239646115c2308b3c96472cbc59151ad8cfe1b4a8d3cffd162d3efeae383ad1f7e3e5a508ca090bc628427b1cf631891182e2f095028c130d14066860b0c120ca483d519f85522a0a113c59f044d466e1558a36a32b1aac339890113a644ac4dd518d8bc22e728c3c54904260f042bf46018b520572085c50302ba18041d381ff040e042a50ac161142a48128bbc22f1e29458e98a88950455457e014895a948717842ed8a42a2b313b4275897a94bf118452f4a338bc2177c5195157a51e579c2f08a429d7f176c2ef8b3c929b39cc75f8f8912993026604805118191c3e2f684f5070a1c3a8aacbdf004a30d216fc46f0cfe0b7a8a8c5df15c144d63558e990ff244be2f085df143d2d06190831f12312b6e86d8b4085bf15249d283c10afe0b7c256493795b624c4012893696a30c8418f8910928f28dc4a38b5122571784af1511f8f9e298a886c7cf12d50a4608e82908df3133437c5103819e5412880c67d26091db632b876c80cf10fc03346138586184a54cc0cd1531204e0628812a1ff167ca5b4e978b3e3a5a87ac5e30e3943b628c8df89c9715447254e3b8ce638ea63fc47918fd43a627791c68e531a343944d6b8cea35aa758c4f3235d2c563448eb08ff717ac3fd451389f2144a411c4ef1045015602a952c8f4b1aac3d2476d8d5e1db2065c0cb2c7100560cf801480cf067c0334b13899257a254cc43d22b1292e5258a9894df2c542f185db1625292e52594bd09a229ba6fecdfd099a131c4be50dd864629d2496c92d0646286a4a5ca3b1295436e51b8323128d38064c395fb1329123e4a1848f29261bc44a2ca3506462512247c5610d720c7c190891b1c02123c48c4943a18a250c1918a32a18b0c7c1908916a12f3b044ab908f8646291a4a8d08f14820c8c4a8508f863e0c84492508b92f61bc44c65089935a0c845bc4f85a8be515a794cf290c6e3e1283fc203299541dea2884911f4541be7f19208a0db2b8c27c893ea0b70b6445f5037a06e2ed42618ba8a09f26b42768c92a09730fc27989869b23364462750378992133c616502185b2513c2b450199f6248127cad32709ce13b44d44e5585ae395427384f3133939567ca8e5495cf2b9c27b84e9126d2b9e57384ed12653fe649d84ed16053fde57584ef160d3f9648884f3144d2d065a08f89128d2fe612990ce933f2fe44cf84eb12e92fe627684f917f13aaea368eab09f2300a7f1c3a9072e385a7eac81d22d93f4e714928e95f319cc39f928f0fbe196433e867f0ac62be27e8c4e5092b))) (q (ReplayFast.packedGroup 6 0x19fc0948699101e1f741e1918f069218243588ba506423f3423dc4c308f625aa358c6ab24aa38ba304c349166a00bc33f8699101e1f7498f848f989e130c63c43c3805e04a434a85fd069222ac90583c30d6a1ac21e1c67f0d32203c3ee86ab0ce60f0c261848f064257ac5ce85dd17d5123e886847ba49a264a1e1c67f0d5650e4947832124aa260a16fc67f24aa0b7a1a4c02f0cfe04a434c880f06924e041b6c67325e20c84af5836c869300bc33f938105bf273c4be89f0805f04a4017834907860b7c247847b09ee1ae4293867f0d3220643bc88150dca203c3ad892b136a23fc8f88d1b253a20dc304447b87860d2424782df08f619fc094869910321de4407875b04cb263453d8c610d6a1ae468d82ad02ea0992247c2df069200bc23d87cf0d6a1a5435842df891e0f0c1a4802f08f619fc0948699101e1eac16f897109fa17fc3a089ff0bc2176c3338a531506405c1c086c320220a040aa83f1105127fe355867f251e4914190892a92e319fc34c880f0d5651ac42e928f173a25c43ff82cb11fe3cec028859f12450b7e24783c3069200bc23d81291c061f3c33f8699101a1ed440a87e9101e1eac355885d12e217842ef8b9314b6405c16f83812896447a4b8c67f0d32203c3d5928f248a2e7486289152972246a42ed4af16824a3a247c3c3069219fc094848f197e27fc4b8847b10b927fe355867f251e2a3c490448f805e1f3c1a4847b091e19fc3698bda891f0f0c1a4802f08f619fc09487cf0d564fbc24743c3840a0d2423d867f078621744b8c4f70da626b242ec67f0da6313a1e1c349005e0f0c3e7885d0bba176c663485d8cfe1a6440786ab10b90f0e1a4802f08f619fc0948699101e1aac1e1918f10bb4a3c1e4908887870f0c2fe867f0d32203c3f687ab0d5619cc42e815506320c74192823712e20c84af58b9d26ea17740b495fb17d525c63658c550da625c44ce93ff1f8d217633f8699101e1f0c355867310ba0c84af58b9d137f1774608485d8da625c4a54899c878719fc3559439251e0c843698982869300bc23d812903ba13fc087818f02aa0f0c90c94f50f9e0d24100885d10520fc442fc5ff09fe28541ce961690bb00bc08783c303ba464c3e7921900ee19fc0948699101e1d6c35a885d09d220bc548485d8d6a0f0c01781dd021e1f3c90c919300ee11ec33f81290d32203c3ad882f14f520a633f8699101e1f0c3558829234a521c9228a90905319fc3338fcf251d0d2601781dd021e0f0c3e794f5243204a423d867f0d3220643bc83491aca0c5c192882910ba13a45448f9913fd21765388f9913e520a665f86ab248a2a8a1e1c02f07861dfe0ee810f23260814104850f812e02a48db8c97062d0f0e01781dd021e13fc0c7815508f619fc34c880f0f861b4c6088c932952313a017c12908f600bc6a383c3284e3f0c102867f0d32203c3398a7b131a254c62243c3825211ec0178d471f860814208867f0d32203c3d586ab212e4a3caf385e114f640440aa877f108657ec1e1803b124e143ca40477f8cfe1a6440b87d7101e1cb442e891b14fa4d840e19547236203e496d90d70a2310fc060832918fd0f0e33f86ab251e17842b084110d3220343da88150fd21d3c40787ab108657ec1c0803b289624ac28789bf1526152410982df1f3e15fc11982af07861dfa287c4110cfe1a6440b87d7101e1f0c39681c32a8e43348d892db21ae143c28880c1064e217c4144fc39f8641fc33f86ab151e24849d3928ea0ff19fc83f4fc38cfe3f0c83fc6d31b153f36190898c9f8719fc3698c4f18f219fc34c880f0f56210c1c08ca70cfe1a6440787c319261d747d3815507e20c747d2c269085d351e017849705ad2fa60ae83a30b520f9224bc0910a0a080c83c81fd22c500be094847b005e125c10293eb0cfe1a6440787c30d562fa4a44928e892f125c16b4bfb97b2124224bc205005f11ec09486ab0cfe00bc9f782d727d6123e5fd848f251d00be017847b0252125c9f586ab1f4a351c2484fa5864226b224bc47b005e4fac33f81290d5617749478321211500be087847b0cfe1a6440787c30da6125c0aa8319240a0c74134802e892f125c7894a15913a28540164f13987a3004a548c88892f3f3463c447b8252125c23d8e61022e11ec24384fb093a0eb433f8381249e1aac3e78cbf03462484827928e834713ec08b81dd2356068a730c1171cab13ec24e83af22da11e40fe8e1688f719fc08b84fb093a0e04927916d08f611e435583731c5f045c8b6866d09f6127459a8e7517f63f8c83f4bfba7de24849474b3589f6045c0ee8b35032a063c7f18859807a4eda24bc117092e2fec094867f0d32203c3e184971f7231bc10288170fae1cb4355901102aa50fc94785e10bbe2a5448b8a5b10b2070c8d8954726c24b6c01b80c30a1e144463fc327105131be1028be986420c7c48d891f20220554866891c892f38bc8d68497274e04a45f48e2f18de46b424b86ab18fd38ae715831698ff39542484497822e140463f8f97092e0ebc23d8c169c5f2fa40948c6f1ae319fc35591ad28824a3c6a3c5df182131be1908d7113592fa65f4829105ad2fa6281811712fa0b5c24d913b20722eb6101881c92fb520c81c8397009e11ec01681fd05ad257634a897d099225725d2c6ab1df612424cdc67f0d32204440786ab0ce6) (q (ReplayFast.packedGroup 6 0x4c6c35848238252145430186950692354a28ac515025219fc36c802f0d56208c4148175106e509c84b928f0bc22a6c33f86ab251e178434c88190ef2205c3eb880f0e5a1044266901102aa24ac0e1954726c246c41a381ab01f2030c19388692c3120de41181750a7e19fc3558b41188a20dc94785e114f520de279898c9053081428a48238bf60814a2e45158db204a40178515104605d441485dd274d20a698d86ab151e24846c5849082eb17ec0ba4823a8520b5a28ac1290f9e00bc09486d9092e093c33f869910321de440b87d7101e1cb4208849f1052208c35b85dd135a329c26691b30386551c1a3834b035628344718325064e0abc10d843f0e0e0c6437a87cd02aa14549b091b1296600ec0404823905219fc34c880f0d562e7441b8823135120de547908890534c6c41485dd189d20a698d86ab10520c849ac849090534c6c4c6450f8a1e2d3a36cc82902521b6483b802f263620dc33f8699101e20543f4890110b31a342a68bb30ce211f41b94837905241dc01781290cfe4c6c3e793470d56425c94785e1148d20a636c9077025200bc1008209263619fc34a82d70f9e404444c81611c960e744ad86990b6e203c40a8b4f0f861d3c1f3950f00c228e45b2951913a11c2e27b94aa8db300bc09486d920ee4c6c355867f0d32203c547894d16891b6683b8129071e2de2287c4f7129110ce9d5924e82eb13f46ad916503ca10cc1d8414188e22d4a094c02f0252050416f81750e1651ac355867f23890b7e0ee810f2326011c2874175825200bc742814122c2425c8d086ab291212420a0c2050cfe05d434c880f0fba00bc09486ab1d0a05048c782df0e16124419086d9211249344bd470b9d0a3bea16fc141025200bc742867f02ea1a6440787c30fba07740878e372326055404586b10e1619fc34c880f0fba05840fe931f1132256c16f470ba49a52a464946b1a63e313a0a0c175005e04a435588ab0e1625b43588491028226fa358c67f0d32203c3e187dd064243b44bd924d0d622672385c02f025222ac74281750d5650e436c91a109211b661908a8f1305182646085b682eb08140ba802f025219fc87693970fba1f0c30486d9263e2ce236cd24d16be1ac6a5481552409182698f8b4482eb04a4742802e825300bc355812902ea182435886d91bfe4fac24846d98db2134454a849109ca44f236cc117227a139424893ef23ce2e4a358c67f0d620c8418f8699123e203c26884cd0fba24545a0811723ce4c7c49046b1929613442668771128a11dc08b958b23ce0e049278e728c130b5c0bac129005e1aac0ba86090d624fac24885dd0bbe1b641028c008db3133410294388d63045c102913d23ca13944cd83811ffa3042304c175025200bc33f860906421a6440787dd0d621b644c0896f249a08144d246d986421334547820513051ac608b820523ca0e0492790888c1319fc3048a8f040a5892304c11723ca0e04102924f16f105d60178129207605d4102867f0d32203c3ee86090d6212140a08c008d634c7c61e4609899a1ac20bac2050d6e19fc34c880f0fda1f0c3ee8129005e1a540ba86090db24c7c60046d9a07649341018c891e2607f41f9815511320c74014895b046e4cdc6234609a0764e0461e41758252133433f802f20764e046274129805e1aac33f812902ea182484b86d927d65224a2846d98d5619fc08b913d23ca1b0435f84e5133635c4a2885e1152a51ac48b81c321ae15cc9fa460985ae05d610281751ae205d40948321235a26b20bac205005e40ec0ba86090cfe1b4c60846b18d5650e45fd46098d5619fc2ef8141092213c43698c3c82eb00bc33f86d302e90b7e4f38c0d056230220bac6b902ea30440b3869b101e1f0c3d58c9301c711c4944846329520fcc26d803b01c6069436c4175a076313a0a0c6ab0bbe13d424841298d5619fc0948a3302822cdc84b945082830b5c094c205165d00be094802f05be050427e81751f7e08141b68741206d0db60ee810f2326063c9108ac12bad05d6094802f05be050433f8699101e1aac0ba836d0c12116c35884c3090a264c8c68a7e890b1aac2ee924f090a4a3a358c129005e0b7c0ba8c4f0cfe04a401782df028205d41b68e9b24a91826094802f05be05040ba836d0cfe1a64407875b03ba043c8c98d5b00ee32fc417847b94f6130c543436d86da1774247436d869219fc34c880f0d560db4947847b09862e74242924f132511eea848c4e86db0c844c684c313310d260ee870a82eb0504355867f022e121c7cb8381249e39540d1892102ea1244130c7cf197d05d651b8ada828319fc34c88190ef2203c3ad86ab069208147df8141063e17844f684911f320aa43a6832505ae37f40ba8260869319fc1a4938113e10d2633f8117090e3e5ca2689ce85bf00bc1a482df06da3a1c23d85e10bbe52bc2618a5a88f704a4017834906da0f0c16f8e87174a116e190831f1682130c48d436d869200bc09486ab06da05046ff831f09220b5c9f5436d85be0d24017867f02521a6440787c30d56045c7408c6f13362e3410083a708b63f44a35928e85bf0d24017867f02521a6440786ab27de0b7c1b683c308f621745478bda88f71f743558b9d08f50f0e0ee84ff021e464c42c818e86db1aac08b8e2f09f62ff216fd3ef0cfe1a6440782df24aa0db21a4c205005e) (ReplayFast.packedGroup 6 0x38e355802f006e038c86a8f0b005e038c3558037022e3f4c8f28381234d038e071802f05e204a417fcb5112590bc61788321127224c449d86f912650bc655c8ab315761be455a412981c600bc01b811701f211dc8f28381158a0c8449d81fd249e211433c8aa7116e04ac94b40f9805e03e419089351272361449d40f9a9262cf489540e385ae00bc01b80f9040607f409488990052256c07182b528122bb2071c02f0d3a203c3ee87ab0f864c7c58880e28253059c09442b5a82e2baa071c167005e1b4c0718ade82532ba434e880f0fba1eac3e180e307922b7a071d31f15d6038c58140f9821e140c24d8381207600bc714924f162d020678590d4806f17742ef8ade805f00dc04080f91f7e00bc9e540f9806e03e4040802f0cfe19cc34c8811133e043c15a86b50d7230c48aa4037806e00bc09482ff05e2254455582cb28de19fc34c88190ef2205437288110ce61cfca708e1d11da23c468d929d055a3e642208325064e56f418b87731a1a18641098ce885e30bfc04082f11f7e03e427e867f02521a6440787c3006e00bc0ee810f031e53d40aa820115560c7c62e94790922217c435948685ff0bc43e780f885e300dca448037005e0bc44a8867f0d32204433994790e7d0bc607c803705bd0ae65328a75150252e452842b5a52a0eca07cc081005e0ad407c8eab1f7e098682584ef09ee269a07cc037005e0ad44a8808104c204a46578fbf0cfe1a6440c8779101e1cb420882b92022055407c82f11366070c8d8825906950bc633f869910321de424886ad1366070c3a68a0081f3133433f869910321de440b87d7101e1cb4432892503864d84aa391b106964da407c85108573261c53a8e9313e9098633f802f04c21a6440c8779101e1cb415a803705e22a54808815505722494532841f23610ae62f682b912e90bc633f802f04c21a6440c8779101e1d6c01b82b512a22aac17889a7140a3ebc60142f18cfe1a6440c8779101e1cb480889b302aa0ae60e191b10e9a27a2130c2b5005e00dc52082ff12a219fc5b1928e810300dc01782b90a2a254404089ab04c213b4648426184c236342484081806e00bc28a82b90252254433f869910321de4407875b0fba098404084e50dfa0bc438b8f990552434a38bc90d09ee27d2178c11705e2127237ec92509da2a2a130c26127dd145615c867f02521a6440c8779006e00bc0ee810f2326145454e8a09208e38aa28ac2b9006e0e761c782de857319fc094869910321de401b802f056a0ae44d58a9d1946070c3a68a08810319fc04042b992a219fc34c880f0572519493d42b98bd62aaa15ac03705ad05de34c880f10221f746b540818eda4a3a01bc205073a0ae40178037025239844d98c5d198613dc19087cf0cfe1a644078cd50bc649ea01bc129005e0e7415c8515136600dc27b84f3187d00de65783210cfe1a6440c8779101e1cb40e191b306964da41928327063205540bb91b1006e020431a82b11412284493d40818822093c06080810dfa1da437a8699102a1d3c15a8c5d2ab6086c02b805304651456101839d0a02045c0fe8ca0873b08141ce802f18350e7666e802f18360e7401782b90cfe1a6440785150e2e0c846db84910cbe1f74661876f18b91c5e3ee89751356261c358c5e91ab914561028515077208143588cdd18351ac6190867f0d32203c3588c03181613cc93d46b1864219fc34c880f102219cc27c802524f6324228ac67f0d32203c3ee8975040a26ac2f48514873b08140178b3b16ea17a4358839d1d0a2d241c6950c873b1ac40178b3b16ea19fc5aa839d077313ec08b849b22da3f8c23c820307711ac60178b3b16ea17a433f8b6f0e2e2d243588b55022e47941c092508db3553c40746b1805e19fc5b78717169217a42638697101e1f7428ac20303fa15a440e84858702562a15cc10f057207f410185050122064c0b09162857300bc60d82b9005e12142f2916119a9121610286b1005e19fc34c880f0fba145481d84848d6319fc34c82b9005e2cd462e880f0fba14566ae8cc2857308140178c1b057240ec017867f0d32203c3ee86b1194630fc2f4838d0a291ac601786b10bd2330a358c2b9005e19fc358903b0cfe1a6440787dd090b312481d820303fa484c44c915f18a10ae6102802f183619fc34c880f0f56121401786d918e20ae465146d98cfe1ac638b8cc2890b081433f8699101e1f0c3ee802f090a30fc5ef8c271ec6312461a8fa7082615a228ac569194512162818111005e306c66e849b070219fc34c880f0fba15a4661439d9692099626186f082532e04017c67f0d5600bc09486d90d32203c28a8823090a14fc1ce82650d62176c5ce8ec1092220de27489a28d6300bc36c851510461214094853f073a099433f8699101e1aac4da946f1739099633f869910321de4407875b0d562d04333826509210e760178129090a208c28a867f0db21a6440787c30eb61ac410081dd0a0a043c0ca807729ea063c29f8899073a51bc4178a7b2a1e2a42358c82305ad121636c88230a2a32fc42e867f0d323b04358880f106e1214369485d9046145433f86d90d32203c3ad8129021e141465f82d7071e07740ca8077105e2a8a411c2051046145433f86d90d32203c3589381106e176c58d48378d562e744d6482981f20202358c129005e19fc34c880f0fba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d7c2ed8c2115620c8c22f46b998c626dc27b942b247e3322322ccd90c730c345cd8fb51fbe10ca1d9c3b317aa4eb465a460b88ae30721d9c30d0d921e5431482db0766182ca608f6b1a9e2f0c1ec8f5e8c170c3436482db0f2a18a47f5860b0bb611848528f6b19f216cc1028e4f0c8a0a7c31c89a11005191685a8369210a403c6e8460b861a1b2416d83b30f2a3fac5e9830d0c16496c2b985b28c17132c2628c288c1310bc28345158c8a32721dcc87711864cfa1adc6751af505ce5c083b902e6335c28a830d05b6414481881e7173610cc035835b2b4614e48c1831c8a2b32bc81a903118ba12fc640417399ae0c343649031062653e47d985ab0c524c3c7b582db1dca0a1c082805702e6079c5cd805f08663a8c147909d2c9e01ac1f182cd1b9638fc7a9824f0072066c6b04173861a1b2416d8fb3261e3b9481890350a2a05cc4d94515861a1b2416d8fb306ca3d1c09c8e3f05c22c720b9c261261e3b9428a80f50c5233540b9848b08de32020b9cd930f5e1d3c3d88cf519ee0a7c1a9909d1d463be46e5806102e608d450888208a2b2bbc4fa821318a10ee65c083b919ae144681a830d0d9240c482882db076610cc207c40f175e2e8c25f8bbe88670c340f38ef900bd103e2079379098231c2207d35f187d0ee666b830d1fd61b24186879505b616cc2b983b324b62f3a1d9c14325050e765f384ed12d50bfe728908685e30eb428085ff1e0a10dc02388bf03fe024c055840f20350b7e4c684ed18750a6e48c84f914b105d627e86cb22ca45fc70f909082831b2c8b285fb1ab6168c467412989f6385424e410b821613e4275891c8217245c2768a5c81f32424274890681c704445b040818cfa366c3a34037921613b44fe402f806e00bc58e4037805e038c07c8ae70252042c0ba8081053600dc34a81dd021e53d439292dd02962f2c0958140825303e401780e315ce00dc08585ff01020e8c7f38077273e03e40ba888d22ea0fc435a802f27661a64407875b0fda2afc4178a2e821703e4017808101c600dc3bf8e9881f300bc0ba80e3006e1aac09480f9040a0bfc516839c81f303e401b8129005e05d4355939f111a081417f810a81f30b7c017817501f204a407186ab05e20bfc1ce42df805e05d407c8129053600dc355867305e20bfc947924b111a2b1451790ff0c0a5342094c17501020a6c01b869503ba081408782df29ea04a45e58029028311f43048e4a8253020401b820505be077408784ff031e00bc0ba8a2d01c61aac9cf83a322ea22341f8928f0d3204a440787c30fda543c0a08abe873b435457984cf15a905d6040803722c2038c017867305e205d417f9135101e1aac3398699111a1d1c5178ae3127e512c1f9836d8702144a178c205006d0a6e14d80e3005e2b9c14d80370d5600bc10282ff05e228b47e942f1805e020401b80e30536081470187cf05fe1aac89782f117ea2adc49a8ad91596133c9ca42f18d562ad45728ad712662b242648b46853700dc04081a389fe0db20a0c31f144904a6a808ab481c700dc04086ab005e038c2888fbf040a3a14897906d1fa503e62ed915081c740ec1d94037810200bc01b80e31ca600bc040803701c62b9c1ce83491e19038e27286b50d7219cc7428117093a0e040718ff926921f7c49b848718e62c4c57a84ed1269038e7428b3520ba068a01bc02f006e52ac58b4037805e02040718037028200bc04080e3006e04a414d4037806e03e45794037962e00dc14dcac502f30c8449f403783ba13fc0878037031e196c579815515c649343ed90291f6e1d1a0a0cabb06420c7c49d8349145104a61a4838e806f151c01b8fc481f3469c58b838d15c5038e04084fb022e12741c08e850d5600bc0718e61090e28ac0d182ff15f1038e27d8117093a0e0474286ab006e2be47428b3507720bfa040c0f90102038c0178fbf1f72395a07cc0e3005e04a401780e3010203e416b8fa90c163f9207cc0f902533c2c98d8117090e3e8a07cc4e50d3a03e4407811705221f747d493490702126a07cc6b52a063fda040c0e3005e1aac34a80811f7e081417880f915e24e7c576867b251e178409440f9805e038c040820505e23efc20886ab0d2a1a7486a880f102e20642f08a2d0e5a1f5c3bc8a211436214c42a8a2717d224444dc81c32a8e0d2c1a3843f0356033c15183250fb21bd40bc81550631020614d80f9005e1aac0a082b50bba02020a0c0f9005e1aac0a0417983864d844148178853703e4071802f0d564c6c08b84871f46050686a85dd162d03e6071802f05e203e40a082b515d20a6c2668ab9064224e408792192702080c16d813f0cf607f44798aec85372ad41908933021e48649c0820305b604fc14d94a082831a7440787dd02824c7c58341418d3a203c3ee851502822b1419083c9127505063018b530282196c2198b028a2b4c7c57542f185ae0bfa07cc0e326361adc14880f8821728b494740e3805e0bc408580e3005e3c2a071c02f01c6145435590d5040a44ba085c51501c600bc355810b022e0814897928f21aa196c7e991e723ca0e0437e8ac709a22b7237ec6ab0ce61bf449c8a2716020fcc28946fd8ce613447e58acc82171aac34a862320763e8c86a85e10bb6177c50f810b15c11456071802f1f72144610282fe81c700bc07182f1a91a51ea094d623144d) (ReplayFast.packedGroup 6 0x9461288055061a0b6c025810506aa0cc4304820522d20dcc42a91470492103c2ce828c8c270fac48189dd137a276c33b8d9684a30c3471982508c1301542cbc30d05b657947598820801b00342e8440f840a17cc8b482cd10aa02ac8394331861a0cc42db85970ae215ac104820100aa228420782490c12078c0e980b90c4a10142e746098b2e080410483310b6e22842ce82050519167616d922b1cd24fca198c0550b2e15ac2b8859d06620924364857304120804450860903c6074c35280b90cda10141bf46099af21f5417a4331862e0b94198800c8b2f01542dc85b3061e155434382db2bca4ea475993d48a2345a42f9854f228e0b94afe844f25623fb4400843390463d9a20bc3550ba1103e8a382e507670dec2c042f5861e1b241b442618ae616120d7d5810a8103f6134831c815b0c34366882880ab42cc1868055015a078c0e9918b086502b605686cd061a0d9407e81b7175503f6056830d2696404202ac30d015a1b34414830d05b6015418680fd1736224405686cd06c6012c0d7952b04c2018c92d89e484c31b34186836903c60d8c10282610b6a18849b841af83e6525c2cd858726e2082a07ec30d05b602b430982c300aa0c3436680fd05ea04e40d742f5861a0d94197828c83f3012c7fd867111ba154410541af87d6079c1a988910e760bdc2c78ad3143a24bc5678acb1d160c8c99d4127817a03146cf40fd815a0b0c0258063061a0ee2031c57306c1015605685a700c60c3402a851101fa40fc02591192a56284a031c0550a22018c05640fda07e02b416180550b4e012c1b083b2813b141c8e74055815a169c18686cd0c6a0bd47d98153207e012c0d7836906c6078c09c840f04160d846b29085005616144f28127108207e421c844f085e03f402a822f1a66340401082531491015604e8ef71e2e3c647168f1b1e3e565413f84a50352015207ec42f01fa3b3c7688e211da6104c2528b88824f169c2d08417024e34d42fd930b087218241178d451a9e350c2cb8d008c1318240648f171e32278479146099a7234ec69f8cff0b2f10742bd8b90824f049c1178b6a824f3bdc0938f22882f345c31a84171a6a17ec98594bb0872165c07ec0fd1dbe36bc765841d17f103f66938cfd1a5e34a46898d2104a603f22cbcecf1a4636b47108ec91dae0324294841d00de3b6c0d486de882f1c943bf8edf1b5e3b2c771841717f1103e366830d06c640bc81f836903c6074c335866d0b4e17f428f826127b6208411b93710c0a0dfc1c091f30d722f1a0d7d03f00960c343668fb30b4e0b0c0d783531aca0c5a17ac0ad0b4e0c343668fb302a640fc0258063051a0d846b282b905ea54ac4f242f5861a496a15cc353062d018e817903f0cd619b418686cd1f66054c2d3824f05864d2c2fe85970a3e074c0f1813904c24f6c410904726e225041bf83b50822018c6968db30572433a031cd491b9638fc7ac952b00c63d9a15ccd2d07ae3bb2130c1f926e105ce7a48e4105c23b9a09bce5b1a0502b60b9830d015a3f7c5cd40ad82e604dc20780ad0dea3f7c88a82f5015202ac669862f0c8902b60b986f50b7216dc2a692dd026e103c130830d1fbe002c88a8829040a15c42b98877015202ac35f8609086e18bc16d80f50b32335433c8f2910a619cc34b880f10221eac15c8e01214602b4546485398b60e1460c46f5861a214a342d46928a118261f58963175e29445298ad1179a0c8c342928e82e705cc09b8801179d05ce0b985b90ae604dc1d9c585179d05ce09b833d0d2a05ca1b0cb5907750d5e18686f482a7418c8328362826f0ecc0a9813705eb0c3434a80119fbe2e6c0084137876656c40a9830d0d2a01047ef800b0ae64454102820117364b742db80a9014e02ac8db889110be22842918029026e2c3471f8f671b963d6407e8f5284a30c3477c955482a70c341d9869505ea054c2198205061a0d84186889882a709441d9869502a6079c44882f50ae608143398e290d2e203c2c28a53134109461d9869502a6079c17a8209040a078c04985b70ae215cc100825111ea18241ab415385ea0814186828d02a60d865cd805f051e14e494c82cc851b3be40d7836082a70bd410083b30d2a16dc186857311ea054c1b482810b0a2f0c5cb845d17a5054e2db830d02a62244a4e8e690ae215cc102909d10ba161414682cd1b56208c6b38de11f0238448b8482197560c723b4c7691ee10bd618683b30d2a56c417a843383ce004217ac3b3061a05440a98ea50096230c02f843305ea453c410820b00563fec09190be90431b3cad88fbd206e550441048c3861a0eccad888998d2a0042128d57b0272094243bd57b0d1e04ec17e486584ce4e6242fd57b293a04ec6ac41af82a206bc8a9485da13a080434788f505f210bc283918090ab22d41ba82010775214e3648829a81e4a0a411cbb929862f0a410cba9178e2e5c90b8bb88fab1b241a98fb31df10016019803100091dfe76492b31da51da68528bd28e4b34c46954717818a072a37ec66f0cda1f5237acd4d07ba3d5a35cc3e107aa3512322cf9b0c6e3cea31ccd4d07ae3d7228ac5151965117e46d82da87670ecc31c8bd50c72117c37a8c6288bf0c345cd86390c8a1ae414f805d270a318c4db8c8705b603d4102845e8d73318c35c86f58982321a245d5b90a71117e237848b0f5e)) (q (ReplayFast.packedGroup 6 0x247e33a90c2923b0fcc329491b8a8a226248cc5d10ba6156c2034915a75200b23cccde51b8634246eb87991b6524461cf88da9187024c06a88c2921b1e1c2e848c1ac4e2302485cc8109863172484cb7b0986133c5d8445b8d2a167422d84c321b5241e5ad84c3169d240632c84ba906f114483942df85be13dc41b48ff89b651842388c2491db186c463c55527b1230e9768466918330442f68aa290431ab464f45938b2629142c98820914b02cc12695ba91330e34999876e90ff13fc50a48778d32203c94794310bc62aba42fd47f2306481242ed1b71efd216e047802c85730ae455685e31541047e08f858890ab0e542fa8c6a90a702dc9df46b98cda19ac1bf458b8b161ae46624831973e2eec652482998c24dfc62e42bb857632b222dc45b063e208619089288ed351fc6fc40a181420f6c1ea8f7a8eaf1ab458247278eae2e3c2f68a4e8d73178c2f48c1c8c8b191435c8c4c8deb124458b46b9870a0e246074645870e0e245f146139f3a19122cecb411289164e191831f12a9162e2f285e3181d162640e906e897719d480f44b982ca4812219d0cb1925103e687859286fb06a473e4369880645aa1b2c44d0ba50d8633a867718950d4e3038cbc85eb26141918a72858f0b1c2f385e50bc62982163c2c7153e17b460642c78bd217ac53342bf86660c6215dcc950a1631ea15cc5e70bd6331214cccb5193e142c64341f9911a1a62008c1f900221b3c17a4011861a07e4008911505b604ec05580a7264107e64498299061a2e6c14c81e703f20b1c15f82990d9e0c34008836502a234148b941f985320c345cd81f904ce0ae4186815127360c720fcc299061a2e6c14c830d1f5a0a64186801100960aec1478353059a0d84418810502a2444c25881f886c3359440286cf10520c7215dc05f053300448188299057607f4008959f06270974a8a87268577004414c825d05320044acf871b22321c8a14cc313061a004415d86cd05320da41b186130bf61b3496c864c85330c3414c82da86af15cc2da4299a06a0aec1898299020a0c3416182c7009642741ab8201114243a431f88bd0b390d5e2fd86cd0b6a35941b08647085e113c68842bb861a567418682db053216dc18982bb020a43a215dd035053216dc189835705760eec10c8588857716dc987830d057652d431c86b88577007c301866b0576099c006801f04ce2ca462a4357861a40d414c85b7020a4c3c18980111ae60d5c28f837d296a086435c437da13a52442179393097617d420743579ae611f497084b91e1e0da435f8356853300443468313061a0a64366858b05b6012c0a9837d004e07dc43885950c7e1884473429980221a3418682db00960df410081f705310df6463810511810d5e7fd81f9116e19c446e860306fa10b2189c3130022097400883132b3e55eca8a8723020a07cc0164313802240c418682db10420d5c1899035061a012c2db81050dea0814a4884bb086621548ea885b0ed110ce37a85b722d210ca37ac3b50de90d5e18682db00220d5c2a6804b04021c921abc011206a208414f8313061a16e4831926306ae3cf44294357876a0d5a410c30d10420b6a42dc5b70c7120861898821061a16dc98794b50c722792410c31300220414089868d118a23043928831053307cc14c44b9827212e2382c3732a721b0478243138d9a0c34008885b05860c4c348870506a6565a189c85b0d9a0c4c81a82bf0586141c90193b88c274f2416d4313861a216c42f80b505b6012c18981050c2621745d5835518a9184e186885b0586217c81a831320ca0d4c14f84530c7e188440086131042308c7b64821977a4aec5674313861a216c42f80b505b6012c81a810510aa208416382c3201e0c4c07048718d1a23142cc485f90b60b1c18688851c99217605a84511756496462a485b861a1b341b483630362004444082db02721b3425a931d08a249a49b88ec28ff701ec3fd485387d612ac5e28965172a295433a8d969053150429c85192b011f56191807b2a4d1dfe28c8517107d1cee2aa87259766256c01643dd87ba0f5c79346f58b6a086425586448dbf1554a2346b98956278a0a6d64f0299004644980108c8b2f445ca845d178118be0ae83b4802340d400846098c3634546d3459da01a3ad45d5458989562f52128c2511a49144612680a9016602dc452443384321da2198c6c90b1102b628d843280ab3d5c20e8dce80230154056801085eb0c34414401180aa0bd437a830d00210bd602a86f50b72015437a830d105244542b986cf1b56224421980eb9eb20f3c7a9405581d60bd48598105022601542f8833103c6074c3c58787081f105c6b2835521d221fa198c0eb0d9a0c341b282f500aa0cc430e8880866317c432342f580aa03ac17a830d0d9a17c419881e303a60b6c025810506260d8c20785b50ad61e1c2e8926910b5103e2f8861b1a690c4e18685f1058618fc20b81f51aca21c418988a086630c3436685f121664d2c1b483650096041431f841703ea35944508881062710148ea42f58b4e0c3436685f105ea078c0e986a50cd61e1caf285d085eb169c18685f105ea42cc9a5863f00960414146cd65082d09461eb8ee081d709441988055061a078c0f381d305b6012c082813906aa0c4c4488609040245a407588550a22475412480b90c4a49bc349832f05ed) (q (ReplayFast.packedGroup 6 0x203c3ee813702f20adc35b832b0a86159215bc699101e0cb415b84690f5615842f1864318c2327430ad27328390ade09b86cd05864dc415b8d808b2f196432b867f145e2c3c49f8a950bd613cc25d457d86a23e5448044698eda4a3ca13898d1a0e31121a8c6af0d6a21da09bc561151604da094c3a102510cb674f81788657091c8dc8c83244a221201bc03709e6515215bc61d11cd05e62b0859704060d440bc82b7005e301c571897b167e070c1909369064a11a215bc56106a20adc35b832b15c6542460d432b856e1adca0485610b2e0d4453e8c14856f15840bc8a230ac20d442ee8c1b0bc617742b08011067a165c127835113d62b8c524867f065a1a6460a8815042615143a787e90afa08c4119927104fa031c225861506560ada2cbc56106a205e44b985971286589c51149738ac24fbca1f8a2d1201165e81a85610b2e0d443b689a512e5298e5398010934b004416386cd1349165e1a88597206a298a2cbc6b72812165a531c88d06a205e460396271aa22f924dcc2472aca189c7bf435182f20d4401785e9281226e45318a6514fb155455a4a6596fa0c844d74a638bd2288ea1f8900937305e41a885e9287e124684b890086a305e41a890350bd226e432c8699101e1f742b4838d18c21174622435186a212445118a7f0021288e2f49409111a29f466649b98bd201f4511867f1e151246008832d111a2ae2196c61b06590d461a88136883318849ef4351802217a46c084e514e650244808aa5064626ba0f4c30d2bc905e620c849103d205e410181fd0eda1a5459f8ae312f627ac60f8a490cfe0c84158928f0f2e50248758efb041a3054302858906a107a6248841902f200bc2fb920b0d962b8c4f58bff17ca19fc34c880f102a1eac3a787e907122e5c4d28c1503d250cc7cf4389871226e2248c41902f2250c3b6962715c625ec24884ed17fd106620c8a6302f22b8c33f8fc50a86151c55a8c1a883310645244a63a06a106416381790eda25ce571897b1df629ac33f8323251d165e531832312e5106667d8419002205e45458a2d1202165c0948381133e2dfc8364a2d92f60c8c53545979d322a3c6db4419802205e420c8a2d26e2168c302888d0d3220543f481e995c6305485d89ea83af075c0f4441995164fba0bcc5970832080c53281fd0bd205e42c484ab070e15a43f088150d32116492541798bd23bec4808977071a15a43f088150d324ef433f817892ef26341908b4e8833165c53285e9212e24044bb906d0cfe1062532c59714ca00bc55f8ab9957201f255fc02f0f1e223255cc543156929962cb802f0be2482c2cb8efb212e299255bc29f146d2ab603d82131b61165e2cb867f002217a403e86990a8e203c3ee8569071a2ab409b81fd0406162462e4aad8b2e19fc03e8543155a2ad612391d7148256ec0148164955b1b3c402830d00be079caf28333285a1502553c6ad14052a8686e89868b2f165c2f49409026e07f41018b1d1632151c03e8e29061a2a7e8af88a0953b0b6caf28ebe952b24fc1918a2e95170c34544d5e512dd2a161c6954e94ff168c3c54a7d8a8e01f2539c5a30c1127861f882370ba9099633e8264891b0e3424647778ce61dd43bb89e10ff129c603d92c288331064aee4a658bd22402530c5552451297627c890094b7045c8f241778ce605dc32c865721850a562f880b3052a24324e8c38d13a1289e1c38ba0922f0e24513429b853613d427b891688d3081423448ed8b4623b21b4c55b06d1046623c81188e3f1f9438f472f86421cba52cc59f1c911cae276872a94a70334b2d4a51a6921c746664a4f8556365a524c5e90bc6307a520c2b31906101a51bc30d173528ce2fb8247237a56ec687800c945b0b0c62049018eda2402515c38d070e2ea2514c06b18bd28163398a050ff1289e26791d2944b0b4494c9112943b077417f9192942313d4267838513a127be9138a8483f727bc5354135826a07ea2f2c5e509863162504c0c31c3116462a785f30baa16441724a058d5a2a42500c6ab190127463398703101e1a5c32b94a68e071eac4e845e58e06176c2f28bec93ff486c9f9927713fd1c0e62c84c318f90b3638182cc93fb27f426384d1176927f64fe8bc293ff4e6c17b49fd899231da110c221001927be2f685e5155d0eae1d58399113927b6125888293d332742318c6093cf079c29c41e983d21e1a04fc0c3013d278e4f58025140507960ea81e50f0d278632b932493a339943fc49cf856201424e1c28f05a10656361819503ba1b423f3c7e7145d26fe5a78a7b131a3a4c62249bd92f617b449549b9899e118a480c901251d269e2f8861b0b4602ba4d2c5a31b51252e4a589c2934317e42d4935293370de4b08423ba13608ea4c1c321270d252e7238b831c8e252a4c0c39507cd25f60828ebc84bf0aac12f492f8bce24ba4baccdb263d25c680688a512c125be18e95bb12c125b66b694ac92d7047424d83a9072e305a169c04705a5256e9f18cc0929b0fcc916494b855629124a4c2a927b925162fe82bd0c99239e18688e68fcf54843f394de928317a45f0493b840224e207cc0f909da13dc4f7493991663cc249bc3c11ddd24d61d3958a851b2014146492f855643aa496cb4d0642262a494c2471d7d24969ad85dd26d5195632a921092434e2c5ea4645a5be10d21aec64506b9) (ReplayFast.packedGroup 6 0x38435f904502ba359471e86cd204a192c30e81d881c341140b382d70dfe18bc8b480e1240613945668041248e004482382190e4e0fac68f883114962dc418f81d4959b17c42e586469597131c9e34ac98a8e3edc3e287df260d062e1d1854f20ea4e7c2ff9073228e02ac225842f008e062a563c11103ba464a0d7c6cb035d2b0625784b11ff5185e20e8fd905d9088693b82210c2d2afe36285b2894f3f7c1cc81f512fa35ba224c43b082620920b7c7150f06129c224960702dd2af60598abc946b2afc15882ab14692afe53b82a916952af605382d084df09bc1654a5f94be466c5ab4ab990be14e4469888a952f02dc8784a958d8e3ef2547d2df080d2a2e18b828f1efd27ce33a867713e529fe06d82d094fb13f48724a259f0e2892539c8a502ca4032533c5ff1f75297e158919e947f28fc22b8459152d28fe52f8a6694173b842248ee6826b0b6c0258201026a22224e0c9c1055241224e0c9c1055a282a51ccb31172a15464b28a550552365a0ffc1ff1472482209ac66f0aa204d2103c1ff040e00b209ac691026a00b251cc207103928c67448df6945b11449d74a2b90ae3dcc2924a278be6494a470c6af11c1288e2d5830a925b07cc30b491b9236288c2a3892d11323082511c56112b6523c9c28fff09761514609491b98b6332c48d8c18943b0e542174a1b8c52085c79f4241a9ae0902502c3f1119527fe19789d193fe1a3c6cc49bf8d1626ee36286a4934b362439146a38d8a16b435141d59ffe12ec2a281d492e74b7c206411b82360ea4ae0494fa9fe123249ed1cb11052436610838d18c5184e51594f083ab15845c8838d144d04b609681d502a10dfe23c837e8c17184c658860b17a110b6280842c915b2484668416982d24332111c131252e23cc1118d58913b343c919445f8be224320b6cc9502da26ba21ac1fd086a117a43bc39506d2100c7d244b78bc613d425b483784860c5a3abd48320720e5c3378a408e2717dc6ba91988dbf35d492346338f0e4dc205ac0b3016a18ca1bfc39b08060dfa21ac50106d20e6c20182690869165e6e988ac8483520c088903b143908ae09b86df0122165c282857d005e08ac200840304820af438942418456100c20080910a0a4b1c120871383fa02c471c46df8b2e15f401785f5026e158432194dd051a187c7bf46b78bea516c35782ae8207141408146af8bea0e6c63546438a0a02349bd43a58a0a02341d24597826e190c1a485968c87165c09b857d005e17d434a85610c86100c42a8ff1095616e496e88008c8704dc2be802f0b2e077429c94f70bea14142b0810f031e06e4146882d055d1856a6b80e28b9f20dc2e745978afa00bc2fa81370d2a354a171c4030059040ea7b810305c515f64498136896f1c4c4e8410382c2040c0c7444b8bea1004b0b437d8b5e08621acc81d06b106960d2837d1c1506960d081a51c810d461f385b885c722f4919824b00590ade1608884855f0adc44e41798bd612ea09bc137055e00bc0bc8561089626e484b896f046e579412584b70c2a19fc34c8351101e1f742cb857d05c60b7a30ac675163e272c49f8757160a28bc2f182b109da3f0225bc137089600bc4dc909716d21ab41578137158a19fc25b444b855e1a540bc8137005e17d444686150da21b0c225857da12e15f230ac137055e223434c880f0f8605e401785f50c2a46e412391d71252214c87c923303fa080c0aa85d30a860fc47e28fd50bc631848d28c9c8c2b05e409b802f055e223434c880f0fba158484b835112de579412582e305be165e3218a04896f2e144ab8b690bc613b4947444ba372091c196885321f2174c147842722410b8e27e8da320410abe09b802f055e1e3c4468699101a1dac40a87e9101e1f0c40c8137005e05e415787cf0bea112c17191b9048e475c494832d10a6325c93e95bb02aa4e6c7d8861f052a174c335848707e212dca718eb113461d744cc4469864a46e2171cf950f8622340bc8137005e17d45be89d9158a2da410990bb0c0a46e412391d7064a174c0aa82e307e24ed2225c695026e00bc15785610b6a46e419688531096187c32542af82f204dc017856108d20abca1a86bf0b2d0abe09b888d0d32203c3ee82af0d6e484c49142af927a223434c88190ef220543f4880f0fba18d409b802f0b763e5430a86af0c862a6c55289c5125621a443682132176070c93893690696112c1948289055e43ca357cb7d262e291a2cbc96f1aca411c027951c88d304dc017817908d2491c1f887cf212e04dc01785971f2a1a6440788190f561f0c3bc86431536295c54889c51f4e0e2454386df137d190e2f5927a8c2b1d5ca188a2e88d3223434c880f0fba1eac40a87e9127a11a440c87790c2a190c3578aa48c871eac09b81790c86295c54889c5071242c44a789be8c871f7498b4615911a1a6440787dd0f5620543f4861508d3223409b817908d225cc43b864292e728e45188a3f13760e248588a35129f4c6c543493d8f9e05e243bd31712451abe4d78a0f1d2632b2321c5eb262e1db4596894f256a2db230aca2f111a1a6440c8779101e1f744e593170e9a24f40e18b0888d32af498b8a1a865b091c7bf42b784960c5a09bc179002204dc32d867f1c52456c5738af31d3e3c2c9be4137a70240d434c880f0f560cb409b8caf18ba185464d41378d32)))) (q (q (ReplayFast.packedGroup 6 0x1bb406b89de81373b8402c8ee715d203540698ecd1d1a0dac771807501363bac13e863714a5026e771837101a63a3406a8ecd01a2349402c8ee715d2181404d84091dbd026e01a844908261e843cf809b0f021e4413b839288133b8c03a80d31d1a067c06a8ecd01a2349402c8ae910163b2c13b86e10812294a405c04904d21b566b285731dd110262bc86352c650dae0698e8d033e03547668059087e2ba405d84090dd21bcc37687830f4e519c405846522063b2c1b5841129da3baa204c0d31d1a067c06a8ecd00b210fc57480bb081211942359103082218d47748eeb07663b2ca338af92126202a1d9d4ed07661b5257cc0d31d1a03446928ae915eb00247eb480b95d2035476691031dd610fc05d846b0c6a0344692880b0af258ca204c0d31d1a03446928ae901761e84849800301aa3b340688d25015609f413b8eeb1d96172c57a840906d6202c2bc8cde95eb035476682771d9609f477580891ef12bc60b58e7095db0c5473843938f8225d41c9400380a61e843ce86ed002a000c0324aeb9a4a00c40298ecd00de10fc57480bb082a282423282530f3a3b2c7d5821b1ce20c5476e4ae99dca0f547704ae795b637b2572c5cb25ce16049764ae186ea448a56dc16702d62eac7384ad3a19e28b612782531ef23b2a4efd2651a4927763ce8733018e14bc0e582b12039276e36292a8939b508c98b491b85b23c52481c2ab1a151f662f39243243e3f0224dc503023a126a380c5a920fa16448b44587a5b242dc2e9453782c203f483c423f847e09ca18dcf4f0172059418d441b8c060e948b143cb865a46e414e8d5e852f03846d34279a73e4e8a130c45914d507967a48f4309423d1a04fc6cb0a6e079404f8fb30022093655c903e813f0794060809f17a9079620d81e5049a106c365853709fe0f2c8b289a113ce37e4181920504f20592126c09f0d9614dc27f84e50d820f2c8b28539049a279c13042798e020f9a130c2db11a603d436586510b5a168c4d0831d1116579466f8a2d1872246c664424d8836079631f83ec81831b2c1e591650a720f34060940f04f103061e686cb079614e4a07820504120304400409f8d960f2c8b28539013e0f34a0782791002081410483cd0183018c2c2409f93ce1b2c29b86c1013e194427f91650a72161c0608a31062e56ec18e941512de3ec416d856b2a7d0306365916503ea0a5c11b83fd01820f2c29c860503ca09341028723091e25d460d8c8104ca317204fc53922ca1b2c29b84ff0c960f2c31a85270c7e444c1308011281e459c97e824f040a0ed454583031b9e35347b68055006210fc04f4261a22618fc29c91650d9614dc27f864b0a4e279c8b3824f07ca51241f6814902862b4a060c5390182444c130863f1d8e0fb2130c63f0022459c425861d005e0c0c7b440c18d9614dc8b286c1079614e432880c1079a503c13082788b0f07940174279879a0ed42c240c18d9645941e58279134203044f58a0d13ee485c50140c18182106e840853881831b2c29b84ff22ca1b0432883fd0a72192c31a8527018203242c3853922ca1b2c29b84ff0c96149c31a80c10192240a060cd3d1a12359c0608d2c84f31b2c29b84ff22ca1b0432883fd0a72192c1e586350a4e0044a07869d101e20543d5874f0836273469e82331a12359c060c0c104f2015c037843f08d61e747d587d91a3a06a49cd8d18939b14e4365853709fe459432586350a4e03244e68587845e370c2c38f38939b14e48b286cb0a6e13fc32580c90c6a149c481cef31b66161e21f8ada88370fac4ed89dd1206277c4e693950836118a1fec58707f92b6e23587a115b31bb49324ad189422b42569cdfb1eca28246e74ad187a2497c3c487bd09a90bbeaa182ee8e331cdc38c8acfa3a2127c28d4acd91224f9a4e8c32f060227424ffc301268627fa539ceb9154529b6014802b28ba29ca525c011005d28f636386a493ab1a1ca4249a58bce534a4b8c3112b11147e18894cf134a545428f49158d0e16ca46ec3112689213e18890328d032ed43408bc9178e2f3c5ea854514d920c618285550d1e0b6c7068713009624523ccc55b1b051d8e4e08b7713aa0aac51e47278d3219ec5e44005800a019237fc97d2a79031606280688c97034c9f4462f81ce0de446e449d8d7a1d8a219c31f2879086610c9343051715f401742199b4e091c07041d981c207d436581d92406522c4d0897083b307642d4813e83b31b040fa9353015e383c0eb92fd01b20fb20ebc61d107e075c15f81b90a7103fe2d185cd0d1e1822070c1f501c203fc2fd86431aca41d42d4854f1c1d03fe07f80e1027f3594020804f07cd04262198c7881ff17e4a0d80e10b520b5c8b481f507560b5c07085a90bf207d48b4887907320c5407f861d02121afc32882d3109e02c40c641098b5245a4084887881ff191c35f810881c3076416b80e1208a03fc30d910881ff41140ae8d65008e013c82281d905ae08640ae8d650096010407081670b6a007caf28555248e561400884071ee649a435f80ff268604fc65d84b5093a161444888232a6a1e6210cc1d905ae17c410c86431ac90866822815c83b341140ae84ff03b1038607084ff0d964a840eccd6503ba38f20eac15f1ada3592070c0e1208a17ec0fa8e0f0c8641f46b240e183ea383c070861f0516192a070c1f51c1e) (q (ReplayFast.packedGroup 6 0xf34692810f001236bc0188151037a2b6a004c0cd0066419c0228411084a3b8c03a843b08ca1e843cf86ed0f223f5c034800907f6427413492bd1d9a21040658edc8063033401892650dd61bdc03f923b082209da001cee50006059c0218e23027634940688e8d00a6128477040d18086020a029d19d0e724bd477040439dca00d402980431a49014e0018167006a0f347708253032d000e772803500063a3409c8e2307be010e1e68ee1019206a4000816f25c5000e0338edf006a000c0e08151002b0f8c7744003833e033421f8ee50a52019c76f8035079a00cc09d8d2500a6000c3a484650c6a104487e8daf00de00c493280430dd20cf406880148007067c06687a10f46000c376873924ca01a438b8daf05461352033cee5006a0f341a08ee70a5210fc2048e8d00ce388c09d8d252bb6111437981670f4e06744124067887e14a42518067019a1f343e887a30e7a11941ed8d7c88130e441a08ee71dca04e47118bdd20021bbcaed83df828634921a0c3411d1a050c1a08e8d0272388c69295db0dd21c544698acf1ce10d061c080350682388c09d83e6868310241a08e7101d24d3a1a0c4b11dca14bc8ec8daf019a4cac204819d006a0f7c69283cd08921e8423284411dd63fd41a0444988923b921a0cedd0682135684e8ecc89633b9439b8449a12655ac770440983363b940b3913f0e6a1bdc8a08daf03061c6473843df82420704030815087b7059c0ce4393a0061efa129c0cd0a5a05bc3998d7c833b00cc2088045083a36ba068c275054e0b44766403f8b723ba201ac117006a50ec7724035806a146c0ce8edf093e102406840358d2a00cc7738253006a00fc69240359dce3b942948ee51dce127c0ce8edf006a0f7c1ed8e8d09aa04e43dc8e230e2a0e4a1edc52b247a3f5a129cee5033a3b7c1298d2507be208a129c19d1dbe04ec71184a307b62ed20cec19d1dca3b841ea8bb5094a388c09c8e8d0a5e2f0a0cec49f1dc23b942588d25033a104497a90010a3a3a34019844904a5147621e83d915321e8484986ed15ea0f120cecee107b2045c01983b706ea3b8c0ce93551b5e1e2443a90fd03061ce474681671ce2066489f44b1809a00cc03644afabfe0542224c17d00224d72204c033007d0fe609d8d2481ab4bd406a90011d1a0e4e8e8839191a639c21b5d2650de61e9c1b584a1094a3b9c71181391d1a2a6420a95851dc50dae97a819d0f7a3b8c26985292b0a3b9a129ce7102724744711419d87b2441c932419782863a320acc441087e3bac44f8ee681ab129440940d19a4a576c37487830f7e3b82021c52f21ee3f5a019cae901763b940688d2502b236bc06a80d31d9a3a3429780650066010c7eb8edd0dde0d040ce95ac80cb10f47704043832e05646d780651dbe012477280d11a4a034c746852f01aa3b340218ae9017600cc7eb960b0de618d431b87a71dd63ba4232914b082249b42c04033832e127c0328edf02b236bc0698e8d01a2349402180331bda3b844098e23096212bc31740cb80a6067406589dc832f4a64021406582b236bc032804282b30dac76f81970156010c05481591d1a21bc76680d11a4a3b945749265219e1ba4379824f04a61dec3d38ecb1f4246dc77585bb0b961f04771436b832e02ac02180a902b23a344378ecd01a2349457490cf049e094c765804f0da90a8621d8ee2832f10441b5804282b30344692803100862ba47eb86eb0dee056476f82a1032d05660688d2500622ba47eb86eb0dee029c20e914102b22b9a068cee101a236bc772804307223b7c150843d01ae3a340688daf1dca2ba454c87a10f3e424c37b81591bda0e4c00483c507d312941d9c13b1c450e4e0688daf01ae065c746439181ae3a340688daf083a2a643d090930f0255ac1c88e23027637b21b5c4151dc61074ada8ede8543104420a8277ab6a3b8a0cbc0bb014e0564573807e8137127c9aa406581a63a3406a8ecd01a23494770843d00b22ba405d80ab015200d404d919100ca15e437486f30dda1dec3d381970c6a18dc775914b0c5a3b742dd819d2c6a1f0476585cb1dc5065e3c187bf093e034c74680d51d9a10f402c8ae9017656542358ee30a4e147473880710332065ca338eeb15ca3b2a04dc0d10702035457483e9296a2792021c0431dce14a477240439dce10fc5748ee1013636bc0218e8d01ae036c6928ecd006209dc771841515d6282415090ee84ef035c69280db1d9a0dac21f8ae9017609dc232879f0dee28b440342778156104420e8392810704e4711404380de016421f8ae90176067c0418015212a1e7420484651a4a104420a841d1dc63b7c0218ee907c62b82041c36b087e112469280d91d9a09ec13b8edd1d960ecc3cf87910dee020c7718371082a0fe45764083817602a42e58617236e093c18a8af10105185e208841d29da0dd476f43b395d202ec232846b0822105431a8ee907663b8a224c43f15d202ec05584090f4211942088415083a3b8c1c9d2e91dbd0dae21f8ae901763bac1b58ecd01b234941c98ee3082a185c23243939dd60dac76680d91a4a036c746805915d20e4c22487490c2f10243d0444986d63b3406c8d25087e2ba405d80ab0c1a185c76f84090f42119420892e888132ba456c43939a4a3a340378ae9002a1ba4932436b80de0164574827d0c6e440c52987a11d1a) (ReplayFast.packedGroup 6 0x203c40a88110eb61d3c01a85ed29de278a01ac035145d03562fc941b0b5200442a788890a32481406291d50c7e1b2c361859b125a15cc55a809909f6039466880d5023e2ac463189b714322f541c2807b055236fa08fca4515862cc45a6895513ae0e1455640d58a9e1b2c90780d51efd046606a8316822b00442fc86cb0d86506c2a78ab509f615dc80a816510ae194206ac0e501aa3082072c5a72b2503562fc941b0a9e1b2c3618ab514d613ec5f289eb049608240ec88890e4a00445cb8ae3182a2cfca0190c711d103462fd85730b36547402388c2819b07d46fa40cb970e32d40e189b681933f8c0fe811e818b0734ac240bf838a033c1a5409385e20eb42ff8501022a0464489843701264f0c21640bd8426000204dd0af1419020e18690ad24fd01fe58f8b190c0e2c72034c3550529019e362913280cb4bf45454053811609ca022c1fd05b61a2c082804529f20bec09d88b707cd01366a7822f1e4501164df868b040a1a9c2d981fd04060b6c08288c5137e1a2c1028d7311ea22e41598ba90772445400589ee808755646a74041a61e0002019c3e507320dccafa800b1d2e00cc1d1856f0aea010c02680650082016424f83cd025601ac25a95b50b9e18a47788067008a18a4017800b02920814843805280cf051c022406580820164668802f025612d4ada85ce80b3009c47d4053842e39ac7c98e071092379a022c04500010136020803f861a00fa022d5731ee1010e01480270082397c01983a308fe00a4013812b00d6413425a957d00861bfc0dc95850f0e4752021c12b0aea11fc013804305b203cc10281b91c1e20e4365847f025603cc0dc831710a61482019c0330087010401fc029004e228201cc97d05b500d64e293f1154900ce8b4847f00163a5cafa812b209a4c749818205061a0b2c017894b143500c62d089da802b006c8eb80928003000416d40099fbe0efa000cee1001200c40008033006a00546d790670072388c09d81391ab6081454a83e7007d00e601880011dca002476f83d1094a00e45da83e7072639c40a180e9269e14e201ccee5094a048400a8daf00123b7c00084b50a32071c1c98e70806b00cc01880451b5e005677280091dbe0f4401880010a4e10f40ce80c30072119469287a10276424cab58e2280133b9401880010a4e00cc004842909fa36bc7708ae9002a3b8c21194491dce14e45058eeb0186128446981391ce2069471185c901ca004c72e879d0c1a11aa00ac031006600242148daf00023b94293844306e20054692813b1c46050c2528e8d078a066c05f80650f1210c40b590010e7239c4b0a932b17560c9c0db8edc802b110c0188033001210a46d792650de61e9c01a40099dc23b940188033087a0f5400a87a10f3a1bb40048ee3008636bc9328d250276050c7118e8d094a066c0094043884a011200acee1002a014c77283d5087a0134000852700863494064846508220edc1de857307d9010e7708ee507aa10f400085270276050c71190bf1d1a1504252800f0336033494886cb04ea004c399932b054e010a029cee507aa10f4018803306ea3b8c00487a1006a3494aff8143072a3a3487e8053153100d60008527019200d4029846480133b941ea80310002149c84986ed26aa128425283e91dce388c692813924ca3a340048dae802b3b8477283d5087a00c400085270066019c014837502323b8c87e8daf0186105402c84651a4a1e8400a90930135019e2418ee11dca0f5401880010a4e00cc03380151a4a01a43d086ed0f763ba493284d71b5e1a54022857307421f3c2dc406981923b941ea843d0002149c01a84651b5e10441b540159dc23b941ea83e9002a2ed2033c4831dc23b941ea843d0002149c24f84d30f721eec3c187a126aa3b8c03393c90a71019e226958525d610446d780c308c9016677283e124ca1bcc3d386ef0e7202f401880010a4e119421f844108763b9c7758ee3269e2b4c7388ecd23b205647464035806200cc0228ee50002149c06483e1006900e601880010a4e0674aed90e3104900c6000852702ce00c46d7818903063a34738819900b23b7c06681c90e6e1bb4aed80391a4901660188daf03123a340c18e71033201c40b380010a4e03340e487370e7a1bb43d38ee100b210f483d80391a4a0944062803508d60a941698ecc80733b8421e80311b5e062474680010a4e059c0668ee507aa019a01ac411084a0a8423240318002059c29380351dbe00e469280691d1a094405e926500621bbc77387390c7901a601c816702fa39c404180691a4a1ba4128926480d31c840ab4039832e000401c8ee502ce149c77083d5087a019e1d98065833635f425280130e6500e605f81dd1d1900d601a80bd017e065c69240359dca019471181671dc20f4420e8039006a0fe2032c06902ce019437d914080cb059c000852720021ce48e88d7d1ce205f47464035a4ca02f48b740038e660a8c0e540019dca00042978e8d0272388c77280671dbe00d477084a500060f8c06a8d2480073b9401a80010a5e3aec7464001800604e471180651dca0004034c4a51dc100060018ee1000206841c84053882a36ba000cee5006a0f3400080130dd2014c5918d2480a7050c001c0671dbe00d400a8002808741c476640138f061c541e280130249000e74680031dce019c76f8ee5006a))) (q (ReplayFast.packedGroup 6 0x507c1b8415b88de333c65e8cad0bc6056c3f187b106e22bdc60a415b8ad24c7c1c68ccd25623052052c4bf09de48443d787a90f561f8481487d3199e32f42f18569263e15941c68ccd0cbe3054052853102d90206211890b02b607fc640815b081200bc9a18081120e56a44cc415b82b6123a204c15b091e10a474f8081051655ec07a8c81185a2fcc4a7847118d9056e0ad842d086210a400385e5010219cc1028a01059a116c204899917e622a46cb42cd946e017c14782cc82b710a400384310bca10b404084c3151a056c261898d0646081423d4431921611242168429088a10c42ed86ab0cfa130c216844d12b911262168449185911360088081164e0c8494744498852133c2228bb4886310b42148007121210c4222c2050e8110c6214800729c210b404085e50862130c4c4820514ee0c8c0ad4431800e265c5f780070ce6081450b8a831b2e0a7c51b8a5e885b068c214cb430847045c81a92d1005d1026947867d150d03e62b08615071d02060408093a686224c017408185be024c04080f90cfa13242048423249e0e0408b89908847267c1ce89628813132427681ff133e2edc1cec117090d07fe33e938081f3024c35a84090a8e266427687471f89024e04983fb01f2263c4c984eb1f7e0e7207cc3fb09f213b45f38fbf18cd024e04980810986132421184f909da07fc36e8d9117ae3a7c9cf80070a1e03e461989cf186d07fe0ff8b8b1f922fda211c42312be26747e4897e884713ac21186dd1b2225a474f939f000e143c07c8985139e2622211c1ff12b23f2473a41ff9f7e413a049c081133e102426184c903fe13b44d58093130d07fe5db8c91186a07fc3a04409932a13b463443fb933213dc61640819f2a27f4a0c83fb2832535c3119483191602041c0924f28ad0fee27884e709a2131c5da94d717cd0fe64f28bd3055619721f4d5e510c90f7e3ca95c887b71b8c7cf413d9cc63da409e8e0487a3530465443c5a016245451e43c3863e17ac3ad960324f50efe0b083550bea0c5c7c785d0876f17e41d9c16b28b90ec6343905882d305a48fa43ad8bd22a121c9c9cd1f31011618280448723133c89b41358e3604d20d1d34303450e162758f2e80b3006c02c43758cfa2b2a0ffc3a703fd0dc627a848c86d7140c4b5423f863e08fa1a0c2dd04550bee274917885e315646c742c989d254c215ec3071fb90a9e267870e854319dc3814281853a251213bc6bf11cd098e2618d7e84a74d0c1e142518cea1c7a11fc5e7238108be104893a83af13d444c4063809e018a0e6cfd117b1072e1028bc683934d0c11541c59efa40320d7c6bf0ca106a6365832d0c3e25120d2c305137d06866d291b8833f166c304419dabf631120ccc5df250d065e1658f3283131a6440788150eb61b940c1c7fd05ce4a720bec26313c2144a0b8c399255d05be15e823e82d70574070870082c7381479d8ef51ad2378c7ba8ec502e243420acc28114cd055e1868000828f4c3c05e41258b5250ba08fc3051b0e147c55f95908233151c48f41158a9e557206ac3a701a903962d595f481ab167c8b440d193fe15f2010c02f0bf208145368de88033169c3004007800e008429c4007840a001c06880190bf21b2c51580d50b36039405a864c81cb1d9c32640d58032034451580d481a3034400c929910821b2c01090a881834a6441c401980321dfc08a4019800e006407285190a2e17e436590df0ad621940608a8a81cb145c00380190d9617e401accdf0c990066346944b0a9a166c28c80350bf21b2c41c865101b20fb407292952a720062072c04f0a9a30bc39240d1802217e42d480ae818322242924035a2c2008429e84fd000e17e436583b1040a427406886508043001c06080e50b52008427e815d040a0342010c03501ca17e42b986cb1daa14cc04f864d000e13fc27d85a901820464325940f040a3dcc2058303005e30845ea8c6300420f846ea4119806a03942fc859b0ae61b2c76a8533013e193493a800709fe192c060820522f63dcc2058119005e36f416d41199732308201ac03501cb17e436588cf0bf21b2c04f8646818317e42d386cb27fa233c04f40358b520042003c6cb14fa001c4d0803513ca039436580070bf2169c75689a1006a506c10280110ee202640608a5712ce1c9c408867307d62e5c27c85ed0e7d03061f58b9514aa2594598807b055233842a84035800e00d42fc8466806b001c36580350a9e49a406092990a4a06e44208318822b268400840e5800e03562fc9352800f001c2a7863f05ca00d42d480110bf23e1c1238946800f001c2a785f90aee512405740078a9e17e47c380350d9617548ea861d0c7e15dc13384a7009e035405c883f01b6480c27d81d90a4a477480a917d1b3a0c64902914905d6001a06ad1d50c7e17e42a78577009e17541338f87014e0b2415f801102c624ea062d1771a8100d601a85f9002216a405781d7134100d62a78889018a16a401a80e50632035418e40e5818a16a401a85f928364e6c25a40d5992e214c4398538818b153c44485f928361b2c55a85770b22076408a8319192e48e432840358402153c1048725111200442fc941b0d961b0c55a809909f6146442f8533240a06bc80c920f018a045480a86711efe0cec06a8679046e532408c8061212e00d45998b4f099e375201ac6730d32) (q (ReplayFast.packedGroup 6 0x139e0bd8223067a00bc2cd909e89af01d403985490b8a23942f084c7840a21b212fc17b00e2235446f875d1191088e0bd825f0d3205ec12f867d0cf623ac26388872b3e0c0411188c8898f05ec1dbd52110f9097e443825f076e23dc40787c30d9a131c90d93f32b3e0c04abd8d6507d2411c13588d32171131e0bd807100ea15f446691a5098d0ede47b817b0412080410280110d2a01bc03986cd0bf2473c1db87110b524b9426a8df51b711356003854f022a41d42834307865e486c432830706c5097e44384d502f615f4472820510da203c3ad85e704be214226ac9ff110d131e81a88ae84bf01bc039825e89274c7c8ff91b482f723f4263849300e201d403788d51076221c276832109aa22ec8d287cb0e6205ec07a903e89ab23f426a88df0d8e131c41d8493110e0c8446a807100ea01bc27d8b15119211cc39581c12b4d1356263883b09261354190888689ab23f4249807100ea01bc46a888703861cac238884f1175134e33a936e898f411447e44b9855221420c9c0b1032512c610288e4894f0d5415942b7990617dc12382b68927029447e42bb8926334418289bf0926334415d84a70d1607f4a6783052b1a0bf407388b702761a9c1f385b2894f0aec2498cd1299e012c345820b1aca44e480993cf208a3ec215dc49319a2533c345830513fe081410081350596563417e82f90376039c09d88b721f6288c1dc851b05760fe478f4493a686124c34c825d2809124e2538493101e1d6c2588a0f135e2a9415487d4896320643bc84b1094e124c34a8cbd141e26bc5528c150e9a070c6568de90e82001c2db8e4a896327fc2538923135e2a942f5890109da3252253d343040a27fc65e8a65135e4b44673892918ae1c2c666449f92524b42249c9ff16f912462ff907d1aa50e7e008821990ee360a07dc5610afa04dc145822b07860e7c24880fb0bd200dc09b83c30456124c5268387108a2a4c10c8a3e892703ec01b83c325a9124624388092b4a44ec45a848d848e17dc8dc91d71f1e174a243c66f08f229021e1c037090e0f0c54d4487826e0a2c1cf822b0eae121c09b839f045600dc246850309220474a5644918752520a246c1550eba2a42243c3a7078600dc54343c3873e0a2c1158757026d0e5e1cb828a873f0e9c115828b026e15f401b8e290d32203c1cf83ad07850e9e07d83a7090e2c3c37c8af2890f17a42be828b026e00dc33f8699101e2a141e1c3cb14f50e9e81d8136873f0f2c53540fb845600dc07d8a6a872f15f41e540fb851615f41e58136806f00dc07d80370bd60e5c1c086d90d3240ec9a18e28872f520c01b40fb99ce04da01bc3a7073e00dc1cb831f16b62d3c5b980fb0a162da21d3c57d049e1584acf8d6524350e7e1278561073e0e9c18095a120ad0e9e1278397212e1a5401b839f072e0c7c1e183a70da22da45a79217222e2cfa1e1d34327ed0e9e1cb83a70d3a203c3ee831f049e425c16b931711da2df21d3c69528761a741cb831f1666203ca0c85eb259a2d3a1cfc57d04560e5c18f8b730afa2cfc37c8b4e872f50642f58900848b14142fa9617086e0234171403782ce0c8c2f58901283240d419185eb120213b401b87470d3100de40788190ef200dc5ae820787861d320dec1bd0bd2081c122832314b909160de89a90bd213c42484207837a24ac09b85e909f2240451d86f919ce16720decaa3141a329c5bc89ad03860aa43a6951b0fa9041e9c4929503720e7c08382068373056c0fe8e7682b7045c0dc815b025e12d20dcd1e5252a01ac803815b037a06cc6d0415b80d64794ad2903b19ce12e2099c0a7192e059418c40f38fd6170466b406b88ee562c23b911122b60e5c09985f702b601ac07984b52b0a11dc94b931d0b9d03ce095802c80d7456c1cb8133227a056c24986bf0bee11dc888802d025609140a583e300d603cc32384b503721e1a122c39708ee44448ad8133227a056c016812b09f640d481d8ddd25d2091c2fb9145123228c444f8fee82b717dc2ae824508d504ce2438397074e11dc888903b22b6339c18c831702aa4e6c0fa826b04ce290c24692971c2e3e0c099815b0d7e1a2481a802f096a1424853864d042e16fa247d5cd00591236218802c890f045c77e903b19ce4a5424384b5273640d490244878a4240d4429446b8ba24fb42ea4465906e0b5a226c69114b2167c02c82f110f111262a28178888b4404643443183ea4f34809442d910a0c62204c76f0cc60dc2052c30f01490cc62b9924883ff15542e5859882b7009c00d855f1161029636486a9014a16b400840a582b61b2435480110b5607fc05290ad22660cc450692570fc61ec481a842c86630cc4828930f014a102405e8b0e88131b2435480110b560cc4828930f014a1024364833120a207fc05290ad2266495c3f181470f622bfc908903515e510b64fd8a07242227da204cb17017a28320ffc1ff014a42b436486a90862004481a842d0b5615142048b1b18c219542b24431885a15848228a9c885b1b2435480110b56331a204c15b196507fe05286c9066244cc8288afd261e02f450b415b85b6279c0f38b9b03fe568c8c18c54814b0b6c0528331022e315a052c6c9066244cc63d86c906621aa485680110b5a16ac052815a83ff1b2416d804b0d5200442d683312266017c08282cd13ce452c3c2416d871a) (ReplayFast.packedGroup 6 0x2ee402e8c93006e0f0c5488699101e1f740948c9d0bc6495c7e28c950a86198c347867103fa2eb461d941904be13345b4870924fd04a60078c93006e2a443ee931f1936038c5dc81290406055c0718bb917fe03fc2f494091929055e0fe85f7086a14041d0905a8253003c64980371522038c5dc83c31876097c1d68b69073e2ffa02ec00f191e19cc0718bb9040a08241008a9100ba32741178029025251e464d85e10d32203caf181c5134504a60718bb90b520814548800f191e04542a791691876506483a83810b2213345ff80e10d2e17b44d1880f06460a8202ec2051522003c6478a0301c62ee434c82ab102a1d3c22e823117fe4e7c64a821300a22c1464d818913fe2da2007ca030e8e04a464e800f16d20ac434c880f10321d6c3bc805d040a2a44ae5921f0ff901760078a03025232745b482b10e8e1a6440a874f046a018434a80e31772324caee838106a20fba007c05d001e2c1202ec157192608240718bb90402162461d957b060203d402e81352342098c6364157825232743a385e30afa55ec34c8fc501ea203c2a387dd0f56326c9588bff206a102461d4129800e324c3a3869501c62ee411f8b6902ae1a6461d880f02521f745ff85e9033508fe0038c930e8e1a6440787dd263e066c64d85e925622ffa0cdc0e31772484c98f8c95134e326a071c265192608fc1e6801116d2055c61d80e319ce2c12071c265192608fc64f819b0d3a203c3ee83cd05ba19fc1a080fb026e2ffc37891a91876038c5484265847e327c132867f05ba280c0cd869d102a1d3c1e68011040a2da40178a9111d2062464a819f193909961328c95160a280c11f8c9f03361a7440c8779101a1ed440a874f101e1d6c1e68011040a2da454882a92b9608c4192820d0e460c0c9a18c6d05ee268c1e081210faa12b45ff8fbf1875099658283cd04ca166c0088c9d160a280c11f8c9f03361a7440a874f16d20ac410283030ae60b2c40f823484cb0c0c0cd8f68847f08fc3438265062228f2132c23f226232742308c8e847f08fc14983cd0b6609941358b0484cb324c184826485271b141358fb3160909ae5018c9504260b74112423f992a280c11f8c9d0d8a17e42d390610d42574c582893718d908fe5018c9508c2323c7da823e8337066c64f84cf09a2132461d8c8f1d0a31b20e4c1c9192509965b481c984be213c61d419b909e30ec26584c1191e23746364157833607240ab425f8336055c12f81c9993e07245ff85e9071a09941c8940918da2ee464a88ed19361d1c927425f82ae280c36291311f66325411fcb05042608961888040839310440cd81570c6a23440e489a3140608943e78c8e844b01bc19084cd03861a7496d881710321f5c3bc9547017e0d2c21f81ab0546028c38389171bdd066e0cd8c9f09060b7ca9294188337055c241941909ca1d1c34c880f0fba1b2c901931f1935055e2418157193e066c16f81c92341066e64e8157193e178c1128bff0336268c1908900844b327450182b102ae327c2f1838d0e8e05dc422924f21d60c7c64a8c9b0c0a5594548419b82ae072464f41578ac2066c112815728f1066e64e8a030bc6120c0cd8c9b208a268c16f83211f120d6c4018bb929d6181c18894f91929066e0cd8225a08a268a0cdc56102af059c1888a9c81b32da450182a9049e0b2c64e80d9191e0c446778ced00fa42ac4d1407d8bce070caf1807c81b3280c1888fb5147a2c143438013828e3252007ca0305ba004c64f8795001e084c64a4083861a0102009c01305ba557c0ab401385ba15f46498205040200445018213192a167c9cf8bff0026323c22e8c9d0d9a17e438880ff1aaa37d46884013802219fc16e857d1926280c1098c95273e083474b8c6d040208242c48c3b234211bc2618082801f0c3c3ca804080073d7488a843d01ae3a9c06c8f2101763da429783d513ca0b6c09d8e43094a003c0cd80130005088e1358d6482f716c42db857307cd04364ad80072a8901f63ba8d1a80eb19dc8a6407386461122038c4e90fb101be0bd806f101e01c434c867b11d619f439488c880e305ec037880f076d01be03e807500e21d6c396822300de01cc08684930446218c8d98832821b40ec12f407d80ea01c43ad8225044601bc03984fb104e01f411f886c80fb088c037807310ce53cc50b4075844a091cadd8071040646e40fe810d05b601d42818d5f0a6e01e414e829306b101d603881fd021a0b6c10182252372081412385f70e5a1f7425c802900ea12c40bd8225040607f440e86710aaa23ac33d854300f901d6112866b05d601d423544b9844a091cadd816523ad0436112811d125101f6101817b044a07f42b3807d103a0d641c088a7021a1c3203ac22302f608ac41a8e172366235a038c8bb0f8601c403a91a511a9124e18f84b904b50896478849311e205ec03882250fde1fcc40887c90d321a74472865b0cf6020447584c7114e3edc46a44c782f64e7c29f8897099e22ea112c17b044601d40378073044a176c47285c50cb21a64407875b047e131a112c4d711d6138447b88e502f6088c19e802f0d1e01d403780730a9a166c11289731e22377c13491b689c323dc0bd84d711d601c403a807309de19643318699101e1f0c4729069000e139ca0c860509c2170c2f0820510c113be26b88eb00ea01cc2e3860511ca))))) (q (q (q (ReplayFast.packedGroup 6 0x54e446d8ca0824f02d435f800713ca049c26884c9099e27e489e8c44824f283c4f28055005e45a41c0854f000e414c40787ab140e115c4f58e352a3d033602a930f000e015409340b5800e01542fc95d3019a02d4093c9d916fa2dcc5998ac50426134477a40b580aa0334446800703f205742fc9097016a2794503890f09a2070c9fa90d6816b07e40ae9097019a02d42a7864900aa17e4ae9800701b22a94517892b1536084c0e181271d1d036644682a903f64fec0d78819127e036458741fb979232b44d784d127b906be47490c727f503362fc80b50a9e192402a95d303f205740038cd1019a032c50c8b211562084c15480011d1e49ac76c40cd83f22e1a05ac5f9016a01542fc86c3035e033491b8316816b02d432341f98b4e20aa0ddc05903f105d600885a90f15056611d864e8283339c07d413d89ca50648fb9384826b00c414585f1006204b6a0d8136824f4094328411f83f617b408f412380620c0c031412180b2203c33987f901ab1ab400940598d3a039c04080592686127a02cc0e70d3219f4543869d01aa40dc5a1867b18f6016432b8659059a4d0c181845b07f6018c0bc8c7881ab1a7407380810d3219ec33e8c7b0aaa0164642867900620354338801318f240d42f193e118ca2a1c01b831f120213b41208998823f179c60f40ef89a23112073c72904b90166073869d0d3219ec33e8059010231ec4d3803080b300c407386990cf619e415d8007237605042d193d706f20ef423b805910f5039e34e80e701021a6433d867d0cf227f463d85a30b99039e67380e681d7329c01b8a9a81cf1a7434c867b0d2a50ec79281310b460bc49eb88f281bf1f3c4cd91ba80df01bc10d40c180de56f200bc06f002d02b603786d6814701bc8cb40a180de028a031c0630a9a167c1788b2b1eba0284114859f0aea02b47b2844f04f102b61e685792b561e24800859f293a21e416e80df01de03c472190831cfd02862cf854d05e21a3c8b4887927520b6a031c59f213d011672c90e11fb6291a018c3032b3a011402a80a1041a00c44f2801100c616d41028bd50e4e20543a7823114ae0aa4599406380aa01140f980630d1e160c338881d29aa1a3c02280a100aa07cc2c18671103a018c5da820d0062279400880ad2232166c1fc823117aa1d4433e9278815b015402283fd00c600c405082050e262f1c5da8bd5206e19f43698bce80c70114018805500c608142da81fd0406160c447406385b601143ac804b03e609ac82f40458e464d0c0088055006202b414994070af2011405082db19ce044c082813b0272018c45c80c10402001c47a82cb07f23c6c0ac8d371e323c5c04c8443024e4642060c0550b72007c80480c102461b0a056c2db014200c408b88910159011601880550142279400882db040a012c5e385b50b7207f4347940705f2039c0dd802d1172231436f9517175a166409d93430c7e1d9c36e952b013e10a407540318242081408f868b02420b6c01882f905fa039c0dd80010142279409d90fb2686146c4118bab1a96475c62a92fe80633ed4345812103fa002c02a958d0b0619c45d6846d014208145e3803107fa20c43be82db0096223c07a824f008a146c411816d2686352c8678ebf04d23732090c68b002204844dd82ca824302840908bc700aa279400882dd05b6012c6b2820b22320c5c0f68001064a26fc2d983f90af23bdc327827f0e86426411c823d263e1f943bc83c6824304d40089207059602841fc80a11f6a146c4118f1e81d72cc44b295a91799030605080110ee227941f585d90bf217ec5e386750182240451c40c18142256202ac30305b604140258ce702421a3c05080c117a60c2c9a189e50022000c7b48d4d01d6093c0fe82051ae6015479082b1166223144478b2680ab42746e78055219d0486060830b060602844f2801104ba000c0758203040a0b6c6738681159a04141aa85f7125a2894a5a40eb85960fe479040c1814203ac12e8bb506160c0c67380031ed2224400386cb025a1a042f88f5d018212847b640eb99ce0c0c16d868f06163da409081fd040a35cc7ab88f5248e1a3c673830305b635cc02580eb112202040ba835c82430c0c7b482db020a012c673868f061603ac4628891000e44642ca40a186060282075c72304ba07cc54f40a182420ee4090800b027a03ac16d813b280e0284149c5b5000e16da09ec68b223a0bf2075d11500161c8c6d5812105b604ec08b918901d50486150830305260484027863b25a203d408b914f0d161a3c2da813c85430a4c181911d05260c0c09082a11bd20de434582db01ea0d5c09ecf5d1a9a0f6409e42a18d1e386a149c2930d161a3c181835700060c0c31c429386060bf41bc81f311b109ae392854d041500e62ab803884cb11f49c8425f90a6461211fc15706c507265b391e4834f325c032419b8806062a0abc3e9062d04a626a92a0807f006c01f40e39d7e07d439240d98386441202ec54f22d2069c9744013801e327c009905116d2003c64f80130d16038c5dc83050d460cf406c8a91040a0722009ca03160a003c64f80e317720c44a7c8012801f003c0718bb900ba19fc33d92cb160a32540948a91006e1134649412980ba19fc58292cb0cb6003c64780e3177208140358c931876506412f84cd16d21a74abd94c7101d01760078c8f01c6) (ReplayFast.packedGroup 6 0x1a5c40787ab00fa133c1fb80128033287c4988e9315b9005e09a8205025a082410080d900220b6403e8019002e01140568699101e205440688190eb61eac3a786e50f6a1de405f9097068a03bc11a82310206060c6308b1f099e23a41708ccf04d6321407b89e8820729ec517892b04260b84552826b150e1b9c07bc3d3095903be50b8189138902fe34a82050412080406c869910321de4407875b008a0b642f98505092206540ee8077010e063c0778189017e2712077caaf063e572c90f825a81b322341358e28817f153c3cb8189145e084c552810302be343a056d3bd13b20dc45238b85101e2054497875b0dca18142308229117a2dcc43f9096802f104409a812d00221a5403e863502ba067c003888d01de1a644078815101a205c00987ab0f861d3c3f4876b0fae01bc4ec8ac5169e255c5be8b7308c64a2407b821302d20e2c1c1823307a615fc332854b002d01bea0c807d01de004409a8205212e1ab486a888d0d3220643bc880f0f5604b42dd856105a6118c944838b070601bc06c890f140e283c42689cb01ee39b405f81c3064e0ca422a90d7015a095416a854b042a07c2037c88d0d3220643bc88170fae20543a78a2f10d22a944e2892b153617bc7cf8e6d017e551c151806e803304d4102801100fa05dc130811f0032166c00389bd037620643bc82a7068617b422b8a9a84c305dc09a8205002201f413080190b36001c84b943f0eee0a9c1698a1112f60d0e60389eb1d2629aa169c011026a081484b89f701b229ea153cb3f08ae2dca130c177026a0804104812d040a004434a807d0b6e09ac7148261167e11645c242618d32203c3d58261054e3182130c18904c10a9e5578c1f063e0a9a0bbc135041204b42f9854f040a004403e916900aa47ec8be82cb023e01148ea867919e218148758c61170a2abc58f8b25099e491209ac69506b204dc07d836f026a16e41158a4906c60ed41c481dd021e464c75b856905a61f84795881506861a640bb867f1e190e26309807c86f3178c4a043718cfe2b121b7c07d06b200440098363169e133c1c487b1102e1a6c562436386b204dc08e835901f604dc008802f009340e45639483276219bc8d180490baa092c7ea435b81c20c5a1acc01116f200441ab8b170cfe1a64407875b06b20d6c1928317154608dc07087fd198d0d6e33f869910321de45518f9914190d66008802f07960d5e0078b1686a73d842c794251b961054559427b8be611d413d4351877201f21a0c5ab0be615da187c2470bee0c5c7bf8853053a246208dc11b0b2d0c261619575048e44840c3831c85cb153c2f9914705ca11ac0b895df062d0c166d28317063209240af80b885f722147bb42f788b201f2178c38d1d5e0dc2177c5a90bf241d49cf83a31c96153c320849d1be50b9e1818a9c815f17f42d19353015e188442541298d9a04a20d7d1b9048e06a664b81a71bed0306013824b279a0cd204dc13716f1003e16e813716f2030416e8137211226b4007809b154606bc506409b982213e416e809b05ba00bc33f8469217a070c0d48ca6813700bc66393e50eee026a007c2dd026e4224017867f001e0b9c663869910321de404dc46901350b9e00782dd026e26b4844867f005e11a417390bc801f0b7409b89ad211219fc551800f2a4220643bc8a0d0e9a0b9e0e187cf194d003e3398cc70bce1a6440780cd001d030633f82dd026e1a6440c8779102a1b9440787c3005e16ec17388e3211226b465e834506960c94193846903860c645518ca702aa0bbc663929d0882553406042ef8be2491c90583f1001e469462742e785ba04dc0178a0d197a0ac41548cc70f1e2a8a16fc579162e2834041c21301050a8621d841306de58320e3c5fd063a0b0c13995bb038e42ca149d4fb006109ee65d95d481b7036c0f542799986181c6634225996e0d4c65c40cf82c2325c429887305dd01f611280cf00fa1b1c18886a50d0e2f22071cef9063101f6008807c8117545c81f897d02261564071407d966609e40678687204e022c03e8bc304f2033c3438bd304f625c4101914f08ba4c545cb427b93ca022c5e38bd3056219d403e80cf07d6295c18f897128321f62045c07d067a033c1f581f912e208145e994191752295c1fc8677063e1f6203ecbc3067a09e406783eb12ce022c5e381f9040a0f7c5e98a5707f201f41888cec8117070c04584f313ca033c34383eb04f609fe984877909a509ee8138bd284f308945e4423b8cea17ac219408b8642022a112c5790062279456a821300620894067408b80222cca042c085011646e46d291d71906086e0b08354839700c40e5821b17aa2f1c25580fb0be2506a067c1cb0436033c008803116660c7c1e58a568397033c5ea801100621dc409b81ca84372f54096c011006200ba067c03117aa292c5ea821b019e00c425540cf84362f542f880310259028613d80cf014108e60888e38845326941738f08843700445998bd513ca0814018821b17a6001c0ae80550b36036452b4055840a00c4008860900a9086e102803114ae2b5433f8188825b2f1c09680fa81df133c07741fb85f6518461441278d5a5332066c6ad09da1fe205ac3790c89000e001863880ab049c02a800703f217e405a86bf019a07ec987815d04363bd45528213145d086e003831f01b107ee10482012876)) (q (ReplayFast.packedGroup 6 0x4c55a89d1004a261c1908b48815f016440787dd102200dc33989ff0eda4d0c0d582070bd2484c057941912ee1cfa057c163015e0aea103c1ab02b22f920d5d34300b2203c3ee931f13fe05643588163079a18d402c880f0f562cfc4518c1b1df625ec0508c07134e4b4412e80f52bf62fca050c32110321de440b87d7099a070caa38347069610fc0d580a083ef0e6c10641ed8a0222fa0d0c1a1017e078e200861d08a505661158059101e1f7401b931f25a203d40fe820302b2058c1ce83130102203c3d58013251231720acc163006e086411541419b0604c627e8403223503e634785550ce20e74abd88771fe503de2809458806f04c40a080f9006e2aac2f8857d00b2203c3ee856102c655ecacf8301239e0a3407a84e50c362a947ee9213150e2304131839d14f500de0a0813101f215f402c880f0fba15842f5803702c655ecacf801f04163594909856903ee0e040ac8ccd01ee168c09d83ee82b317c4958846a828303e42be80590792203a098c0f90afa016440787dd263e05042f1813101f215f402c880f0fba0b742b0959f060256841058d6524ae15a400081ed02b2078c3a5878d05da3c0a0f1c059101e1f7492b88150dca1d3c16e821d043e0a940f195e0828304c407c857d2af603d41809343124e40d453b84f71fba098c5414131828204c407c857d00b2203c3ee82dd0ac2567c18095a10416495c98f800103da0a1c10f874b0ee6110430c4141826203e42be8059101e20543a787dd05ba1584acf8a1706025684105931f262e078c00081ed043e1d2c3b98610826303e42be8059101e00dc2f587ab0fba04c4abd80f5263e33549588c1f206a0bc4630413181f200dc2be8059102a1b9455b95e0822319fc517410f80b21fc2066c0cd002503ee163812081f303ec07c81370ac20c0c54440fb81f204dc02c88190ef2203c3ee80fb19ce2d3c98f898714ea081c4fa40f981f6158407c811109fe07749a1822b021e094c8c98e3d0262560c04b4111806e29ea07cc141009340ec088856103ba520c1208ac7009203e417f41c182aa058418a8a05234903ee0e0856104d64d0c14580fb045613fc4138013058e13a4480426b8ac204dc18182db022635944b741c18ac2070402c880f0fba4d0c00f931f11b203044a841c1826e03ec2b0822b021e07741299193007a052c098c04704162b0429c40cf8732153c2f9820106e602c423580cf075501be281839d1f16165c015855d00dd002e04d813106061c8c00581508137039c0e0809b03ce076e09b83568137070404d8137026a0e7403581db15be40d40de41dba06a003a04dc1c1026e329c0e081db01360c341358137189e19fc2668697101e1eac00990ad283909ae09b8b1683b704dc19e8356838307740ed934303820e9c5bc41c183b64d0c0ee83a7005e40ec0e0827f056a19fc13e881b04d509f613e802e84ff076c9a181dd074e00bc0e0961f10321de4135827d863e0f2c551426b868e0d2c192846906b627020a3c2dd028e3342130c1e9062d096e18f91c304ab0ae43e79462847f058412384a70566174c02985552ad108a62ec941b0b150856186823e841b0ebc44141f18cea4232061c2050c0609cc14f8317064a008c6648b87092e2a2c33a89b700620c841ce834518c61dd427b87dd00da523c9e98cd68047004401185050a6e07f420d4023861a008a036cb87136e286433a8013104213b403684fd104e33642f18469214101b65c38cb5019626dc00984ed10422864190827f19b216ec3018247237224a48eb878f1d620c940aa8cd10f961ecc1a390cd0a8a159c3ba8c8707021cb46b191b118c64694a7280c30541008e0f880111e7a0e5401f81650c06475c18e8c5504d210dc217802307fe01b20f8c2bf066606b4102830d02ae55520f1c27d050e08c20cacf551ea2136473d41778b0a0f9c03e41698c46058e0188002825b09246884103a63e335a07bd59f06024464a0340d99022016205fc5f72372091c0d0884106c901be0fa846a80db078c0e9888506350156577893312a62882001c135025a153c34a800300aa15cc036819f0412080440e811723ca1a4c338406d826a000c02a812d040a004403e806f00da291c1b88699102a1b94407875b040a15cc74189d9015b425c114406d80fa04d4008812d00060154037857300da0624230867f1c524e24587406d80fa04d4008805500de08144e2820505960ac4036875110325484517406f840a0b2c9258a170d3220543a7804500db15cc1ee823480ab000c09a8201041204b410280110d2a015406c8699102a20643a7877900da01bc5c2854f041208048b485f300220b2c4888e3500fa2abc1548f990e9a08d41188325038201841068fd50da21b0c28183e10132058a037c07d026a0044096800300aa153c71a91690be654e41b9806d040a082410080d90d32244403781891faa28fa037c8150dca203c3ad807d148e153c71a9169045211644a18161207901b61028017841208044ec80d901dd000e03780170d2a000c2db8135041215cc102801100de0b2c056801700fa0ee4a07806d192e02fc81b9424817f0804104873b0259000e001807c80df02fc0568135025a067c0dd880f0f56001c34a815d0c6a01f400990e700dd02fe0568135025a067c003869502ba0b4a056c017002201f41b88b4f099e) (q (ReplayFast.packedGroup 6 0x1554347867108da016440b87d7101e1f0c012869502c6319407c941913e2004c08484db07e2491c6a98ca716f2551c4d6400b8016008601080030be61a540b18205273e50dc9578123005e0144067934080a3080400182090be6058c0b88e5e805f000c2f9816302e208141048201024600b4010803f04f617cc957939f0596033c04c8a290b3e1da42074021800603fc0b14003804240d402f820500be0154017802100a2000ca348699101e1eac0b182270102018c16b8aa101260e04231801281270b5c550939f013208042cf9419255e1af418690b31b9e144407a8f0704c6095c540406380be00bc02a8051000651a40b1822701024e7c34c880f28320084031946b0d0a042c62e400380c6014416b86ab02c6024c0018aaf064626d2049c06328de014416b86ab00be01540179419273e089c04090d501260c8c4d4845d12f5024e535845d1535000e01780512832000c92580928007017c02a854d005e014400190750b36522404e93d908ea3a5a04ed41901024352049d46f251d015602f820500aa008401780512832005c16b80630376203c40880d90d66024c04e89b081270b5c35981bb101e19cc07781bb10220b5c04940d9a83219cc06c810b8f56506485986611e5a4ab2077c9b51966254c557409d955619cc85189b281272234339809301372a9485189ae8127026c3f3406380a20b5c010802f00c6017a02ac021005e0144a0c805f002e19cc62281bb101e20543f4809305ae015407780638bf2018c04e40ef951a20a433387f905ea1a0c550402f93fe00860178059101e014402f8673040a082410080210bb21b042fc85750ae209bc08880451e4233c416c87f9117e5062010c02f00be0814028802109ca03bca44810b0241044602f820500a2042e16b909681df13941028163005e016440786730a0a0bbca3c946f212e1fe206cd46f0ff1008602f805100421a5489440c9a87e0482028c05f000e03242ff809328de058c9cf83a31fce01dc74f802f008a0164028880f0eb620bc06c8b8481a30c0c677405195562abc0288aa48193017c102801300be001c064805901a2203c5558a6b155e1fb41f992c902462a92064c0c903c200ba068c0c900be001c068831f01de224c5c240ef81a20c7c00b80c90556224c06cc05f170201440918b7c81a3017c0649489024205a48d040c9a912004c06491590242004c8ac80c900be5224a3c8007002e0344339928f0cfe492c49f8a4f15c50346088810b251d032602f909702c6082410080ae8137181c4974093840a017e0128093135a017c0128aa31986026c068847701263634339801301920264608801f00f60fcc2068dc905b20db424c40c981ce032404d805f073a036409a40e789da004a068c0d102c5036602c8811004a36343398a730e7d0346040809b00be024c00f8025073a0264009840d19862a8c6ed8c108193026c02f8093004a40d4739409b80be024c012809b01a226b204dc0c900be024c0128d8d0ce603bc4d68aa30136428c06c86f48137009404980c900be026c0b180e7198e07644b740ef812600946c840e7804a26b4a0c80251b1a19cc0738059101e1fe415e8e7281cf50640128d8d0dea03461918aa28193017c064409b80be024c012809b01ce29cc06840e793a239ca068c081004a36346c890d481930094539409b80be024c04080251f221a5c4088d8d0ce626b46618aa3189e0c8c2f084f70e7d017e0498025135a03440648c4f09ee026c0408c790cfa1a5c40787ab2bf603d4968802f061a00fc02f81e70299026e07380d1005e1b3c012809b19f60c3401f805f0406054c24582df10e232f2064c0d10192058a068c423004a329c62784cd0d3a203c3d58013283a03d496890b3005d005e0ac80170a4e034416b86731c3a284c4e2890f0bc2254c1918d07101e19fc02c89ca81a3058c06881590d2a03bc08a8a1702d604a208ac0ef033a272c33f8159138a034400b86730bce05f434c880f022a0e744fb87c30be6062c1f8840100262a9c8d295e302aa243c82a842c82fb034400b83a3022b11744f540ef833a272c33f815901a227640778159138a03442a785f3002e1a54339816b23de045483a8099121e0e044fb89eb02fa01ec2668ce4833b05644e280d10a9e17cc34a867300b227fc407881513b21d6c3728183142e05ac8f785a920ea0264487838113d60d7c0be4159840a034209bc81d1269018e1778002802f00945068063026e00bc1028a07000e005a09bc16301a208141048201140e02be01f8939015e0b32068c0251419018e0128a0d01a255ec07a903500b2203c3d5830302c60814100806323d204044fc94190339040600382cc81a327640128a0d140e001c50b820501a2048c50740d18cf6016440a86e5138a03bc0808a12815f001c01f805f146e21e479b828f2922443c1f3403789ca3e0ca0c4025806e056401280af090e03440d540af804a02bc81c8136835700bc057cce7004b009409b8397006d009602c880f0fba1eac0128207035602bc01b85f701a2009402c880f0f860564524820d23ae05543b68b9d12f608fc4358012841b02bc01281590ac22e1459f84b70016241a103cd95081106ae0ac802500b2203c3ee931f00b2203c3ee86b1183500960ac8be5268602bc0ac837900b2203c3ee85650a864c7c40880370ce6) (ReplayFast.packedGroup 6 0x5ac087880f0f5617cc0b1854f079a16ec012801f08c60fc401d907308721e4a027c04f00a20b6c18c834f006d01460288004809f0014027805182c21a540028003001e08140b5816302d20dcc622819b26cd013e001800f0d2a0014102816b031e14142818045a6ce311200fc0f50d2a0014001800f040a05ac2a785f3001606ec40787c3234a055400f86d120d600dc0c68047012e029c05582db063241cc90282eb151d00de16d8303111500660018163001e1a54002820502d6153c2f9800b2922389c7c39073221e05ec02e400f800a003c01b801911260b2a00cc019003f224c0024019804a00dc0058695037620543a785b1001e00640b183cd000a059c00185bb002e1d8c7c68ed9100a007c11a8045062e3dfc77f8853053a09d40f7823d0bae1d541aa86ed008e49946e240459aca411c0278dc522e23caa01bc00f003200140018037008a17c440280e1062e3dfc4298c97053a0a5403489190aba013c1224045800617c400295111b02201400f80e11d6611ac18e866f0cd606040c3924101ba1e1c69a4037801e001400180371b02038418b831d069a061416d4037801e001407080191515003e00c80050006003c18483ca801f000c12385f7000a059c00580170d2a16c40dd88150e9e00dc160804500a6475c007821b14650116123824f0b760a7c1368231046a46e41a68aa91e0d00de00180190796001200cd343000b000c0288209003208040b180630b120814040829b00be00dc00580050a9e22244ff82cb280a026402c880f0f56425c0228a6b150e11ec53d928f108610746714081810200140018051040a27fc02c88150dca203c3ad80ad002d020602f803700a2081400280190402018c4ff82cb0412058c2c48059102219cc3ff8e670e7e01140684063800a27fc02882050032001402f90970191017e01b80510032081408f405180a200dc00586950b6200940028059101e19cc02f808100c60b2c3b18e7319e21fe2031c00b000a00dc00185f700c5020601b8019000a002c00185d9058e018e8dc8247066e1e64006405f8032009473a4037800a00dc24f8002808304eca954037806e0064028809d000a01040b1405193fe0012020c20111b200fe014822f003d00de00185f1003200140b18007003e0764235855d11b1006600c87cf02c600640028003006e4b44101810503fa0b8c465897d04d2287201bc0190c6a058c1ce8411000a016440787c3079a002c001802505de313c47189ad01d602845bc825d2b3e00fc0318d6511950086abd86cd1b8100660b18005000608640b1839d000617d400280591022002c01286950042449c1658045006e36442d88cf1003100de010874102c500860018163073a001402c880f0f862044339941900261ab400c854f031622241f88021006e428c28a81fa806f2a6c1ba8a86804326a41ba8998803300943398cc71546428c4d6400f816e04b2002c00f040a002c44681630006005c0108005163224fc5628a2f27f60aa40c4880f10322c7c3ad8779000e0bbc3ea8018800b00840078205001622340018017000a001c022802f16fa2a940c48cce805f084c86493fa800b003c1028021212e002c001930f040208242a7888d02c60f342dd8017004a00dc09b802f04264fec000881505b21d3c1188233008a031c31a91ef05de16a495f8ceb1b6a001494786eb04b2107c36d402fa12e002c00b8b7d135e2a946568f25129100860078201041208140b180af001e080410482050006058c00580170ce600dc01f830d005a08bc020819b023e004c0dd86ad101e20440108213127e2c3caf18a2e8043026c667400f8016005c0128b17197a020c007400b8042000c005805f005e155406780510d1a020404993c10c4a189c0f084ff1efe35944238e3c80a3017c017805104a6033e010802f004a002c1ac813f12dd024e88c8d770ec902062aa88c7267a1bf42c6405f80a200bc00580210006020402f80ea810300945318297001e06f456f4063a8320fc4009810911fd01460108003005e0144031808103d20c72040c89312c1018e010800300a20ccc130405180060144010800b005e3dfc03181db0a0a0752031c00b0042000c012835900a20cec1ab85f5074a215415740518aaa02a40598249113900be00580030aaa5594313802f048e0cac7bf402f8006559431382470aaa002c8dc8f7f056e2ad2005c02f0042002c0318051058e02044ff82cb004a1d8c049405f804a017a04ec025037a3042049c02526860c0c0de8e73288233bc5f5933b18010206017805100160b340108051005e018c9a180251ce639d407d405180c6002c010800300a2269c0b140518d1e1554338924707e211b402c880f0f8600940098f8500a1018e00580030aaa1a3c338846d00b2203c3e18021004a058c1ce8081248e269c1f8941900c502060b1839d000617d4017800b0aaa1a3c3388021010204c440284808103058c1ce9419000617d400585550d1e19c42368059101e1f0c01080250d2a004c08484dd02aa4fcc6a982e680c70144009402f800600bc03185f70282058a031c0030aaa1a3c02ac671190620f4159402f8006002c2aa868f0ce211b402c8021005e0154a0c880f0f860094009810909b60fc49238ca700bf304422e8cc680ab15543478c650ce1014608484da805f000c00580210bee)))) (q (q (ReplayFast.packedGroup 6 0x3f60cc804281e70814070810c81af04540e8811509fe03f40c84081a3ae0c7411b866f0cda004c08a88ab040a04340a3814d02b20ddc23c808101e6181402180250b320e3406b40f3821a005c070823723e50206040810d014e03cc3ed80e114a1056608a831d048609a427f8192829b0dec2064147863a13fc3018091059e0bcc7f3414186d600c208ac205021a045424b8043028200543c78465002e151c009831902c2080c18b88c5046e1c940cc81370f8e00f2098c043004a03840984115822a004a0a2c0150631045608a801700ca050624b81410085014e0298784822b045424b8042822b00ec102810d028200540a285030a6e0dac08a414581f20094238841101c2177418c815511361c720a0c045027f117401d413d8016179c02241378076142c01e413583f20162098c471159101f61e7807c825b0f5c03e4129898a01f2091c503047100e62ac8038824317a40b641098ab60dfa075c6cd1b7500ce2d4803281cf153c1a040db81520a5206cc37d0395034e275891c81871b340088f35042a557c20c8884811f03ac0538629011d02e6073801e811f16bc7c94065802a46e2030c0110195017e1c3807c806f200403e4015802a005c0618205021a177433a86ab00ca0c9408f80370522028201bc0c319ce023c0618015040a043400b803700ca047c2fe81a909360c741c08013017205549a486690fb6017c63a8060811f030c01b811f0bfa40ec0d44015818600dc08f85fd01a60da406c81a1091a125c00a816f1efd0056060808f084a00b40f680e9002903662fe82c52445034e0618ce7023e17f41e581ae8187030c0329419006e047c2fe8205021a004c0698f7f061e05bc00b80770a8e0362069d34301a5036602180e11299034e01b80c3023e17f40d48ebf25a1030e0328325023e004c3568205021a38ec24b80c301a6005a061c0370bfa030c13980892b760c7408f8205021a125c7d8939b02aa0194009858708be1e1c33585d307e212f405c809b09c601b63e287df00d9030e13680c281af09c40ca403781ae091c00b86ab062a019401b8325023e081408686750bba02846ab809c81af091c00b8315046e019401b811f01ae08146ab810d0026020c2a3803b00860fcc0cc87ef0fe61eb43e48fa7007a056c01280e108e20e14294848881af019408f8247002e1aac19280d7040a043406c86750141035e102839d023e005c355810d1c76034e2ee80a18076013c4c1801e80cb17f4003810d00ca119c30280a1046e091c4ba8016814317f4a0d86cb0502047c75f92d11efd01960508339058a047c03240a18bfa506c3658281000e047c050833a813f1884a004037823e06c401b9237006e17f404f80072836028618192d107d2505204fc1b1006e047c9a180da806f028408f8037036217f4181833b111605fc0b74037813e02840d8811f0bfa07ac069814504e60c5401b40a1813e06c408f85fd215607ac06980d704e607f48908315040a0b6c44582031e7a40cc08680f500620c4c4c081090086005c01280a1129d027e36585fd265a14cc04f864c823f0b0c366811f002e04843198123036246fa091c11f002e048431981d306cd048608f80171b020b0c36685fd0c9a02ac13b411fa6e218140ba810d038e08dc4ba411588ae01f2001c003028d0446001825a821f000c12a410d80063322085c0030451030e00180c280db000c03641038006040a084c003027903fe001810c81f7000c22240f3800603ca065c003019503e60018cd081df000c56840eb800622b2070c00312190376001882081b3000c4ad40d180062482067c0030b250326001860a818f000c1ae40b980060a62058c003057102be001894a815b000ca3140a78006085a050c0032855027600190c08137000c61540978006523a049c00328e1020e0018c8c8103000c492406f800623e2034c00317c5018e0018a6880c3000c5f8405f8006301202ec00312f101660018a1880a3000c53c404f80062e1a022c00319b1010e0018c20807b000c643403b800632d2017c003164100960018c62803f000c4db40198006262a00bc00319ad003e001838f28fa3322005c0031561001613c8224800700140018163001e17cc00f84ff144e0824100800b03360e8c225905501620c1450a400b801e058c0028205003e080427f800b085621e2005c005001e000c0b18695040a05ac00f8169144e153c2f9800b002e06ec40788150f861d3c01280ab20e60fc400c81550026469451a823500c20f9a00cc003001e17cc005854f0d2a0014102816b004a007cb1981df014e289c27f8019125a005c4b68191240a0b6401e82bb00020134021857b25ed00960078163000a081400f84ff0412025c012896d19320642012c0030d2a0014007820502d6058c00f84ff0412025c83c837305ca09242f9800b0a9e057c05c84050b9e310a00fc00302c6003c34a8005040a05ac2f9801f20d60e8c225905505f61b4200fc695000a000c007820502d6004c00f85f302c601bc01284cd0006153c00580170d2a586c6568b4319660aac444802f1e15009634a80050006003c102816b0be6058c0378044803f002c34a80050006003c102816b021e203c3d580170d5a007c94481692832315c53d8c61055600bc33d94a5063e2bcc4ff8b4e803f03d4027800f00161a540028003040a) (q (ReplayFast.packedGroup 6 0x9e8eb8247288a4f3c2fb8355001a3ec4530401b8056017c12394450bee014c023801b0052009c04a80ab00ed009e015805f008e00a48eb80f10036004c01391b905d20554102810d00a602e40448da5017e10048f580550a0213f404d813700da137202aca6100f2449436880551c2e0eea02ac6d10a7205242d883ec808f091c029804701820da442d4047a3720bac02a804706a9017e035805f192e014c102802b048e17dc0428df7008e03041b4802d23ae0cb44dc80e90026055414e85d307e2109c212807905b61b44043814907ce0362043c10d017214e4284806d09bd02160158247151501ae02f8c970056270c890405fa37200ae0298205021a025c01587df020501760298033803e0c84027402b8172011400f81f1009d006600c808505ae078400c808505ae01243608017003a17e42ff86bd00be018c33b802b0d5600240ee8045004a010c29d84f50fee1424009902907090066019801913fe01640178051861a000a00cc019008a02e400c8033019e02bc165805100c619dc06e813d00b9018e004802480bb03e405c80cf0fea1b943af800b011e013c0c1810c80a3025c04980a70c5233cc3fa86e5008a002c4d280588067216400c80b90012043471d80b10066005c04b8051019e1fd43f0931e80a300cca8b868d00a219c42ac897d2165014623f80868067006405880091c7615545d980130d5a023411b95e5061a02bc00580b9019e3f0200cc03300321a3492388ed1b4e00c465d81fe803300cc0288019002202b46c04019801600cc028854f0032222407c8059009e032c01782a907b61d32028c10d01f2004c356808e803303e405c8009000e1f3c087810d1c76004c2a286ad003249cc06784ba80331ab405c8019242a1fd200cc545003211c40eb80630646017200cc01906460142019c0090066001c3e780ff00d6035c06180f880d7043405c8011018e033c0354033806621644028087a022021c45281648067027c00480f9018603240199011045e00fc10080ed01d2236442e8ba70295032600b80590192178400540c9819e025c0308025003e002c0278f890aa5030e04b808f0219027e04b80110d9a0324086809f011e03e204fc0110d9a0324183809f0132030a04fc0110b461b342fd9351013e03ac4328d1081af1a3400480de8193002400392a105de141a056c009000e0494283406b802e025c08c400980d6002405681b880d70024035931b022e0722004c117109e01ac94a91ed019200242b98a5a8013045c8ed86bf00d64a542fc884f0012057406b814b029e12d40d993110ca1035e08b812b0e0902de0558ddd095d02b60358010810f009c218406ba25a045c043884f207601ac0569035019d02b6427903b0172043407c8545073a01ac05680b72712004c1c086ad123d02de81d884f021a03e42a2839d00d602b423b9035090a158c3f2877900b2002c02780cb0e990246a558016811f02e40058073003d0236add93d4810f47941d484771d2a4a5a042c01d0be60122041c6c100910206102800a80e34d0c449800f803a08240298049001e17cc16b85750ada217410080b7038a102c47781a28093224c02f802b009e017c0348045055a004c024802509d219dc35687d880d3014c1d9801c8093140c73c801d80261ab4024801d0106224c02f810d0bd619d4027831f23860162015c31f009d0076029802b00d203e400e820a80d3012444991170da2014c14b82d6805701241428642803b012403480250026224c88b86d100a60b5c02f810d003a00ac19a82af03821f143ef931680d3224c024828500a60b5c0388477239601a435788e1004e24f2038c8930092445c368805305ae146c0f180491126445c368805305ae01c400e855d066a092c0af83bf288a117c043812280e3014c02482d70212224c88b86d1127a220c337808d0d6e036c0914049912601240078043002613ac356805900be043433a80530222013a024d41b008a017c929804f055a0c7c00986ad021a19d40248071004901260298048801f1af402985f5001d01de203915c80d3516c357888313da0efc19a405f8016014e08a88ab112613fc034815f02c201dc18a805f002e17dc0298337010a448453f8e3d06aa0034347834900a9014e2fb9237105a014a02fc069022a224c03b83150026057c0aa8205021a020491b92c7011e04c40838043007a11cc564805f023a3f8a047c11511560112040c205021a01a40b0801302aa04544558349028204c4022407780ee02042369038810301dc18b811500d2004c0aa8205021a08dc12380170a8e02041218603012207dc7f3407780d2004c0aa8115040a04348dc8317002e08dc2a380770692020607e87f30f923edc021407788e20092034c319022a01a403b8fbd0a6a355a03bc11500d20204102810d23ae005c2a38509002601dc18e8237048603f440e87f3004a1f241c2804280ef045404084ff0a6e01da040c4ff1ad901de08a88ab040a224c03491d7037e004c0868077240a005c2a388b9063a03e411b80fd0fde011407087df21e901de08a8893091e00ac03491d7037e22ac10281070236149442988b9011d01a60409039022a0d2408a81dd01ae045444984ff0322063c07a80f3240a01dc08a82050216004c0868085063a005c11b854701fa1fbc3f987ad0f360b2403484eb0841) (ReplayFast.packedGroup 6 0x7c09d801c803f000c19283171976000400d95e5001250342d2862902ae007400182db064a0c64074831703ea012c016800b00361a7c3a286bf116e12541119047016a004c0ab8cbb001e050c5cc835315ae2fcc25f8adc8037000c192800b00260b6c18b95e502ae0024a068cbb063256447f492210c523d2c71289cb296a3c847b88f650286111c0518ea68027000c16d831703ea002418c80e9009600b496f88950d3e0f92005c003064a0c5c16d81f50096088c004940d063203a40168cbb001e44cc35286a907621b0c91084e5000e217c00d83e302861ae41f88013003e05cc00580bd0051007e192831924420b6c18b81f5205a093caf29047001e03d411b815514de384c00f865326da0cfc55d401f95de2c2c8158afa803b01fc026401b85b60c9418b804b04461b0c18c80e9030a00ac0b2400f8012000c363900b208a40fc00786c3020a16ac0258223011900663078a0e801f000c007824d002f0294001401181de3d22007cfb50005002e4fd850b140d0026001800b002200c418882db020a002409991148013000c1888009004e3d72005d045000500260018011006200241889045002d002600180110062213c188903f208a044c082800903f208144ea820106e615cc2b8856b0016003c42e801b0d861a7c96f90730156445400c401b80061afc35286b905c6141a005c003207e00440188ab923ed0026001903f002200c40048ab90006213c18883c50f9e0ed481f95a302860d42004c00306224114427801100623e340078f7f2bca002435283310d8a16cc01c93c506a2489c88a4009800640fc1888031002241140078f7f03ea25f4af281130446002c336866b0d0e1a7c7f08009016e00d200bc0150d12019c045812f0b6648147d89142802b0b6c09d81392442038a007c0a9174e44540a8400b802200c40d381568013000c34f864d00061a7c3438cdf27b61ae2003c84f00070024001912d0016001c04e80091f7e000a005c00300123efc0018009225a010c17b80448013003c004801500150026127801d0036003c00a800300120e74018801d003e003c08680cf001617ac01e8017025200ea00bc003001203ec00f8013026e1ab400e80b9002e043433a87f9007a1edc254401f801e0054001839d0f9e005c00780af0b72065a00bc01d001e005400b801b803e002c021800f009e043433a80d51b2e0aa402c40178172003c00d80cf0046005c005800f00060e74086804f008a0ab41a2807d0ef2094200bc01b0016006c012801701aa04342a3800f019e02e40bc4025801e033c05c810d005e002c012931701f1009608685eb0cea000c00492470f9e0fc40098137050611cc01e40238036008c012402f8fbe035400780cf0172043433a8dc700150096001839d00fa003c00d80cf0172043433a80b1004a1f8406a87f4804b02c42b4810c80470c942fd8003062e359482380f68037003c00a4019806e15cc0bb400fa06a000e00d80190046009402c801b001601240018635001e00f4166846f0076269425f92c11005008e01180030036003c0088033005e089c9cf8043020204fa017c023005e0164028800e8067008c01780590036002c001810d0066240c07c403380360434005804900e2007c19180910036002c038801f06460434302805900060aac2aa803f246600cc021865f0ff500fe0f4800e806704343028049006648cc0708ffe804727fc00740218166410a00dc0250036010c102810d001e49cc09084710025006e011800e80070164022801b004200fc017800f0d9a00840a9801100061064726403f804200fc001802e807f003c366802102a6004420c88808043003c008811f2af600fc6f5832f0041006e186800f808e0114012800f003e013c1908677001e02e4023801b015e03543ec800a801f4d0c007404980aa0092023c01500a61f3c005805d012e013c02980470bf65064019802500b219dc3fc87750e9a0124065405da832013c02980470066002c01280590cee0aa402e8da7002608dc3568fc080bb0164005804f00a6011c2fd80f900ba04348858069019501760128677001600cc83e805d003e03343ba405da0fa049402c80610e9901562748012808f033c282804680a7014c06780590066010c027800b004a007c03d8019013200f402a80070076032c25f874d0eea33947c44055808601ec02782a9004a00cc08680e114e2539c3b0865f00e9014e041804780d2007435e92a08067011c01985ed001500ce0198042808f00cc02185e9040a0432019c047021a17ac0058033023e0052023c047040a0062023c047002e1784040403380660112023c033008a001c0928891024a00c40088f8d033e04d407c80471dda084c0174047824a0342019c5e3021a081431a813c805706d40d68150805337c463d4027825a353200ac01300520554013801700360054102810d062e08dc015805d00861774069402b80a600cc00d87cf040a043433a802902aa014c05c8027002e177400a8317046e151c8ef802b07ea025c3d28411049e00ec05c81270d761cc4286801f009e01bc06580a123621cbca3a8289265100ae239847100c600f2014c1450035009e032801b80a600ac02f91d7003603a40258026803700ac00d9121048e017ca2291b90bee0b6c1758a9722ba4b7c6c1401b8056014c00d892905b5))) (q (ReplayFast.packedGroup 5 0x27cc16d801b0032069450b89ff000a004c50685e3003a005c4ec401d9252387200bce092009005600180090062288c0018015001227fc0d282cb0032285c003868b001e533c816830b04ba07cc00982fd02723a8c7488017055a393a00dc019001200c4007941909e613c4ac4839d120900660078a06802f2d3c5ad84bf13a5004e4ec81c3121d00260018009281a000c00e80090036004c427801729f218ac64b8853067641041688631036e0b6cadd9013020a25f41328c7b003e00940118018804b000caf2887901cd008e00783d1105212fc78e8b7d0562333a00ec0030012503400180150036009463d801d002600140138017109e3d1c01184bf1e2a2d3c1588c52804f000c00a801b004a0074009822d0002015c0078b09041e0844052800f195600145b682b11e2a55a455e8a9705a229fc16582671e9a148c05d8e9d049e3c0422094c10ea63d22012c01d0026005411680010012006c0078cad0006408c8188005004603140e78143207d008e0028a7f039d007600a8a0f0037002400180130af208b40008005003640c4811801d20824804ab0401d8006006c81886890026099400e862b06760b6c7f781b72026012c458401d8af2006c00e8013045a00040029560803b000c89986bd2046039400986310c52113c25995e50ba9006e00185790026001400e80a5281a006c318885308a2079200dc01b0039007e7228f6f09463daa00dc003014a004c2bc822d0002001400795610c56097c00d401d8af200740018013000a003c052940d0c6231dc4298451003d007600e8003002615e41168001000a003c052825f2ac1007e7a485291e8d00760098579045a0004002800f1eb631dcab080030002029402d852b067606c4750857b1d51006e000805b1eb6128c9554015800653e40044013800602cc00b82db240a41145d54005800602940018005006253e40018005064a1a2c73782f88017000c5118030800b000c16d804b064a0c5c0fa831901d2002400288790b5622cca5186a8800b000c004940d05b60c9418c80e9062e07d4025802d197608dc00781572bca002c35f801b0b4a1a7c31488b7092a007400f800104260b846568023105200143a2858f097e31ea002c0030012503400d85a5064a0c5caf282db1976055c314801d001e08dc0fa831901d2002c34f88b70096088c823802d0d7e02d40e6801f00020b840118005042638c48c78013002a4114477854314ca12ea011c001009a04ec722401f803228344ba8a12803b000c004801b0b4a0c9418b95e5281a08dc00e8019139225d44e3401d80060c9418b82db00365794004940d0b4a18a40ab8cbb0002) (q (ReplayFast.packedGroup 3 0x3ecc35e8001299e012c082835504420be4005829d2bca0032005c0090062105c1468e0d0049001e00580088003000c2bc800900621a2c00b8a23299e376400081fd1e7a22dc96f800700330bf409d8176800f000c2bc8009034a18a400989ff000a49dca4b927512363c047a28f4d056216f45c040018006002401885790026005ca67804b14460c2c9a181a50c52003c003941913fe1a2c00282cb22320bf400080410276393c02682ab04f233bc11d807312ad005e0018009000e00c40028a2300060694a7089ff06c24d0c5c289b51636260a00ac003001200c4ac885a504b9004e0019045000600540048007040a) (ReplayFast.packedGroup 2 0xc1888003001200c4a7c800300020054004868b000a003ca678105000e07f445b800b20be49bc7a38f431e820084008400b80060024345800703fa533c08288b70031001e00480070002003c00989ff000a002c6538b7307262a6a000c0010017000c004829305760022000c003001206943458579000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37200 : (runProg 6 (evenMask 217) (s37200,get4 s37200 0) p37200).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h40 h52 h63 h64 h69 h76 h82 h84 h90 h93 h94 h99 h104 h108 h109 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s37200 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3825,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u90 (R u82 Z899 82) 90),(R (R Z5168 u84 84) u109 109),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1900,Z5732,Z1900,Z1900⟩,⟨(R u126 Z2816 126),(R (R Z7154 u99 99) u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z270,Z4430,Z270,Z270⟩,⟨(R u7 Z1143 7),Z5281,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2131 u109 109),(R (R Z5813 u63 63) u127 127),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z3032 57),(R Z7370 u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R Z4908 u84 84),(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨(R u90 Z1421 90),(R Z5481 u109 109),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u126 Z2391 126),(R Z6721 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3382,(R Z7643 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z682,Z5014,Z682,Z682⟩,⟨Z1712,(R (R Z5649 u63 63) u127 127),Z1712,Z1712⟩,⟨Z2640,Z6895,Z2640,Z2640⟩,⟨Z3635,(R Z7812 u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3874,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z954,Z5212,Z954,Z954⟩,⟨Z1949,(R (R Z5752 u63 63) u127 127),Z1949,Z1949⟩,⟨Z2857,Z7216,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z316 7),Z4546,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1183,Z5301,Z1183,Z1183⟩,⟨Z2194,Z5838,Z2194,Z2194⟩,⟨(R (R Z3118 u108 108) u122 122),(R (R Z7446 u28 28) u99 99),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z493,Z4931,Z493,Z493⟩,⟨(R u62 Z1516 62),(R (R Z5508 u63 63) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6806,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3441,(R (R Z7695 u28 28) u52 52),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z716 7),(R Z5033 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1749,Z5667,Z1749,Z1749⟩,⟨Z2697,Z6938,Z2697,Z2697⟩,Z3691⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4150 u84 84),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1053,Z5243,Z1053,Z1053⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5771,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨Z2913,(R Z7254 u28 28),Z2913,Z2913⟩⟩,⟨⟨(R u7 Z337 7),Z4598,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1222,Z5440,Z1222,Z1222⟩,⟨Z2244,Z5858,Z2244,Z2244⟩,⟨(R u126 Z3207 126),Z7478,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z580 76),Z4979,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1614,Z5608,Z1614,Z1614⟩,⟨(R (R Z2506 u104 104) u108 108),(R Z6839 u28 28),(R (R Z2506 u104 104) u108 108),(R (R Z2506 u104 104) u108 108)⟩,⟨Z3498,(R Z7733 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z758,(R Z5067 u84 84),Z758,Z758⟩,⟨Z1773,Z5691,Z1773,Z1773⟩,⟨Z2741,(R Z6985 u99 99),Z2741,Z2741⟩,Z3733⟩⟩,⟨⟨⟨Z141,(R Z4223 u109 109),Z141,Z141⟩,⟨Z1100,Z5262,Z1100,Z1100⟩,⟨(R u40 Z2047 40),(R (R Z5787 u63 63) u127 127),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u57 Z2943 57),(R Z7287 u108 108),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4682,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1358,Z5461,Z1358,Z1358⟩,⟨Z2320,Z6057,Z2320,Z2320⟩,⟨Z3328,(R (R Z7590 u28 28) u99 99),Z3328,Z3328⟩⟩,⟨⟨(R u93 Z631 93),Z4995,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R Z1653 u94 94),(R Z5627 u109 109),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2560,(R Z6866 u99 99),Z2560,Z2560⟩,⟨Z3534,(R (R Z7755 u28 28) u108 108),Z3534,Z3534⟩⟩,⟨⟨Z800,(R Z5131 u84 84),Z800,Z800⟩,⟨(R u40 Z1836 40),Z5714,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u62 Z2781 62),(R Z7031 u108 108),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3835,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u90 (R u82 Z910 82) 90),(R Z5179 u84 84),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R Z1920 u69 69),Z5738,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2828,Z7173,Z2828,Z2828⟩⟩,⟨⟨Z289,Z4470,Z289,Z289⟩,⟨(R u7 Z1149 7),(R Z5286 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2157,(R Z5817 u109 109),Z2157,Z2157⟩,⟨(R u121 Z3047 121),(R Z7392 u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4913 u84 84) u109 109),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1427,Z5489,Z1427,Z1427⟩,⟨Z2401,(R Z6727 u108 108),Z2401,Z2401⟩,⟨Z3388,(R Z7651 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z689,Z5018,Z689,Z689⟩,⟨Z1726,Z5654,Z1726,Z1726⟩,⟨Z2648,Z6900,Z2648,Z2648⟩,⟨Z3647,(R (R Z7821 u52 52) u99 99),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3878,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z966 u84 84),Z5216,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1968,Z5758,Z1968,Z1968⟩,⟨(R Z2872 u127 127),Z7229,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u71 Z321 71),Z4554,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1193,Z5308,Z1193,Z1193⟩,⟨Z2210,Z5843,Z2210,Z2210⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z7452 u28 28),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z519,Z4935,Z519,Z519⟩,⟨Z1559,(R Z5590 u109 109),Z1559,Z1559⟩,⟨(R u40 Z2459 40),(R Z6811 u99 99),(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3449,(R Z7708 u108 108),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5041 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1753,(R (R Z5671 u63 63) u127 127),Z1753,Z1753⟩,⟨Z2704,Z6943,Z2704,Z2704⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4178 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1064 93),Z5247,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u7 Z1995 7),Z5775,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2926,Z7262,Z2926,Z2926⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z4619 u63 63) u127 127),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R Z1229 u84 84),Z5444,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2250,(R (R Z5862 u63 63) u127 127),Z2250,Z2250⟩,⟨(R u126 Z3303 126),Z7567,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4983 u109 109),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1630 u64 64),Z5613,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u57 Z2518 57),(R (R Z6844 u28 28) u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3505,(R Z7738 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z780 u12 12),(R Z5098 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1790,(R (R Z5701 u63 63) u127 127),Z1790,Z1790⟩,⟨Z2758,(R Z6995 u28 28),Z2758,Z2758⟩,Z3739⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4249 u63 63) u127 127),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u82 Z1108 82),Z5266,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u40 Z2054 40),(R Z5792 u109 109),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R u57 Z2948 57),Z7296,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4706 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1373,Z5466,Z1373,Z1373⟩,⟨(R u62 Z2354 62),Z6407,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3351,(R (R Z7595 u28 28) u52 52),Z3351,Z3351⟩⟩,⟨⟨Z653,Z5002,Z653,Z653⟩,⟨(R Z1658 u94 94),(R (R (R Z5631 u63 63) u109 109) u127 127),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R (R Z2586 u18 18) u52 52),(R (R Z6879 u52 52) u108 108),(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,⟨Z3550,(R (R (R Z7764 u28 28) u52 52) u108 108),Z3550,Z3550⟩⟩,⟨⟨Z804,(R Z5144 u84 84),Z804,Z804⟩,⟨(R (R Z1867 u99 99) u104 104),Z5718,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R u62 Z2789 62),Z7042,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3860,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z922,(R Z5187 u84 84),Z922,Z922⟩,⟨Z1924,(R (R Z5742 u63 63) u127 127),Z1924,Z1924⟩,⟨(R Z2847 u63 63),Z7191,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z293,Z4498,Z293,Z293⟩,⟨(R u71 Z1165 71),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2171,(R Z5824 u109 109),Z2171,Z2171⟩,⟨(R u121 Z3060 121),(R Z7434 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z479 76),Z4922,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5494,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2408,(R Z6746 u52 52),Z2408,Z2408⟩,⟨Z3415,(R Z7676 u52 52),Z3415,Z3415⟩⟩,⟨⟨(R Z702 u94 94),Z5022,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1734,Z5658,Z1734,Z1734⟩,⟨Z2661,(R Z6910 u99 99),Z2661,Z2661⟩,⟨Z3663,(R (R Z7829 u99 99) u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3915,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),Z5235,(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R Z1973 u104 104),(R Z5762 u109 109),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2876 u127 127),Z7240,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z329 71),Z4570,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1200,(R (R Z5312 u63 63) u127 127),Z1200,Z1200⟩,⟨Z2234,Z5850,Z2234,Z2234⟩,⟨(R u62 Z3182 62),Z7462,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u76 Z529 76),Z4955,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u93 Z1581 93),Z5596,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2477 u64 64),Z6817,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3458,(R Z7715 u99 99),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z739 71),Z5051,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1757,Z5677,Z1757,Z1757⟩,⟨(R Z2714 u84 84),Z6963,(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3713⟩⟩,⟨⟨⟨Z88,(R (R (R Z4187 u63 63) u84 84) u127 127),Z88,Z88⟩,⟨Z1078,Z5254,Z1078,Z1078⟩,⟨(R u71 Z2023 71),Z5779,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2930 u104 104),(R Z7268 u108 108),(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4645 u63 63) u109 109) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1233 u84 84),Z5450,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2259,(R (R Z5868 u63 63) u127 127),Z2259,Z2259⟩,⟨(R Z3315 u127 127),(R Z7581 u99 99),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z4987,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1639,Z5618,Z1639,Z1639⟩,⟨(R u121 Z2541 121),(R Z6849 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3515,(R Z7742 u28 28),Z3515,Z3515⟩⟩,⟨⟨Z788,(R (R Z5119 u84 84) u109 109),Z788,Z788⟩,⟨Z1820,Z5705,Z1820,Z1820⟩,⟨(R Z2767 u125 125),(R Z7000 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4334,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u82 Z1121 82),Z5271,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u57 Z2089 57),Z5798,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R Z7322 u28 28),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4719 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1384,Z5471,Z1384,Z1384⟩,⟨(R u62 Z2362 62),(R Z6527 u52 52),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3357,(R Z7621 u52 52),Z3357,Z3357⟩⟩,⟨⟨Z663,Z5006,Z663,Z663⟩,⟨(R u1 Z1672 1),Z5636,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u82 Z2599 82),Z6886,(R u82 Z2599 82),(R u82 Z2599 82)⟩,⟨Z3611,(R (R Z7768 u28 28) u52 52),Z3611,Z3611⟩⟩,⟨⟨(R Z833 u18 18),(R Z5150 u84 84),(R Z833 u18 18),(R Z833 u18 18)⟩,⟨Z1871,Z5723,Z1871,Z1871⟩,⟨(R u126 Z2800 126),(R Z7111 u99 99),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3864,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z938,(R (R (R Z5192 u63 63) u84 84) u127 127),Z938,Z938⟩,⟨(R u40 Z1935 40),Z5748,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R Z2851 u63 63),(R Z7195 u99 99),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R Z298 u69 69),Z4514,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u71 Z1172 71),Z5296,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z5833 u109 109),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7440 u108 108),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u90 Z483 90),Z4927,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R Z5502 u63 63) u127 127),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨Z2434,(R Z6760 u108 108),Z2434,Z2434⟩,⟨Z3425,(R (R Z7690 u28 28) u99 99),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5028 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1741,Z5663,Z1741,Z1741⟩,⟨(R Z2665 u99 99),Z6926,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3675,(R (R Z7849 u52 52) u108 108),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4118 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1044 u29 29),(R Z5239 u109 109),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1977,(R Z5766 u109 109),Z1977,Z1977⟩,⟨(R (R Z2900 u52 52) u64 64),Z7247,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4586 u63 63) u127 127),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1207,Z5436,Z1207,Z1207⟩,⟨(R (R Z2239 u99 99) u108 108),Z5854,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨(R u62 Z3193 62),Z7467,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u76 Z573 76),Z4959,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u93 Z1591 93),Z5602,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2502 u104 104) u108 108),Z6831,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3472,(R Z7727 u108 108),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z746 71),(R Z5058 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1761,(R (R (R Z5686 u63 63) u109 109) u127 127),Z1761,Z1761⟩,⟨(R Z2718 u84 84),(R Z6980 u52 52),(R Z2718 u84 84),(R Z2718 u84 84)⟩,Z3725⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4209,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1092,Z5258,Z1092,Z1092⟩,⟨(R u40 Z2042 40),Z5783,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u57 Z2939 57),(R (R Z7274 u99 99) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4654,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5455,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2310,(R (R Z5872 u63 63) u127 127),Z2310,Z2310⟩,⟨Z3322,(R Z7586 u52 52),Z3322,Z3322⟩⟩,⟨⟨Z621,Z4991,Z621,Z621⟩,⟨Z1649,Z5623,Z1649,Z1649⟩,⟨(R u121 Z2548 121),(R Z6859 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3525,(R (R (R Z7750 u28 28) u99 99) u108 108),Z3525,Z3525⟩⟩,⟨⟨(R u76 Z795 76),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1827,Z5710,Z1827,Z1827⟩,⟨Z2772,(R Z7021 u99 99),Z2772,Z2772⟩,Z3763⟩⟩,⟨⟨⟨Z263,Z4362,Z263,Z263⟩,⟨(R u7 Z1135 7),Z5275,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),(R (R Z5806 u63 63) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3018,(R Z7349 u108 108),Z3018,Z3018⟩⟩,⟨⟨Z458,(R (R Z4729 u63 63) u127 127),Z458,Z458⟩,⟨(R Z1389 u89 89),Z5475,(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨(R u62 Z2368 62),(R Z6565 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3375,Z7634,Z3375,Z3375⟩⟩,⟨⟨Z676,Z5010,Z676,Z676⟩,⟨(R u65 Z1695 65),(R (R Z5642 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,(R Z6891 u28 28),Z2613,Z2613⟩,⟨Z3619,(R (R Z7799 u99 99) u108 108),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z849 65),(R Z5158 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1893,(R Z5728 u109 109),Z1893,Z1893⟩,⟨(R u126 Z2809 126),(R Z7126 u52 52),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3827,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 (R u82 Z907 82) 90),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1903,Z5734,Z1903,Z1903⟩,⟨(R u126 Z2818 126),(R Z7157 u99 99),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z271,Z4443,Z271,Z271⟩,⟨(R u7 Z1145 7),Z5282,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2136,Z5814,Z2136,Z2136⟩,⟨(R u57 Z3033 57),Z7376,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4909 u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5482 u109 109),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u126 Z2393 126),Z6723,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3384,(R (R Z7645 u28 28) u99 99),Z3384,Z3384⟩⟩,⟨⟨Z683,Z5015,Z683,Z683⟩,⟨Z1714,Z5650,Z1714,Z1714⟩,⟨Z2643,(R Z6897 u108 108),Z2643,Z2643⟩,⟨Z3642,(R (R Z7813 u52 52) u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z958,Z5213,Z958,Z958⟩,⟨Z1955,Z5754,Z1955,Z1955⟩,⟨Z2858,(R Z7217 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4549 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1187,(R (R Z5302 u63 63) u127 127),Z1187,Z1187⟩,⟨Z2196,Z5839,Z2196,Z2196⟩,⟨(R Z3119 u122 122),(R (R Z7449 u28 28) u108 108),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R Z514 u12 12),Z4932,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u62 Z1520 62),Z5587,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2452 u127 127),Z6807,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3443,(R Z7696 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1750,Z5668,Z1750,Z1750⟩,⟨Z2698,(R Z6939 u99 99),Z2698,Z2698⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4154 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1054 93),Z5244,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1990 7),Z5772,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2917,(R (R Z7255 u28 28) u52 52),Z2917,Z2917⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4602,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1223,Z5441,Z1223,Z1223⟩,⟨Z2245,(R (R Z5859 u63 63) u127 127),Z2245,Z2245⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7483 u108 108),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u76 Z583 76),Z4980,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1620,Z5610,Z1620,Z1620⟩,⟨Z2507,(R Z6840 u28 28),Z2507,Z2507⟩,⟨Z3500,(R (R Z7734 u28 28) u99 99),Z3500,Z3500⟩⟩,⟨⟨Z774,(R Z5071 u84 84),Z774,Z774⟩,⟨Z1779,(R (R Z5692 u63 63) u127 127),Z1779,Z1779⟩,⟨Z2743,(R Z6988 u108 108),Z2743,Z2743⟩,Z3735⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4227,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1101 u18 18),Z5263,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u40 Z2048 40),(R (R Z5788 u63 63) u127 127),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u57 Z2945 57),(R (R Z7288 u52 52) u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4689 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1363 u28 28),(R (R Z5463 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2321,Z6059,Z2321,Z2321⟩,⟨Z3333,(R Z7591 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u93 Z637 93),Z4998,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R Z1654 u94 94),(R Z5628 u109 109),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2581 u52 52),(R (R Z6867 u52 52) u99 99),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3545,(R Z7756 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u76 Z801 76),(R Z5136 u84 84),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1860,Z5715,Z1860,Z1860⟩,⟨(R u62 Z2783 62),(R (R Z7032 u52 52) u108 108),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3854,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u82 Z913 82) u84 84),(R Z5180 u84 84),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R (R Z1921 u69 69) u109 109),Z5739,(R (R Z1921 u69 69) u109 109),(R (R Z1921 u69 69) u109 109)⟩,⟨Z2829,(R Z7178 u28 28),Z2829,Z2829⟩⟩,⟨⟨Z290,Z4478,Z290,Z290⟩,⟨(R u71 Z1158 71),(R Z5288 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2159,(R Z5819 u109 109),Z2159,Z2159⟩,⟨(R u121 Z3048 121),(R Z7394 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z473,(R Z4914 u84 84),Z473,Z473⟩,⟨(R u76 Z1430 76),Z5490,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2402,(R Z6729 u52 52),Z2402,Z2402⟩,⟨Z3390,(R Z7660 u99 99),Z3390,Z3390⟩⟩,⟨⟨Z693,Z5019,Z693,Z693⟩,⟨Z1727,(R Z5655 u109 109),Z1727,Z1727⟩,⟨Z2652,Z6902,Z2652,Z2652⟩,⟨Z3649,(R Z7822 u99 99),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3879,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z967 u84 84),Z5218,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1969,Z5759,Z1969,Z1969⟩,⟨(R Z2873 u127 127),Z7237,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u71 Z322 71),Z4562,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1195,(R (R Z5309 u63 63) u127 127),Z1195,Z1195⟩,⟨Z2212,Z5844,Z2212,Z2212⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7454 u99 99),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z4936 u63 63) u127 127),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1574 u29 29),Z5591,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2461,Z6812,Z2461,Z2461⟩,⟨Z3451,(R Z7710 u52 52),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z725 7),Z5043,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1754,Z5673,Z1754,Z1754⟩,⟨Z2706,Z6945,Z2706,Z2706⟩,Z3708⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4182 u84 84),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u93 Z1067 93),Z5248,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u7 Z1996 7),Z5776,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2927 u104 104),Z7264,(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4626 u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1230 u84 84),Z5445,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2253,Z5864,Z2253,Z2253⟩,⟨(R u126 Z3304 126),(R Z7568 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z4984,(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5614,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u57 Z2522 57),(R Z6845 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3506,(R (R Z7739 u28 28) u52 52),Z3506,Z3506⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z5101 u63 63) u84 84) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1791,Z5702,Z1791,Z1791⟩,⟨Z2761,(R (R Z6997 u28 28) u108 108),Z2761,Z2761⟩,Z3741⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z4250 u63 63) u127 127),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u82 Z1109 82),(R (R Z5267 u63 63) u127 127),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u40 Z2055 40),(R Z5794 u109 109),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u121 Z2955 121),Z7298,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4707 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1374,Z5467,Z1374,Z1374⟩,⟨(R u62 Z2356 62),(R Z6443 u52 52),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3352,(R Z7596 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z654,Z5003,Z654,Z654⟩,⟨Z1659,Z5632,Z1659,Z1659⟩,⟨(R u82 Z2590 82),(R Z6880 u108 108),(R u82 Z2590 82),(R u82 Z2590 82)⟩,⟨Z3572,(R (R Z7765 u28 28) u108 108),Z3572,Z3572⟩⟩,⟨⟨Z808,(R (R (R Z5147 u63 63) u84 84) u127 127),Z808,Z808⟩,⟨(R (R Z1868 u99 99) u108 108),Z5719,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u62 Z2790 62),(R Z7075 u99 99),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3861,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z926,(R (R (R Z5189 u63 63) u84 84) u127 127),Z926,Z926⟩,⟨(R u40 Z1925 40),Z5745,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2848,(R Z7192 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R Z294 u69 69),Z4506,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u71 Z1167 71),Z5293,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2180,(R (R (R Z5827 u63 63) u109 109) u127 127),Z2180,Z2180⟩,⟨(R Z3069 u127 127),Z7435,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4924,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u76 Z1439 76),Z5495,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2426 u63 63),Z6751,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3417,(R Z7684 u108 108),Z3417,Z3417⟩⟩,⟨⟨(R Z703 u94 94),Z5023,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1735,Z5659,Z1735,Z1735⟩,⟨(R Z2662 u99 99),Z6911,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3665,(R (R Z7832 u52 52) u99 99),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4055,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),Z5236,(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R Z1974 u104 104),(R Z5763 u109 109),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2877 u127 127),(R Z7241 u99 99),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z330 71),Z4574,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1203,Z5432,Z1203,Z1203⟩,⟨(R (R Z2236 u99 99) u108 108),(R (R Z5851 u63 63) u127 127),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R u62 Z3183 62),(R Z7464 u108 108),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z532,Z4956,Z532,Z532⟩,⟨(R u93 Z1582 93),(R (R Z5597 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2484,(R Z6819 u28 28),Z2484,Z2484⟩,⟨Z3469,(R (R Z7716 u52 52) u99 99),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5053 u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1758,Z5678,Z1758,Z1758⟩,⟨(R Z2715 u84 84),(R Z6967 u108 108),(R Z2715 u84 84),(R Z2715 u84 84)⟩,Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4193,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,Z5255,Z1079,Z1079⟩,⟨(R (R Z2024 u99 99) u104 104),Z5780,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u57 Z2935 57),Z7269,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4646 u63 63) u109 109) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1234 u84 84),Z5452,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2264 u12 12),Z5869,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3317,Z7582,Z3317,Z3317⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z4988,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1640,Z5619,Z1640,Z1640⟩,⟨(R u121 Z2542 121),(R Z6852 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3519,(R (R Z7744 u28 28) u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u76 Z790 76),(R Z5120 u84 84),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1822,(R (R Z5706 u63 63) u127 127),Z1822,Z1822⟩,⟨(R Z2769 u125 125),(R Z7009 u99 99),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4342,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1126 u94 94),Z5272,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2095 57),Z5799,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7336 u99 99),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z436 u89 89),Z4722,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1385,(R (R Z5472 u63 63) u127 127),Z1385,Z1385⟩,⟨(R u62 Z2364 62),Z6529,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3359,(R Z7627 u108 108),Z3359,Z3359⟩⟩,⟨⟨Z666,Z5007,Z666,Z666⟩,⟨(R u1 Z1675 1),(R (R Z5637 u63 63) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u82 Z2602 82),Z6888,(R u82 Z2602 82),(R u82 Z2602 82)⟩,⟨Z3613,(R Z7791 u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z5151 u84 84),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1879,(R (R Z5724 u63 63) u127 127),Z1879,Z1879⟩,⟨(R u126 Z2803 126),Z7119,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z940,Z5209,Z940,Z940⟩,⟨(R u40 Z1936 40),(R (R Z5749 u63 63) u127 127),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2852,(R Z7198 u108 108),Z2852,Z2852⟩⟩,⟨⟨(R u7 Z304 7),Z4526,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),(R (R Z5297 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2187 u122 122),(R (R (R Z5834 u63 63) u109 109) u127 127),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7443,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z484,Z4928,Z484,Z484⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5503,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z6772 u99 99),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3427,(R Z7691 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z710 7),(R Z5029 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1743,(R Z5664 u109 109),Z1743,Z1743⟩,⟨Z2693,Z6931,Z2693,Z2693⟩,⟨Z3677,(R (R Z7851 u52 52) u108 108),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4119 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1046,Z5240,Z1046,Z1046⟩,⟨(R u40 (R u7 Z1981 7) 40),(R (R (R Z5767 u63 63) u109 109) u127 127),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z2905,(R Z7248 u28 28),Z2905,Z2905⟩⟩,⟨⟨Z334,(R (R Z4587 u63 63) u127 127),Z334,Z334⟩,⟨Z1210,Z5437,Z1210,Z1210⟩,⟨(R (R Z2240 u99 99) u108 108),Z5855,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z7471 u99 99),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u76 Z574 76),Z4960,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1604 u127 127),Z5604,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2503 u108 108),(R Z6832 u99 99),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3473,(R (R Z7728 u52 52) u108 108),Z3473,Z3473⟩⟩,⟨⟨(R u71 Z748 71),(R Z5060 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1762,Z5687,Z1762,Z1762⟩,⟨Z2719,(R Z6982 u28 28),Z2719,Z2719⟩,Z3727⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4214,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1097 u18 18),Z5259,(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R u40 Z2043 40),Z5784,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u57 Z2940 57),(R Z7277 u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4666,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R Z5456 u109 109),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨Z2316,Z5987,Z2316,Z2316⟩,⟨Z3323,Z7587,Z3323,Z3323⟩⟩,⟨⟨(R Z625 u29 29),Z4992,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1650,(R (R Z5624 u63 63) u127 127),Z1650,Z1650⟩,⟨(R u121 Z2550 121),(R Z6861 u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3528,(R (R Z7751 u28 28) u99 99),Z3528,Z3528⟩⟩,⟨⟨(R u76 Z796 76),(R Z5127 u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u40 Z1829 40),Z5711,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u62 Z2774 62),(R Z7023 u108 108),(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3775⟩⟩,⟨⟨⟨Z267,(R (R Z4366 u63 63) u127 127),Z267,Z267⟩,⟨(R u7 Z1137 7),(R (R Z5276 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),(R (R Z5810 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3020 57),(R Z7354 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z4730 u63 63) u127 127),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R Z1390 u89 89),Z5477,(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨(R u126 Z2386 126),Z6713,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3376,(R Z7636 u99 99),Z3376,Z3376⟩⟩,⟨⟨Z677,(R (R Z5011 u63 63) u127 127),Z677,Z677⟩,⟨(R u65 Z1703 65),Z5643,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2632,Z6892,Z2632,Z2632⟩,⟨Z3620,(R (R Z7801 u52 52) u99 99),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1894,(R Z5729 u109 109),Z1894,Z1894⟩,⟨(R u126 Z2812 126),(R (R Z7135 u28 28) u52 52),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 (R u82 Z908 82) 90),(R Z5174 u84 84),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1909,Z5736,Z1909,Z1909⟩,⟨Z2825,(R (R Z7168 u52 52) u108 108),Z2825,Z2825⟩⟩,⟨⟨Z287,(R (R Z4466 u63 63) u127 127),Z287,Z287⟩,⟨(R u7 Z1146 7),Z5283,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2147,(R (R Z5815 u63 63) u127 127),Z2147,Z2147⟩,⟨(R u57 Z3034 57),(R Z7377 u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z4910 u84 84),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u90 Z1424 90),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u126 Z2394 126),(R Z6724 u99 99),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3385,(R (R Z7648 u28 28) u108 108),Z3385,Z3385⟩⟩,⟨⟨Z685,Z5016,Z685,Z685⟩,⟨Z1723,(R (R Z5651 u63 63) u127 127),Z1723,Z1723⟩,⟨Z2644,Z6898,Z2644,Z2644⟩,⟨Z3644,(R Z7814 u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3876,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z961,(R Z5214 u109 109),Z961,Z961⟩,⟨Z1957,Z5755,Z1957,Z1957⟩,⟨Z2863,(R Z7225 u52 52),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4550 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1189,(R (R Z5306 u63 63) u127 127),Z1189,Z1189⟩,⟨Z2198,Z5841,Z2198,Z2198⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7450 u28 28),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R Z515 u12 12),Z4933,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1553,Z5588,Z1553,Z1553⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z6808 u28 28),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3445,(R Z7701 u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z720 7),Z5036,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1751,Z5669,Z1751,Z1751⟩,⟨Z2700,Z6940,Z2700,Z2700⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4162 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1056,Z5245,Z1056,Z1056⟩,⟨(R u7 Z1992 7),(R (R Z5773 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2922,(R Z7256 u28 28),Z2922,Z2922⟩⟩,⟨⟨(R u7 Z339 7),Z4614,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1224,(R (R Z5442 u63 63) u127 127),Z1224,Z1224⟩,⟨Z2247,Z5860,Z2247,Z2247⟩,⟨(R u126 Z3301 126),(R (R Z7484 u52 52) u108 108),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u76 Z584 76),Z4981,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5611,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u57 Z2509 57),(R (R Z6841 u28 28) u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3501,(R Z7735 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z778,(R (R (R Z5072 u63 63) u84 84) u127 127),Z778,Z778⟩,⟨Z1787,Z5696,Z1787,Z1787⟩,⟨Z2744,(R Z6990 u52 52),Z2744,Z2744⟩,Z3737⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4237,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1102 u18 18),Z5264,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u40 Z2052 40),(R Z5789 u109 109),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u57 Z2946 57),(R Z7289 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4691 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1365 u28 28),Z5464,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2348,(R Z6087 u108 108),Z2348,Z2348⟩,⟨Z3335,(R (R Z7593 u28 28) u108 108),Z3335,Z3335⟩⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z5000,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R Z1655 u94 94),(R Z5629 u109 109),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R Z2582 u18 18) u52 52),(R Z6870 u108 108),(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,⟨Z3546,(R (R Z7757 u28 28) u52 52),Z3546,Z3546⟩⟩,⟨⟨(R u76 Z802 76),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R Z5716 u63 63) u127 127),(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R (R Z1865 u99 99) u104 104) u108 108)⟩,⟨(R u62 Z2786 62),(R Z7033 u108 108),(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3858,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z917,(R (R (R Z5182 u63 63) u84 84) u127 127),Z917,Z917⟩,⟨(R (R Z1922 u69 69) u109 109),Z5740,(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨Z2832,Z7179,Z2832,Z2832⟩⟩,⟨⟨Z291,(R Z4482 u109 109),Z291,Z291⟩,⟨(R u71 Z1161 71),(R Z5289 u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2161,(R Z5821 u109 109),Z2161,Z2161⟩,⟨(R u121 Z3058 121),(R Z7413 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4917 u84 84),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5492,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2405,(R Z6741 u99 99),Z2405,Z2405⟩,⟨Z3412,(R (R Z7669 u99 99) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z5020 u63 63) u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1729,Z5656,Z1729,Z1729⟩,⟨Z2657,Z6906,Z2657,Z2657⟩,⟨Z3651,(R (R Z7827 u99 99) u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3881,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z968 u84 84),Z5219,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1971 u104 104),(R (R Z5760 u63 63) u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2874,(R Z7238 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u71 Z327 71),Z4566,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1197,Z5310,Z1197,Z1197⟩,⟨Z2213,(R (R Z5846 u63 63) u127 127),Z2213,Z2213⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7457 u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 Z525 76),Z4953,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1577 u29 29) u63 63),Z5593,(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨(R u40 Z2463 40),(R Z6814 u108 108),(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3452,(R Z7712 u99 99),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5046 u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1755,Z5674,Z1755,Z1755⟩,⟨Z2709,Z6960,Z2709,Z2709⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4185 u63 63) u84 84) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1072 u69 69),Z5251,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u71 Z2018 71),Z5777,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2928 u104 104),(R Z7265 u99 99),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4627 u109 109),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R Z1231 u84 84),(R Z5446 u109 109),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2254,(R (R Z5865 u63 63) u127 127),Z2254,Z2254⟩,⟨(R u126 Z3305 126),(R Z7578 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z4985,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨Z1637,Z5615,Z1637,Z1637⟩,⟨(R u121 Z2535 121),(R (R Z6846 u28 28) u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3510,(R Z7740 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R Z784 u12 12),(R Z5115 u84 84),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1818,Z5703,Z1818,Z1818⟩,⟨Z2764,(R Z6998 u28 28),Z2764,Z2764⟩,Z3754⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4251 u63 63) u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u82 Z1114 82),Z5268,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2083,(R (R (R Z5795 u63 63) u109 109) u127 127),Z2083,Z2083⟩,⟨(R u121 Z2956 121),(R Z7300 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4717 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1375,Z5468,Z1375,Z1375⟩,⟨(R u62 Z2358 62),(R Z6493 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3353,(R (R Z7614 u99 99) u108 108),Z3353,Z3353⟩⟩,⟨⟨Z655,(R Z5004 u109 109),Z655,Z655⟩,⟨(R u1 Z1663 1),Z5633,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u82 Z2593 82),Z6884,(R u82 Z2593 82),(R u82 Z2593 82)⟩,⟨Z3606,(R (R Z7766 u28 28) u52 52),Z3606,Z3606⟩⟩,⟨⟨Z811,(R Z5148 u84 84),Z811,Z811⟩,⟨(R (R (R Z1869 u99 99) u104 104) u108 108),Z5721,(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R (R Z1869 u99 99) u104 104) u108 108)⟩,⟨(R u62 Z2792 62),(R Z7097 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3862,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z932,(R Z5190 u84 84),Z932,Z932⟩,⟨(R u40 Z1928 40),(R (R Z5746 u63 63) u127 127),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R Z2849 u63 63),Z7193,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z4510 u63 63) u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u71 Z1169 71),Z5294,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R (R Z5831 u63 63) u109 109) u127 127),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3071,Z7436,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z481 76),Z4925,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u93 Z1487 93),Z5496,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2427 u63 63),Z6753,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3422,(R Z7688 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R Z704 u94 94),Z5025,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1739,Z5661,Z1739,Z1739⟩,⟨(R Z2663 u99 99),Z6916,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3670,(R Z7839 u108 108),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4099,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),Z5237,(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨Z1975,(R Z5764 u109 109),Z1975,Z1975⟩,⟨Z2878,(R Z7244 u108 108),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z331 71),Z4578,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1205,Z5433,Z1205,Z1205⟩,⟨(R (R Z2237 u99 99) u108 108),(R (R Z5852 u63 63) u127 127),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R u62 Z3191 62),Z7465,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z535,Z4957,Z535,Z535⟩,⟨Z1585,(R Z5600 u109 109),Z1585,Z1585⟩,⟨Z2490,(R Z6822 u99 99),Z2490,Z2490⟩,⟨Z3470,(R Z7717 u99 99),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5055 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1759,(R (R Z5679 u63 63) u127 127),Z1759,Z1759⟩,⟨(R Z2716 u84 84),(R Z6969 u52 52),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4195,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1080,Z5256,Z1080,Z1080⟩,⟨(R u40 Z2035 40),Z5781,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u57 Z2936 57),Z7271,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4647 u63 63) u109 109) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1250 57),(R (R Z5453 u63 63) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2267 u12 12),(R (R Z5870 u63 63) u127 127),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3318,(R Z7584 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z599,Z4989,Z599,Z599⟩,⟨Z1641,Z5621,Z1641,Z1641⟩,⟨(R u121 Z2544 121),(R Z6856 u99 99),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3521,(R Z7745 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u76 Z791 76),(R Z5121 u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u40 Z1823 40),(R (R Z5707 u63 63) u127 127),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R Z2770 u125 125),(R Z7012 u108 108),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4350,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,Z5273,Z1129,Z1129⟩,⟨(R u57 Z2099 57),Z5800,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7339 u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z440,(R (R Z4726 u63 63) u127 127),Z440,Z440⟩,⟨Z1386,(R Z5473 u109 109),Z1386,Z1386⟩,⟨(R u62 Z2365 62),(R (R Z6553 u28 28) u108 108),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3372,(R (R Z7628 u52 52) u108 108),Z3372,Z3372⟩⟩,⟨⟨Z667,Z5008,Z667,Z667⟩,⟨(R u65 Z1692 65),Z5639,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u82 Z2605 82),Z6889,(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3615,(R (R Z7792 u52 52) u108 108),Z3615,Z3615⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z5153 u84 84),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1885,(R Z5725 u109 109),Z1885,Z1885⟩,⟨(R u126 Z2806 126),(R Z7121 u99 99),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z941,Z5210,Z941,Z941⟩,⟨(R u40 Z1937 40),Z5750,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2854,Z7199,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z305 7),Z4530,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1175 71),Z5299,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2188 u108 108) u122 122),(R (R (R Z5836 u63 63) u109 109) u127 127),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7444 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4929 u109 109),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R Z5505 u63 63) u127 127),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R Z2449 u109 109),(R Z6775 u108 108),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3428,(R (R Z7693 u28 28) u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z713 7),(R Z5030 u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1744,Z5665,Z1744,Z1744⟩,⟨Z2694,Z6935,Z2694,Z2694⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4142 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1049 u29 29),Z5241,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z5768,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨Z2909,(R (R Z7250 u28 28) u99 99),Z2909,Z2909⟩⟩,⟨⟨(R u7 Z335 7),Z4594,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1212,Z5438,Z1212,Z1212⟩,⟨(R Z2241 u99 99),(R (R Z5856 u63 63) u127 127),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u126 Z3201 126),(R (R Z7472 u52 52) u99 99),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z575 76),Z4961,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1606,Z5605,Z1606,Z1606⟩,⟨(R Z2504 u104 104),(R Z6835 u108 108),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3475,(R Z7729 u108 108),Z3475,Z3475⟩⟩,⟨⟨(R u71 Z749 71),(R Z5061 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1763,Z5688,Z1763,Z1763⟩,⟨Z2735,Z6983,Z2735,Z2735⟩,Z3729⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4217,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1098 u18 18),(R Z5260 u109 109),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u40 Z2044 40),(R (R Z5785 u63 63) u127 127),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u57 Z2941 57),(R Z7279 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4670 u63 63) u127 127),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1341,Z5457,Z1341,Z1341⟩,⟨Z2318,Z6029,Z2318,Z2318⟩,⟨Z3324,(R Z7588 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z626,Z4993,Z626,Z626⟩,⟨Z1651,(R Z5625 u109 109),Z1651,Z1651⟩,⟨(R u121 Z2551 121),(R Z6863 u99 99),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3530,(R (R (R Z7752 u28 28) u52 52) u99 99),Z3530,Z3530⟩⟩,⟨⟨(R u76 Z797 76),(R Z5128 u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u40 Z1831 40),Z5712,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u62 Z2777 62),Z7024,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3776⟩⟩,⟨⟨⟨Z268,(R (R Z4367 u63 63) u127 127),Z268,Z268⟩,⟨(R u7 Z1139 7),Z5278,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2123 121),Z5811,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3021 57),(R Z7359 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4731 u63 63) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1391 u89 89),Z5478,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨(R u126 Z2388 126),Z6718,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3378,(R Z7639 u108 108),Z3378,Z3378⟩⟩,⟨⟨Z679,Z5012,Z679,Z679⟩,⟨(R u65 Z1704 65),(R (R Z5646 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2635 u52 52),Z6893,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3632,(R Z7802 u99 99),Z3632,Z3632⟩⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R (R Z5165 u84 84) u109 109),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1897,(R Z5730 u109 109),Z1897,Z1897⟩,⟨(R u126 Z2813 126),(R Z7145 u99 99),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 Z909 82),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R (R Z1919 u69 69) u109 109),(R (R Z5737 u63 63) u127 127),(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨Z2826,(R Z7172 u52 52),Z2826,Z2826⟩⟩,⟨⟨Z288,(R (R Z4467 u63 63) u127 127),Z288,Z288⟩,⟨(R u7 Z1148 7),(R (R Z5284 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2151,(R (R Z5816 u63 63) u127 127),Z2151,Z2151⟩,⟨(R u121 Z3046 121),(R Z7382 u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4911 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u76 Z1426 76),Z5488,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2396 u109 109),Z6725,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3386,(R (R Z7650 u28 28) u52 52),Z3386,Z3386⟩⟩,⟨⟨Z687,Z5017,Z687,Z687⟩,⟨Z1724,(R (R Z5652 u63 63) u127 127),Z1724,Z1724⟩,⟨Z2646,(R Z6899 u52 52),Z2646,Z2646⟩,⟨Z3645,(R Z7820 u99 99),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3877,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z964 u84 84),Z5215,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1959,Z5757,Z1959,Z1959⟩,⟨Z2864,Z7227,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4551 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1191,Z5307,Z1191,Z1191⟩,⟨Z2207,(R (R Z5842 u63 63) u127 127),Z2207,Z2207⟩,⟨(R (R Z3121 u108 108) u122 122),(R (R Z7451 u28 28) u52 52),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R Z518 u12 12),Z4934,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1558,Z5589,Z1558,Z1558⟩,⟨Z2454,Z6810,Z2454,Z2454⟩,⟨Z3446,(R Z7705 u99 99),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z722 7),Z5038,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1752,Z5670,Z1752,Z1752⟩,⟨Z2703,(R Z6942 u108 108),Z2703,Z2703⟩,Z3696⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4166 u84 84),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u93 Z1058 93),(R (R Z5246 u63 63) u127 127),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u7 Z1993 7),Z5774,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2925 u104 104),(R Z7261 u108 108),(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4618 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1228,Z5443,Z1228,Z1228⟩,⟨Z2248,(R (R Z5861 u63 63) u127 127),Z2248,Z2248⟩,⟨(R u126 Z3302 126),(R Z7488 u52 52),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z586 76),Z4982,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5612,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u57 Z2512 57),(R Z6842 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3503,(R (R Z7737 u28 28) u108 108),Z3503,Z3503⟩⟩,⟨⟨(R Z779 u12 12),(R Z5096 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1788,(R (R Z5697 u63 63) u127 127),Z1788,Z1788⟩,⟨Z2745,(R Z6993 u28 28),Z2745,Z2745⟩,Z3738⟩⟩,⟨⟨⟨Z164,Z4243,Z164,Z164⟩,⟨(R u82 Z1103 82),Z5265,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u40 Z2053 40),(R Z5790 u109 109),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u57 Z2947 57),Z7291,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4702,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1372,(R Z5465 u109 109),Z1372,Z1372⟩,⟨(R u62 Z2351 62),(R Z6095 u52 52),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3337,(R Z7594 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z652,(R (R Z5001 u63 63) u127 127),Z652,Z652⟩,⟨(R Z1656 u94 94),(R Z5630 u109 109),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R (R Z2584 u18 18) u52 52),(R Z6878 u108 108),(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,⟨Z3547,(R (R Z7763 u28 28) u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u76 Z803 76),(R Z5142 u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R (R Z1866 u99 99) u104 104) u108 108),(R Z5717 u109 109),(R (R (R Z1866 u99 99) u104 104) u108 108),(R (R (R Z1866 u99 99) u104 104) u108 108)⟩,⟨(R u62 Z2787 62),(R Z7036 u52 52),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3859,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z919,(R (R (R Z5186 u63 63) u84 84) u127 127),Z919,Z919⟩,⟨(R (R Z1923 u69 69) u109 109),Z5741,(R (R Z1923 u69 69) u109 109),(R (R Z1923 u69 69) u109 109)⟩,⟨Z2838,Z7187,Z2838,Z2838⟩⟩,⟨⟨Z292,Z4486,Z292,Z292⟩,⟨(R u71 Z1163 71),(R Z5290 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2162,(R (R (R Z5822 u63 63) u109 109) u127 127),Z2162,Z2162⟩,⟨(R u121 Z3059 121),(R Z7421 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u90 Z1433 90),(R (R Z5493 u63 63) u127 127),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2406,(R Z6744 u108 108),Z2406,Z2406⟩,⟨Z3413,(R Z7672 u99 99),Z3413,Z3413⟩⟩,⟨⟨(R Z701 u94 94),(R Z5021 u109 109),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1732,Z5657,Z1732,Z1732⟩,⟨(R Z2660 u99 99),Z6909,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3661,(R (R (R Z7828 u52 52) u99 99) u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z35,(R Z3903 u84 84),Z35,Z35⟩,⟨Z976,(R (R Z5221 u63 63) u127 127),Z976,Z976⟩,⟨(R Z1972 u104 104),(R Z5761 u109 109),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2875 u127 127),Z7239,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u71 Z328 71),Z4567,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1199,(R (R Z5311 u63 63) u127 127),Z1199,Z1199⟩,⟨Z2228,(R (R Z5849 u63 63) u127 127),Z2228,Z2228⟩,⟨(R u62 Z3181 62),(R Z7461 u99 99),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u76 Z526 76),Z4954,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u93 Z1580 93),Z5595,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u40 Z2472 40),Z6815,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3456,(R (R Z7714 u99 99) u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5050 u63 63) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1756,Z5676,Z1756,Z1756⟩,⟨Z2713,(R Z6961 u28 28),Z2713,Z2713⟩,Z3712⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R (R Z4186 u63 63) u84 84) u127 127),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1076,Z5252,Z1076,Z1076⟩,⟨(R u71 Z2019 71),(R (R Z5778 u63 63) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2929 u104 104),Z7266,(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4642 u109 109),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1232,Z5447,Z1232,Z1232⟩,⟨Z2256,(R (R Z5867 u63 63) u127 127),Z2256,Z2256⟩,⟨(R u126 Z3306 126),Z7580,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z4986,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1638,(R (R Z5616 u63 63) u127 127),Z1638,Z1638⟩,⟨(R u121 Z2538 121),(R Z6847 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3512,(R (R Z7741 u28 28) u99 99),Z3512,Z3512⟩⟩,⟨⟨(R u76 Z785 76),(R Z5117 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u40 Z1819 40),(R (R Z5704 u63 63) u127 127),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R Z2766 u125 125),(R (R Z6999 u28 28) u52 52),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4330,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u82 Z1115 82),Z5270,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u57 Z2086 57),Z5796,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2961 121),Z7306,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4718 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1376,Z5469,Z1376,Z1376⟩,⟨(R u62 Z2360 62),(R Z6495 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3355,(R (R Z7616 u52 52) u99 99),Z3355,Z3355⟩⟩,⟨⟨Z657,Z5005,Z657,Z657⟩,⟨(R u1 Z1666 1),Z5634,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u82 Z2596 82),Z6885,(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3609,(R Z7767 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5149 u84 84) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5722,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2795,(R Z7105 u52 52),Z2795,Z2795⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3863,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z935,(R (R (R Z5191 u63 63) u84 84) u127 127),Z935,Z935⟩,⟨Z1931,Z5747,Z1931,Z1931⟩,⟨(R Z2850 u63 63),Z7194,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z4511 u63 63) u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u71 Z1171 71),Z5295,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z5832 u109 109),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7437 u99 99),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4926,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R Z5498 u63 63) u127 127),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨Z2432,(R Z6757 u99 99),Z2432,Z2432⟩,⟨Z3424,(R Z7689 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z705,Z5026,Z705,Z705⟩,⟨Z1740,(R (R Z5662 u63 63) u127 127),Z1740,Z1740⟩,⟨(R Z2664 u99 99),(R Z6925 u99 99),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3671,(R Z7842 u52 52),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4117 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,Z5238,Z1023,Z1023⟩,⟨(R Z1976 u104 104),(R Z5765 u109 109),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u40 Z2888 40),Z7245,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R u71 Z332 71),Z4582,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1206,Z5434,Z1206,Z1206⟩,⟨(R Z2238 u108 108),Z5853,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u62 Z3192 62),(R Z7466 u52 52),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z545,(R Z4958 u109 109),Z545,Z545⟩,⟨(R u93 Z1590 93),Z5601,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6829 u28 28),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3471,(R Z7719 u108 108),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5056 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1760,(R Z5683 u109 109),Z1760,Z1760⟩,⟨(R Z2717 u84 84),(R Z6975 u99 99),(R Z2717 u84 84),(R Z2717 u84 84)⟩,Z3718⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4206,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1084,(R (R Z5257 u63 63) u127 127),Z1084,Z1084⟩,⟨(R u40 Z2041 40),(R (R Z5782 u63 63) u127 127),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u57 Z2938 57),(R Z7272 u99 99),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4651,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1251 57),Z5454,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2268 u12 12),(R (R Z5871 u63 63) u127 127),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3319,Z7585,Z3319,Z3319⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4990 u63 63) u127 127),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1642,Z5622,Z1642,Z1642⟩,⟨(R u121 Z2547 121),Z6857,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3524,(R (R Z7746 u28 28) u52 52),Z3524,Z3524⟩⟩,⟨⟨Z794,(R Z5125 u84 84),Z794,Z794⟩,⟨(R u40 Z1825 40),(R Z5709 u109 109),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2771 u125 125),(R (R Z7018 u99 99) u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3762⟩⟩,⟨⟨⟨Z247,Z4358,Z247,Z247⟩,⟨(R u7 Z1132 7),Z5274,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2112 121),(R (R Z5801 u63 63) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7346 u99 99),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z447,(R (R Z4727 u63 63) u127 127),Z447,Z447⟩,⟨(R Z1388 u89 89),Z5474,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R u62 Z2367 62),(R (R Z6555 u28 28) u108 108),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3373,(R Z7633 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z675,Z5009,Z675,Z675⟩,⟨(R u65 Z1694 65),Z5640,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2607 u122 122),Z6890,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3616,(R Z7793 u108 108),Z3616,Z3616⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1888,(R Z5726 u109 109),Z1888,Z1888⟩,⟨(R u126 Z2807 126),(R Z7124 u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z943,Z5211,Z943,Z943⟩,⟨(R u40 Z1940 40),(R (R Z5751 u63 63) u127 127),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2855,Z7201,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z314 7),Z4542,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1182,Z5300,Z1182,Z1182⟩,⟨Z2189,(R (R (R Z5837 u63 63) u109 109) u127 127),Z2189,Z2189⟩,⟨Z3102,(R Z7445 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R u90 Z486 90),Z4930,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u62 Z1515 62),(R (R Z5507 u63 63) u127 127),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z6786 u99 99),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3430,(R Z7694 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z714 7),(R Z5032 u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1746,Z5666,Z1746,Z1746⟩,⟨Z2695,(R Z6936 u28 28),Z2695,Z2695⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4146 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1051 93),Z5242,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5770,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨Z2911,(R (R Z7253 u28 28) u108 108),Z2911,Z2911⟩⟩,⟨⟨(R u7 Z336 7),Z4595,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1217,Z5439,Z1217,Z1217⟩,⟨Z2243,Z5857,Z2243,Z2243⟩,⟨(R u126 Z3202 126),(R Z7473 u99 99),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z4965 u63 63) u127 127),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1609,(R (R Z5607 u63 63) u127 127),Z1609,Z1609⟩,⟨(R (R Z2505 u104 104) u108 108),Z6838,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3479,(R Z7732 u52 52),Z3479,Z3479⟩⟩,⟨⟨(R u71 Z751 71),(R Z5066 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1764,Z5689,Z1764,Z1764⟩,⟨Z2740,Z6984,Z2740,Z2740⟩,Z3732⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4221 u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1099 u18 18),Z5261,(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨(R u40 Z2046 40),Z5786,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u57 Z2942 57),Z7282,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z387,(R (R Z4671 u63 63) u127 127),Z387,Z387⟩,⟨Z1355,Z5458,Z1355,Z1355⟩,⟨Z2319,Z6031,Z2319,Z2319⟩,⟨Z3326,(R Z7589 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u93 Z628 93),(R Z4994 u109 109),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1652,(R Z5626 u109 109),Z1652,Z1652⟩,⟨Z2556,(R (R Z6865 u99 99) u108 108),Z2556,Z2556⟩,⟨Z3531,(R (R Z7753 u28 28) u99 99),Z3531,Z3531⟩⟩,⟨⟨Z799,(R (R Z5130 u84 84) u109 109),Z799,Z799⟩,⟨Z1833,Z5713,Z1833,Z1833⟩,⟨(R u62 Z2780 62),(R Z7025 u52 52),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3778⟩⟩,⟨⟨⟨Z269,Z4422,Z269,Z269⟩,⟨(R u7 Z1141 7),Z5279,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2125 121),Z5812,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3022 57),(R (R Z7360 u28 28) u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z4904 u84 84),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R Z1393 u89 89),(R (R Z5480 u63 63) u127 127),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u126 Z2390 126),Z6720,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3380,(R Z7641 u52 52),Z3380,Z3380⟩⟩,⟨⟨Z680,(R Z5013 u109 109),Z680,Z680⟩,⟨(R Z1706 u99 99),Z5648,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R Z2637 u52 52),(R Z6894 u99 99),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3633,(R Z7804 u108 108),Z3633,Z3633⟩⟩,⟨⟨(R u82 Z897 82),(R (R Z5166 u84 84) u109 109),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1898,(R (R (R Z5731 u63 63) u109 109) u127 127),Z1898,Z1898⟩,⟨(R u126 Z2815 126),(R Z7148 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3824⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37200 ok37200)
