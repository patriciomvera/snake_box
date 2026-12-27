import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s37888 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391829) (lf 76974940848136) (lf 57349)) (node (lf 1008911880453030032) (lf 119856096428122) (lf 13557497930) (lf 1008911880453030032)) (node (lf 1017928978064244931) (lf 8486529193584326639668) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 6913024067) (lf 1026938371241181270) (lf 6913024067) (lf 6913024067))) (node (node (lf 7379382255801213173892) (lf 83572212318232) (lf 82472767504396) (lf 7379382255801213173892)) (node (lf 12416491657) (lf 810731504266543128) (lf 12416491657) (lf 12416491657)) (node (lf 58829174317131) (lf 1035927978309894198) (lf 58829174317131) (lf 58829174317131)) (node (lf 69826438291503) (lf 1130491476795719692) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1812111379) (lf 100059450884107) (lf 87970996813846) (lf 1812111379)) (node (lf 11215908654132681342992) (lf 810742499382820908) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027448525) (lf 7896107289032050409536) (lf 14027448525) (lf 14027448525)) (node (lf 1153058410315284664) (lf 16845586458) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 101715631349909) (lf 105562176831552) (lf 10738270240) (lf 101715631349909)) (node (lf 136902151184567) (lf 981879285223211052) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245066907) (lf 963880279876485192) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244315) (lf 1130511270421233712) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335431) (lf 3342687) (lf 84671522357256) (lf 1335431)) (node (lf 8338730055520019054755) (lf 1035953267681312868) (lf 130855037943876) (lf 8338730055520019054755)) (node (lf 125908377182403) (lf 100062672142390) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731139018789) (lf 119855224012890) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 11611021453) (lf 1116976279800709144) (lf 93467883945996) (lf 11611021453)) (node (lf 783720904639398026) (lf 83571339903000) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 981897982089117834) (lf 981894675969933370) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974899) (lf 1130534357749841932) (lf 974899) (lf 974899))) (node (node (lf 46732801122309) (lf 1035927979182309430) (lf 909809593067552790) (lf 46732801122309)) (node (lf 1466419) (lf 981879282807029804) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 7896161332227578953792) (lf 6107603027) (lf 6107603027)) (node (lf 1720444884563640414) (lf 1130525562998865952) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14698111123) (lf 1035937874518523976) (lf 7453277330577507614758) (lf 14698111123)) (node (lf 1414162721943142426) (lf 819754095341912116) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1810645) (lf 1117002667207360584) (lf 1810645) (lf 1810645)) (node (lf 3162411) (lf 2007224) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483200005) (lf 3359091) (lf 6494019600652427411464) (lf 2483200005)) (node (lf 15369347237) (lf 126453166358630) (lf 13959495760) (lf 15369347237)) (node (lf 8412670172896167501956) (lf 8412616117599299239990) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 108203214782563847118798886) (lf 1117019159881777254) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1433745) (lf 1008900883591462956) (lf 828744804740546580) (lf 1433745)) (node (lf 103915728511147) (lf 900803495471939608) (lf 103915728511147) (lf 103915728511147)) (node (lf 936861435992506508) (lf 1026937269984591930) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056371) (lf 1130517865612050452) (lf 2056371) (lf 2056371))) (node (node (lf 1237015) (lf 116557561364538) (lf 93468823470106) (lf 1237015)) (node (lf 169328347742228) (lf 9150449846254446313516) (lf 169328347742228) (lf 169328347742228)) (node (lf 186922681647172) (lf 8412697187890150195264) (lf 186922681647172) (lf 186922681647172)) (node (lf 3514795) (lf 1103478676869480486) (lf 3514795) (lf 3514795))) (node (node (lf 990879889287708812) (lf 112159515033676) (lf 828759099868315690) (lf 990879889287708812)) (node (lf 8523309111) (lf 8412580087702768582708) (lf 8523309111) (lf 8523309111)) (node (lf 123710025195735) (lf 1026932872340865100) (lf 123710025195735) (lf 123710025195735)) (node (lf 3391803) (lf 134704133701702) (lf 3391803) (lf 3391803)))) (node (node (node (lf 319495) (lf 3383707) (lf 9127378952) (lf 319495)) (node (lf 88859811120685952352403462) (lf 8412490000317058220056) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 40136939708425) (lf 8412679167994082541622) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960523) (lf 1130511267736879112) (lf 7449960523) (lf 7449960523))) (node (node (lf 3288604689) (lf 864790093830291508) (lf 12349243412) (lf 3288604689)) (node (lf 385063) (lf 8486511163792654336024) (lf 385063) (lf 385063)) (node (lf 14966989007) (lf 119855223881786) (lf 14966989007) (lf 14966989007)) (node (lf 7986798679) (lf 16442900502) (lf 7986798679) (lf 7986798679))) (node (node (lf 1253401) (lf 136348502523962) (lf 7453250305681208459296) (lf 1253401)) (node (lf 101717107859607) (lf 918828890439909420) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104422856248672278) (lf 1035933475868033088) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3244303) (lf 1103512761730449446) (lf 3244303) (lf 3244303))) (node (node (lf 53328528793625) (lf 981902375571374166) (lf 12349472816) (lf 53328528793625)) (node (lf 1153027620096901296) (lf 8412670159695316156468) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 141302345490641) (lf 1008922871877861460) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211591) (lf 134704133898320) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 286731) (lf 3359063) (lf 5682272789415183171592) (lf 286731)) (node (lf 6644080675) (lf 119855223881735) (lf 1071971072872398928) (lf 6644080675)) (node (lf 55531042021443) (lf 1116991671688314932) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504023779) (lf 1117010363788755030) (lf 15504023779) (lf 15504023779))) (node (node (lf 352267) (lf 954846692946640920) (lf 84671790792716) (lf 352267)) (node (lf 96768164659336) (lf 8486322012608304431128) (lf 96768164659336) (lf 96768164659336)) (node (lf 58829979607107) (lf 900825483422728250) (lf 58829979607107) (lf 58829979607107)) (node (lf 16040911023) (lf 1130500272888872972) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403094675) (lf 864791193341919286) (lf 91269531746326) (lf 10403094675)) (node (lf 11879702701) (lf 7527091331768779194412) (lf 11879702701) (lf 11879702701)) (node (lf 123709085556937) (lf 8486403099391829803072) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056411) (lf 1130493677161185312) (lf 2056411) (lf 2056411))) (node (node (lf 720660063086346376) (lf 1116998270033264704) (lf 7453250307880231714852) (lf 720660063086346376)) (node (lf 12953526453) (lf 1026915280154820652) (lf 12953526453) (lf 12953526453)) (node (lf 9224371956933029675162) (lf 981894678385999944) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178785) (lf 1130517867491098672) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597579) (lf 3490145) (lf 87970057289736) (lf 1597579)) (node (lf 55528894341157) (lf 1117018060974129252) (lf 1071967769371164742) (lf 55528894341157)) (node (lf 125908377215173) (lf 7527136373262611120182) (lf 125908377215173) (lf 125908377215173)) (node (lf 134155788370116) (lf 1026943868799320160) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 112711552835717) (lf 819749699509993516) (lf 96766418878476) (lf 112711552835717)) (node (lf 1417261) (lf 8043645190834743672856) (lf 1417261) (lf 1417261)) (node (lf 5167996941) (lf 109958276907066) (lf 5167996941) (lf 5167996941)) (node (lf 1666396739890462770) (lf 1130491477332590612) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12147925139) (lf 1116992772206690358) (lf 909809595080851478) (lf 12147925139)) (node (lf 3691405347) (lf 94565114003500) (lf 3691405347) (lf 3691405347)) (node (lf 6107586627) (lf 8486457142587358347328) (lf 6107586627) (lf 6107586627)) (node (lf 2105569) (lf 1130496975964553252) (lf 2105569) (lf 2105569))) (node (node (lf 12684894363) (lf 109960491778120) (lf 12349390886) (lf 12684894363)) (node (lf 12685058221) (lf 918833285130829876) (lf 12685058221) (lf 12685058221)) (node (lf 69825498701915) (lf 8412679180088710447180) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309867) (lf 16845832296) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 8191120055436793167880) (lf 10000343173)) (node (lf 125906229502117) (lf 9060728938) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630151028807) (lf 7896125297933001785398) (lf 56630151028807) (lf 56630151028807)) (node (lf 1108016365720846502) (lf 1130484879457419272) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1433735) (lf 1035922481355735084) (lf 84672327663636) (lf 1433735)) (node (lf 846773498580123812) (lf 918817895323631640) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1695823) (lf 116556688949306) (lf 1695823) (lf 1695823)) (node (lf 9224480056518695862450) (lf 1130534358286712852) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 84023517546404981246148614) (lf 119856096297018) (lf 12349292570) (lf 84023517546404981246148614)) (node (lf 9002857885867424759972) (lf 7896107278036934131756) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 117112149942421) (lf 981890280339488832) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227913) (lf 1130511269750145062) (lf 3227913) (lf 3227913))) (node (node (lf 990895282853150860) (lf 112158642372619) (lf 792726999885283370) (lf 990895282853150860)) (node (lf 8523276319) (lf 864790092957876276) (lf 8523276319) (lf 8523276319)) (node (lf 1008928926708973774) (lf 9150621000632472748108) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3277119) (lf 134705073340486) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1368199) (lf 83571943604235) (lf 8191264170624869285896) (lf 1368199)) (node (lf 15503581351) (lf 6715425574329711493144) (lf 15503581351) (lf 15503581351)) (node (lf 44535120437257) (lf 8486484158687564480566) (lf 44535120437257) (lf 44535120437257)) (node (lf 876645) (lf 1103496267042521096) (lf 876645) (lf 876645))) (node (node (lf 10805715085) (lf 1008905281637974068) (lf 7674755343157132083220) (lf 10805715085)) (node (lf 11879702695) (lf 1026904286380720152) (lf 11879702695) (lf 11879702695)) (node (lf 16040845519) (lf 1117015860944044090) (lf 16040845519) (lf 16040845519)) (node (lf 16712130775) (lf 1130534358420930582) (lf 16712130775) (lf 16712130775))) (node (node (lf 18143619751945) (lf 8456192011) (lf 909828290536620064) (lf 18143619751945)) (node (lf 828762948696850582) (lf 8486457131592242069548) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 135254830145746) (lf 8412634141893413404744) (lf 135254830145746) (lf 135254830145746)) (node (lf 3195157) (lf 1130511270018580522) (lf 3195157) (lf 3195157))) (node (node (lf 53330676293649) (lf 1008923973604081750) (lf 11811733552) (lf 53330676293649)) (node (lf 9445602263833815416992) (lf 8265105214304626065460) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 141302345375905) (lf 1026937271729553492) (lf 141302345375905) (lf 141302345375905)) (node (lf 3342663) (lf 16846143582) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 7453160220494521352200) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 1035951068658057312) (lf 122058139566174) (lf 11208532131)) (node (lf 55531042086981) (lf 900819985864540214) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007331) (lf 1008926171754922074) (lf 15504007331) (lf 15504007331))) (node (node (lf 1400971) (lf 1008889888475185176) (lf 6272640659568023879692) (lf 1400971)) (node (lf 1400875) (lf 918817891968040984) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385788735498) (lf 981890277923356730) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040730801) (lf 134699570216972) (lf 16040730801) (lf 16040730801))) (node (node (lf 12013756563) (lf 963870384875814966) (lf 8191120063133374562326) (lf 12013756563)) (node (lf 12953460909) (lf 8412535047308448284716) (lf 12953460909) (lf 12953460909)) (node (lf 14027432081) (lf 7896125303430559924288) (lf 14027432081) (lf 14027432081)) (node (lf 2105589) (lf 134702523744288) (lf 2105589) (lf 2105589))) (node (node (lf 828750302635262088) (lf 918844284206678088) (lf 12349374500) (lf 828750302635262088)) (node (lf 136901614280857) (lf 9150620983040286703660) (lf 136901614280857) (lf 136901614280857)) (node (lf 15101305051) (lf 8486529204579442917448) (lf 15101305051) (lf 15101305051)) (node (lf 3195173) (lf 134701986414640) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7158066364012550996100) (lf 3457383) (lf 90169080578056) (lf 7158066364012550996100)) (node (lf 10773348923200854310916) (lf 125353386295396) (lf 15972810822) (lf 10773348923200854310916)) (node (lf 117111747289221) (lf 8265006136212335362102) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 1035953265735155812) (lf 1892455) (lf 1892455))) (node (node (lf 253969) (lf 918828887084204039) (lf 909804095509413900) (lf 253969)) (node (lf 24741897609229) (lf 864774698452910104) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082885) (lf 1026932871938015290) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007251) (lf 1130496974890811412) (lf 2007251) (lf 2007251))) (node (node (lf 12147957909) (lf 100064887291958) (lf 7453205266386399789082) (lf 12147957909)) (node (lf 12148170899) (lf 7527136367765052981292) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 8043744292016778559552) (lf 14295916691) (lf 14295916691)) (node (lf 3187075) (lf 134701180829732) (lf 3187075) (lf 3187075))) (node (node (lf 12684845197) (lf 963882479503720524) (lf 11140644902) (lf 12684845197)) (node (lf 4362559519) (lf 98963160514612) (lf 4362559519) (lf 4362559519)) (node (lf 52232909938767) (lf 8412697194487219961932) (lf 52232909938767) (lf 52232909938767)) (node (lf 3309873) (lf 1130517868833275972) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11074117765) (lf 3449251) (lf 792708308187611144) (lf 11074117765)) (node (lf 1368103) (lf 136347898544139) (lf 1368103) (lf 1368103)) (node (lf 56630687948871) (lf 918834386655871030) (lf 56630687948871) (lf 56630687948871)) (node (lf 1108016365720846502) (lf 1130493675550572552) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1187857) (lf 1116987274916986924) (lf 7453223277486374420500) (lf 1187857)) (node (lf 846773498580074636) (lf 8043744270026546003992) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7449747535) (lf 1035945568885194810) (lf 7449747535) (lf 7449747535)) (node (lf 2007221) (lf 1130494776001740822) (lf 2007221) (lf 2007221))) (node (node (lf 118207768879251) (lf 126450682773511) (lf 7674755346455666966554) (lf 118207768879251)) (node (lf 9002857885867424645268) (lf 7822338316140471222316) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098995421161226388) (lf 9150593972437638709312) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3178765) (lf 1130514568285077542) (lf 3178765) (lf 3178765))) (node (node (lf 2080595991) (lf 1026937272333533268) (lf 93465468256298) (lf 2080595991)) (node (lf 4362477601) (lf 900818888634728500) (lf 4362477601) (lf 4362477601)) (node (lf 122610177982670) (lf 1117004866230616140) (lf 122610177982670) (lf 122610177982670)) (node (lf 3440961) (lf 134706147213382) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740205138888510980100) (lf 136348502523915) (lf 122054918258696) (lf 9740205138888510980100)) (node (lf 11879637157) (lf 7527082313574408159256) (lf 11879637157) (lf 11879637157)) (node (lf 13960290500) (lf 8486511180285328752694) (lf 13960290500) (lf 13960290500)) (node (lf 827437) (lf 1130525561388253192) (lf 827437) (lf 827437))) (node (node (lf 11879456905) (lf 1035926877187244043) (lf 114359142055956) (lf 11879456905)) (node (lf 16040452263) (lf 810742494819418156) (lf 16040452263) (lf 16040452263)) (node (lf 53331750412361) (lf 1117018059967332410) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577650871) (lf 1130496975293464602) (lf 16577650871) (lf 16577650871))) (node (node (lf 1261025489527668744) (lf 954868683179196480) (lf 909815090625691680) (lf 1261025489527668744)) (node (lf 1107986675685179542) (lf 8043744281021662281772) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 135254830145686) (lf 7896161336625625464904) (lf 135254830145686) (lf 135254830145686)) (node (lf 3227927) (lf 1130517867088445482) (lf 3227927) (lf 3227927))) (node (node (lf 87046201075363972919787536) (lf 117657073172566) (lf 122057602613296) (lf 87046201075363972919787536)) (node (lf 5033746499) (lf 8265123228703135580212) (lf 5033746499) (lf 5033746499)) (node (lf 9445746397716005126304) (lf 8412697199984778100822) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3342667) (lf 134705073422430) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1335429) (lf 3162463) (lf 6272586614173472079880) (lf 1335429)) (node (lf 11476983971) (lf 1117015861950873696) (lf 909834883848290372) (lf 11476983971)) (node (lf 117111478853827) (lf 981884780365168694) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731139264549) (lf 1026940570264436826) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 9887797105876965343236) (lf 1035911484024225803) (lf 6494019602851450667020) (lf 9887797105876965343236)) (node (lf 90068884478223274941366282) (lf 1026904284635545624) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8043708269824413548682) (lf 105560230330426) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15973613744) (lf 16845471756) (lf 15973613744) (lf 15973613744))) (node (node (lf 29138736029715) (lf 1026920779659116598) (lf 909828289865531414) (lf 29138736029715)) (node (lf 11879686289) (lf 864785690750566444) (lf 11879686289) (lf 11879686289)) (node (lf 15101206673) (lf 8486421113790339317824) (lf 15101206673) (lf 15101206673)) (node (lf 2007229) (lf 1103492970118201376) (lf 2007229) (lf 2007229))) (node (node (lf 10404224882845061103626) (lf 1008916276754251848) (lf 6494019617145101828134) (lf 10404224882845061103626)) (node (lf 16711622809) (lf 1116987274044571692) (lf 16711622809) (lf 16711622809)) (node (lf 15101305045) (lf 1035937872572366920) (lf 15101305045) (lf 15101305045)) (node (lf 3211559) (lf 134703731900490) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483101701) (lf 3244399) (lf 7453232278088559411208) (lf 2483101701)) (node (lf 125905692565667) (lf 1117019160485757030) (lf 122059347443786) (lf 125905692565667)) (node (lf 7822338331541218279556) (lf 9150449851752004452406) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731273252903) (lf 125352782151780) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 647215) (lf 954857688331354156) (lf 111060070252556) (lf 647215)) (node (lf 3288703013) (lf 7896107267041817853976) (lf 3288703013) (lf 3288703013)) (node (lf 121510062301381) (lf 112158642372666) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023635) (lf 1103489670777962516) (lf 2023635) (lf 2023635))) (node (node (lf 14295408773) (lf 105562444922938) (lf 7453232287984164061210) (lf 14295408773)) (node (lf 1482805) (lf 8265006130714777223212) (lf 1482805) (lf 1482805)) (node (lf 14698569923) (lf 963875880487796800) (lf 14698569923) (lf 14698569923)) (node (lf 3260675) (lf 1130525563267301412) (lf 3260675) (lf 3260675))) (node (node (lf 14832377997) (lf 1026932874287022156) (lf 122056931524646) (lf 14832377997)) (node (lf 8523358255) (lf 7822284277342989189172) (lf 8523358255) (lf 8523358255)) (node (lf 105784551419033653416149022) (lf 8412724216084984234060) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522869) (lf 134703328591940) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221798021) (lf 3187075) (lf 999900281473581064) (lf 13221798021)) (node (lf 10846928735012479320070) (lf 7084324427007554584600) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217821735768159698950) (lf 8486457137089800208438) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500738633) (lf 1130500272620437512) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5435957261) (lf 819754097288069172) (lf 7453250299084138692628) (lf 5435957261)) (node (lf 401455) (lf 963853891597418520) (lf 401455) (lf 401455)) (node (lf 6375989319) (lf 1026940568519524410) (lf 6375989319) (lf 6375989319)) (node (lf 8121147479) (lf 138001058545686) (lf 8121147479) (lf 8121147479))) (node (node (lf 963853893275631750) (lf 7114014727) (lf 10335617050) (lf 963853893275631750)) (node (lf 3691307031) (lf 8412634126500250615852) (lf 3691307031) (lf 3691307031)) (node (lf 52232641470487) (lf 9150611986836148224064) (lf 52232641470487) (lf 52232641470487)) (node (lf 3293453) (lf 16845684774) (lf 3293453) (lf 3293453))) (node (node (lf 6375596055) (lf 1117009265149542484) (lf 909820590197129258) (lf 6375596055)) (node (lf 106115288670369) (lf 8043699249423435006004) (lf 106115288670369) (lf 106115288670369)) (node (lf 193520556818464) (lf 963886876946251860) (lf 193520556818464) (lf 193520556818464)) (node (lf 3178821) (lf 1130525565817438282) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13490004101) (lf 810731499300257803) (lf 7453151215494289850380) (lf 13490004101)) (node (lf 11879637129) (lf 8412526029114077249560) (lf 11879637129) (lf 11879637129)) (node (lf 13960290440) (lf 1026920777712959542) (lf 13960290440) (lf 13960290440)) (node (lf 61030076833839) (lf 1130534357481406472) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14027202705) (lf 1116991672963498036) (lf 6272586621870053474326) (lf 14027202705)) (node (lf 35737416605713) (lf 8264952087519248678956) (lf 35737416605713) (lf 35737416605713)) (node (lf 12396576851988690042896) (lf 126452293746746) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 206716307161192) (lf 137999044624410) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 88520954929289) (lf 1026926274868150283) (lf 7674755349754201849888) (lf 88520954929289)) (node (lf 101717107974297) (lf 8265123224305089069100) (lf 101717107974297) (lf 101717107974297)) (node (lf 1558297154224275530) (lf 954873080621727816) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3408153) (lf 134701583761450) (lf 3408153) (lf 3408153))) (node (node (lf 12953329809) (lf 1008926172358901850) (lf 1507398) (lf 12953329809)) (node (lf 14161584323) (lf 8412724202890844700724) (lf 14161584323) (lf 14161584323)) (node (lf 6913040483) (lf 8412724221582542372950) (lf 6913040483) (lf 6913040483)) (node (lf 3211601) (lf 138004682096744) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 155653) (lf 3424597) (lf 828743704423596040) (lf 155653)) (node (lf 1335331) (lf 1117012563415990362) (lf 111063023288394) (lf 1335331)) (node (lf 1613893) (lf 1026919678201331764) (lf 1613893) (lf 1613893)) (node (lf 6913024035) (lf 1035945569153761366) (lf 6913024035) (lf 6913024035))) (node (node (lf 1138699) (lf 864774700399067160) (lf 6272586616372495335436) (lf 1138699)) (node (lf 12416589961) (lf 819738698957897752) (lf 12416589961) (lf 12416589961)) (node (lf 50032947060803) (lf 1116992771199942710) (lf 50032947060803) (lf 50032947060803)) (node (lf 13503516619794991923246) (lf 1130493675819008012) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1812127763) (lf 100064886734902) (lf 7453223278585886048278) (lf 1812127763)) (node (lf 1369129474381430800) (lf 819749694074175532) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 123709085573321) (lf 8043681241621995257920) (lf 123709085573321) (lf 123709085573321)) (node (lf 1153058410315284664) (lf 1130525562596212762) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 101715094446217) (lf 105560230330379) (lf 7453232293481722200100) (lf 101715094446217)) (node (lf 12416639129) (lf 1008900881645305900) (lf 12416639129) (lf 12416639129)) (node (lf 122610245001371) (lf 8265123239698251857992) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277083) (lf 134701986136112) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597575) (lf 3375457) (lf 8191047997842755108872) (lf 1597575)) (node (lf 1351717) (lf 1035953265466703883) (lf 1071964470836527172) (lf 1351717)) (node (lf 117111747322053) (lf 1116992771199549494) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778560549) (lf 1117012562812010586) (lf 6778560549) (lf 6778560549))) (node (node (lf 13758505101) (lf 83571944439832) (lf 765688909446594572) (lf 13758505101)) (node (lf 95669055742090) (lf 7379562404179991855128) (lf 95669055742090) (lf 95669055742090)) (node (lf 1679437) (lf 1008916274136809530) (lf 1679437) (lf 1679437)) (node (lf 811091) (lf 1103464382010146836) (lf 811091) (lf 811091))) (node (node (lf 10182836929063844724740) (lf 100064618692662) (lf 10066903062) (lf 10182836929063844724740)) (node (lf 3691421747) (lf 1008900880973905964) (lf 3691421747) (lf 3691421747)) (node (lf 6107619411) (lf 8043735284817523802176) (lf 6107619411) (lf 6107619411)) (node (lf 2105593) (lf 137999447556128) (lf 2105593) (lf 2105593))) (node (node (lf 119857170497674) (lf 1035937872303685643) (lf 96768163708966) (lf 119857170497674)) (node (lf 12953559221) (lf 819754096684089396) (lf 12953559221) (lf 12953559221)) (node (lf 1810637) (lf 8265096220299510841420) (lf 1810637) (lf 1810637)) (node (lf 3195179) (lf 2056376) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630683653) (lf 3391859) (lf 765686708141637640) (lf 4630683653)) (node (lf 12148056197) (lf 136348502524010) (lf 14899019870) (lf 12148056197)) (node (lf 47833655337027) (lf 900819988146356278) (lf 47833655337027) (lf 47833655337027)) (node (lf 108203214755541699262988326) (lf 136347898544234) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1695889) (lf 1008900883859898412) (lf 7453160227091591118868) (lf 1695889)) (node (lf 97318390292621) (lf 900803496814116888) (lf 97318390292621) (lf 97318390292621)) (node (lf 990906280989769868) (lf 1035944469373550650) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1859795) (lf 1130525562193559572) (lf 1859795) (lf 1859795))) (node (node (lf 47832447000599) (lf 117656804573242) (lf 765696606027989018) (lf 47832447000599)) (node (lf 101716973740181) (lf 864785694911365164) (lf 101716973740181) (lf 101716973740181)) (node (lf 186922681647124) (lf 8486484164185122619456) (lf 186922681647124) (lf 186922681647124)) (node (lf 3383707) (lf 1130500274633703462) (lf 3383707) (lf 3383707))) (node (node (lf 990895282853200020) (lf 1117004866834595916) (lf 792726997603581994) (lf 990895282853200020)) (node (lf 8523309103) (lf 8486367063997741006900) (lf 8523309103) (lf 8523309103)) (node (lf 123710025195727) (lf 9150611993433217990732) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522875) (lf 138002668585030) (lf 3522875) (lf 3522875)))) (node (node (node (lf 581639) (lf 3408255) (lf 1071931485487415304) (lf 581639)) (node (lf 12282290339) (lf 774702705905336344) (lf 12282290339) (lf 12282290339)) (node (lf 57729796874311) (lf 8486466144289054965814) (lf 57729796874311) (lf 57729796874311)) (node (lf 7181262891) (lf 134699301781512) (lf 7181262891) (lf 7181262891))) (node (node (lf 5436088337) (lf 900818890580885556) (lf 999900282278887444) (lf 5436088337)) (node (lf 7449468967) (lf 8486529178191163850776) (lf 7449468967) (lf 7449468967)) (node (lf 16040730831) (lf 1026943867054456890) (lf 16040730831) (lf 16040730831)) (node (lf 7986798647) (lf 16845553686) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143619768341) (lf 136347495383051) (lf 96767761055776) (lf 18143619768341)) (node (lf 135802102669479) (lf 7896161321232462676012) (lf 135802102669479) (lf 135802102669479)) (node (lf 12618104419007622332438) (lf 1116998268758081600) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3260687) (lf 1130534359494672422) (lf 3260687) (lf 3260687))) (node (node (lf 35736342700049) (lf 981902375839809622) (lf 107763951239216) (lf 35736342700049)) (node (lf 1153027620096901280) (lf 954862084163272756) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 123710025113761) (lf 1008922873220038740) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227975) (lf 138002668781648) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 286739) (lf 3408215) (lf 6272568599774962565128) (lf 286739)) (node (lf 2886000675) (lf 119855828156506) (lf 14899675230) (lf 2886000675)) (node (lf 46734412161093) (lf 98964503085108) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789635) (lf 8412724223781565628506) (lf 15369789635) (lf 15369789635))) (node (node (lf 614411) (lf 954846693215076376) (lf 87970325725196) (lf 614411)) (node (lf 101166211170440) (lf 819738702179123224) (lf 101166211170440) (lf 101166211170440)) (node (lf 99739700883462732043010058) (lf 918839882200645690) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407076245678) (lf 138001058463756) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10403111059) (lf 900819990092513334) (lf 6494019608349008805910) (lf 10403111059)) (node (lf 12953460911) (lf 7822239236948668891180) (lf 12953460911) (lf 12953460911)) (node (lf 14027432137) (lf 900825485704495168) (lf 14027432137) (lf 14027432137)) (node (lf 2105595) (lf 1130494776672829472) (lf 2105595) (lf 2105595))) (node (node (lf 828750302635278484) (lf 105562176995392) (lf 93469494558756) (lf 828750302635278484)) (node (lf 106115288703129) (lf 9150611975841031946284) (lf 106115288703129) (lf 106115288703129)) (node (lf 9224371956933029609626) (lf 1008916274808094792) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211553) (lf 16443113520) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335443) (lf 3514795) (lf 8191075019440519381000) (lf 1335443)) (node (lf 55528894275589) (lf 1117018059967332363) (lf 13959299142) (lf 55528894275589)) (node (lf 117111478853765) (lf 7822284278442500816950) (lf 117111478853765) (lf 117111478853765)) (node (lf 134155788370084) (lf 1035951068054077536) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 13758734477) (lf 94561892663303) (lf 909828289194442764) (lf 13758734477)) (node (lf 26941055131685) (lf 8265006119719660945432) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436448837) (lf 109959619084346) (lf 5436448837) (lf 5436448837)) (node (lf 2023669) (lf 1130493676355878932) (lf 2023669) (lf 2023669))) (node (node (lf 14295408787) (lf 1116992772475125814) (lf 122055857782806) (lf 14295408787)) (node (lf 3959840803) (lf 1116987273641410604) (lf 3959840803) (lf 3959840803)) (node (lf 14430150867) (lf 954868681233039424) (lf 14430150867) (lf 14430150867)) (node (lf 2105537) (lf 1130500274499485732) (lf 2105537) (lf 2105537))) (node (node (lf 14832378011) (lf 1117002667811340360) (lf 999900283486847014) (lf 14832378011)) (node (lf 1548469) (lf 1008905279020417076) (lf 1548469) (lf 1548469)) (node (lf 69825498701911) (lf 8486466156383682871372) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178801) (lf 138004682702958) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074084997) (lf 3375481) (lf 765686710423339016) (lf 11074084997)) (node (lf 125905692565637) (lf 8456585227) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630687899719) (lf 8043699250522946633782) (lf 56630687899719) (lf 56630687899719)) (node (lf 130857387704486) (lf 1130485978969063432) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 1695879) (lf 1035922479140667403) (lf 828750302298767380) (lf 1695879)) (node (lf 792728653582860428) (lf 8412670144302153367576) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465227) (lf 981902372551442490) (lf 5436465227) (lf 5436465227)) (node (lf 2040053) (lf 1130488178931875862) (lf 2040053) (lf 2040053))) (node (node (lf 84023517546408279848181766) (lf 123154362794042) (lf 999900282681540634) (lf 84023517546408279848181766)) (node (lf 9002857885867424759956) (lf 8412616112101741101100) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330671253) (lf 8412724209487914467392) (lf 121510330671253) (lf 121510330671253)) (node (lf 3260681) (lf 134701315047462) (lf 3260681) (lf 3260681))) (node (node (lf 2214846491) (lf 963886877550231636) (lf 909828291207708714) (lf 2214846491)) (node (lf 11732417493144888000542) (lf 7896107282434980642868) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 123160269373654) (lf 1035940072937799756) (lf 123160269373654) (lf 123160269373654)) (node (lf 3309887) (lf 138003608223814) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1122313) (lf 9060171787) (lf 909801898499457032) (lf 1122313)) (node (lf 15503646887) (lf 810731499703140376) (lf 15503646887) (lf 15503646887)) (node (lf 57729259970569) (lf 981884781439172662) (lf 57729259970569) (lf 57729259970569)) (node (lf 876621) (lf 1130517864806744072) (lf 876621) (lf 876621))) (node (node (lf 11879456909) (lf 1026919680147488820) (lf 111060607123476) (lf 11879456909)) (node (lf 16040468655) (lf 1035911485635477528) (lf 16040468655) (lf 16040468655)) (node (lf 1071978771065200842) (lf 123153758814266) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 16712130743) (lf 1130491477735243802) (lf 16712130743) (lf 16712130743))) (node (node (lf 1261025489527685140) (lf 9329164346) (lf 12349341728) (lf 1261025489527685140)) (node (lf 1107986675685277862) (lf 954857686116761644) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 122060220809366) (lf 918844282260521032) (lf 122060220809366) (lf 122060220809366)) (node (lf 3227925) (lf 138000118366250) (lf 3227925) (lf 3227925))) (node (node (lf 10625612834976808763408) (lf 1026938371845161046) (lf 96764003139632) (lf 10625612834976808763408)) (node (lf 1597507) (lf 8412679166894570913844) (lf 1597507) (lf 1597507)) (node (lf 1153045214564942032) (lf 1035944470984310868) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3195211) (lf 2007144) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1106053) (lf 3440987) (lf 82472499068936) (lf 1106053)) (node (lf 11476967587) (lf 1035951066443415563) (lf 909834881834991684) (lf 11476967587)) (node (lf 55531042021381) (lf 918834384642457654) (lf 55531042021381) (lf 55531042021381)) (node (lf 1035953273856082082) (lf 8486529214475047567450) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 1663115) (lf 1026904286984699928) (lf 747674508655378444) (lf 1663115)) (node (lf 32438747504683) (lf 963853888912834584) (lf 32438747504683) (lf 32438747504683)) (node (lf 113813212455107) (lf 1008911876090232890) (lf 113813212455107) (lf 113813212455107)) (node (lf 17248690353) (lf 137998105100300) (lf 17248690353) (lf 17248690353))) (node (node (lf 14161240211) (lf 963870385144250422) (lf 7453277321781414592534) (lf 14161240211)) (node (lf 1450157) (lf 8486322023603420708908) (lf 1450157) (lf 1450157)) (node (lf 15101206729) (lf 8043699256020504772672) (lf 15101206729) (lf 15101206729)) (node (lf 2105565) (lf 138001058627616) (lf 2105565) (lf 2105565))) (node (node (lf 1269787) (lf 954873081225707592) (lf 11006427172) (lf 1269787)) (node (lf 12953526425) (lf 1035922480751755308) (lf 12953526425) (lf 12953526425)) (node (lf 14832853205) (lf 1026930673317609544) (lf 14832853205) (lf 14832853205)) (node (lf 3227941) (lf 138000521297968) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1089541) (lf 3178857) (lf 6272640657369000624136) (lf 1089541)) (node (lf 11611185315) (lf 125352782102539) (lf 122052770775110) (lf 11611185315)) (node (lf 125907840311429) (lf 8412580088802280210486) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731273482311) (lf 9150621013826612281444) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 385041) (lf 918828891043889196) (lf 9395814412) (lf 385041)) (node (lf 3020251173) (lf 864774699795087384) (lf 3020251173) (lf 3020251173)) (node (lf 121510062301387) (lf 1035940071326974010) (lf 121510062301387) (lf 121510062301387)) (node (lf 2007219) (lf 1130500273425743892) (lf 2007219) (lf 2007219))) (node (node (lf 14295441557) (lf 105557411708935) (lf 6272631660065350516762) (lf 14295441557)) (node (lf 12282388643) (lf 7822284272944942678060) (lf 12282388643) (lf 12282388643)) (node (lf 14698602707) (lf 8265105220901695832128) (lf 14698602707) (lf 14698602707)) (node (lf 3195139) (lf 137999715713060) (lf 3195139) (lf 3195139))) (node (node (lf 10805747853) (lf 981896878281670732) (lf 999890383050162214) (lf 10805747853)) (node (lf 8523358267) (lf 98964502691892) (lf 8523358267) (lf 8523358267)) (node (lf 69825364451415) (lf 981896876067078220) (lf 69825364451415) (lf 69825364451415)) (node (lf 3375413) (lf 16443277380) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221601413) (lf 3473785) (lf 101164197134344) (lf 13221601413)) (node (lf 30239724199971) (lf 136348771008632) (lf 30239724199971) (lf 30239724199971)) (node (lf 98530627489893313900199942) (lf 918834387998048310) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755045) (lf 1103473177297993736) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1140957193) (lf 94566456066055) (lf 90169885884436) (lf 1140957193)) (node (lf 1433647) (lf 8265105198911463276568) (lf 1433647) (lf 1433647)) (node (lf 5302214727) (lf 117654858416186) (lf 5302214727) (lf 5302214727)) (node (lf 2023543) (lf 1130496975025029142) (lf 2023543) (lf 2023543))) (node (node (lf 118209782161559) (lf 126452897726522) (lf 111061009776666) (lf 118209782161559)) (node (lf 1499191) (lf 7896125292435443646508) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 1008911878103760960) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195149) (lf 1103496269055787046) (lf 3195149) (lf 3195149))) (node (node (lf 253979) (lf 1035944471588290644) (lf 1071950177185087530) (lf 253979)) (node (lf 175926222913568) (lf 900818889976905780) (lf 175926222913568) (lf 175926222913568)) (node (lf 1843297) (lf 8043744303011894837332) (lf 1843297) (lf 1843297)) (node (lf 3522881) (lf 138004682096710) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9740205143286557491204) (lf 774702708119928856) (lf 9127657480) (lf 9740205143286557491204)) (node (lf 12416508069) (lf 7822230218754297856024) (lf 12416508069) (lf 12416508069)) (node (lf 114362699776136) (lf 1008906379203444790) (lf 114362699776136) (lf 114362699776136)) (node (lf 630829) (lf 134699302060040) (lf 630829) (lf 630829))) (node (node (lf 14026940553) (lf 98965107064884) (lf 122055723565076) (lf 14026940553)) (node (lf 1071953480082866342) (lf 7084360466799689891884) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 53331750395977) (lf 125352782102586) (lf 53331750395977) (lf 53331750395977)) (node (lf 1117028512710705334) (lf 1130500273828397082) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 88520954929301) (lf 963875882433953856) (lf 10737991712) (lf 88520954929301)) (node (lf 1107986125593821334) (lf 8486466138791496826924) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1108007568553951382) (lf 8265096218100487585864) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3277079) (lf 16443064362) (lf 3277079) (lf 3277079))) (node (node (lf 10805780625) (lf 1117010364392734806) (lf 11812012080) (lf 10805780625)) (node (lf 6644392003) (lf 8412697181293080428596) (lf 6644392003) (lf 6644392003)) (node (lf 1153045214564843680) (lf 8486484176279750525014) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3391821) (lf 138003608305758) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1597573) (lf 3211615) (lf 6493947543058389352456) (lf 1597573)) (node (lf 15235080355) (lf 1117015860944044043) (lf 114362363281476) (lf 15235080355)) (node (lf 125907571876035) (lf 1008906378532044854) (lf 125907571876035) (lf 125907571876035)) (node (lf 55531981545509) (lf 1035947768177016922) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 81000834017446539126980612) (lf 83571944275992) (lf 828755799320117260) (lf 81000834017446539126980612)) (node (lf 90068884532267570048622602) (lf 1035911484024504344) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 927853687049044106) (lf 1116998268757737530) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 140753461969072) (lf 1130525561656688652) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 46732801122323) (lf 1026920777309929483) (lf 12349259798) (lf 46732801122323)) (node (lf 1581233) (lf 918828887084318764) (lf 1581233) (lf 1581233)) (node (lf 8265082710607389065360) (lf 918839884214009920) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1810621) (lf 1130514567882424352) (lf 1810621) (lf 1810621))) (node (node (lf 10404368998033136959498) (lf 1026930672914726919) (lf 765703200816054310) (lf 10404368998033136959498)) (node (lf 9150449853405433594008) (lf 819754092120686644) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 15101305037) (lf 1035937873914544200) (lf 15101305037) (lf 15101305037)) (node (lf 3227943) (lf 138002266783818) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630585349) (lf 3285391) (lf 91268592222216) (lf 4630585349)) (node (lf 125906229436579) (lf 1117019159478976523) (lf 13556842570) (lf 125906229436579)) (node (lf 8412634141899923931268) (lf 7896107283534492270646) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61029808136231) (lf 1117018060370149476) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81605370723245044590002182) (lf 963864887317676076) (lf 909804097522712588) (lf 81605370723245044590002182)) (node (lf 3288702989) (lf 8043681219631762702360) (lf 3288702989) (lf 3288702989)) (node (lf 114912724033677) (lf 963886874261880890) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023603) (lf 134700107087892) (lf 2023603) (lf 2023603))) (node (node (lf 14295670933) (lf 109960223064122) (lf 91269800181786) (lf 14295670933)) (node (lf 169328347856932) (lf 8412580083304722071596) (lf 169328347856932) (lf 169328347856932)) (node (lf 14698569875) (lf 9150548936441364922432) (lf 14698569875) (lf 14698569875)) (node (lf 3293443) (lf 134701181108260) (lf 3293443) (lf 3293443))) (node (node (lf 12684796045) (lf 1026932871938015243) (lf 11140923430) (lf 12684796045)) (node (lf 8523358239) (lf 7896071253637961613364) (lf 8523358239) (lf 8523358239)) (node (lf 105785658228184424664121374) (lf 1008918473831350348) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3359031) (lf 138001863475268) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1105927) (lf 3219847) (lf 7453367386077380771848) (lf 1105927)) (node (lf 10847144907794593103878) (lf 7379472332187444281368) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1646665) (lf 954863183674900534) (lf 1646665) (lf 1646665)) (node (lf 1621353597059760200) (lf 134702523547656) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 2214731785) (lf 819754091852234763) (lf 93468420816916) (lf 2214731785)) (node (lf 3154468903) (lf 8265123213309972791320) (lf 3154468903) (lf 3154468903)) (node (lf 7449731143) (lf 1035947767908483130) (lf 7449731143) (lf 7449731143)) (node (lf 8121147447) (lf 137998776188950) (lf 8121147447) (lf 8121147447))) (node (node (lf 7896026202252887867526) (lf 9060565050) (lf 7453232291282698944544) (lf 7896026202252887867526)) (node (lf 7986405415) (lf 8486421102795223040044) (lf 7986405415) (lf 7986405415)) (node (lf 47834326425623) (lf 1026926276613275712) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326221) (lf 1130525563401519142) (lf 3326221) (lf 3326221))) (node (node (lf 778271) (lf 116556688949255) (lf 8781559999676346351658) (lf 778271)) (node (lf 141300197695649) (lf 8265060178308352278580) (lf 141300197695649) (lf 141300197695649)) (node (lf 1585320401457250336) (lf 8265123246295321624660) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3227973) (lf 138002266128458) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10268844169) (lf 810731505138958360) (lf 6272568601973985820684) (lf 10268844169)) (node (lf 12416508041) (lf 8486313005409049673752) (lf 12416508041) (lf 12416508041)) (node (lf 114362699776136) (lf 9150611981338590085174) (lf 114362699776136) (lf 114362699776136)) (node (lf 69826438324303) (lf 1130484879725854732) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7674638256168252833928) (lf 98965107228724) (lf 7453178242589612261398) (lf 7674638256168252833928)) (node (lf 11215908654132681342992) (lf 8412526040109193527340) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12396644407632502292496) (lf 136347495776314) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 25233924214) (lf 1103492969715548186) (lf 25233924214) (lf 25233924214))) (node (node (lf 101715631349911) (lf 1026926277485690944) (lf 111061412429856) (lf 101715631349911)) (node (lf 136901614297269) (lf 8412697176895033917484) (lf 136901614297269) (lf 136901614297269)) (node (lf 1558297154224275482) (lf 8265105225299742343240) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3490073) (lf 138000118644778) (lf 3490073) (lf 3490073))) (node (node (lf 15100813457) (lf 1008926172627337306) (lf 122058139484230) (lf 15100813457)) (node (lf 15235326147) (lf 8486511179185817124916) (lf 15235326147) (lf 15235326147)) (node (lf 7181475939) (lf 9150593984532266614870) (lf 7181475939) (lf 7181475939)) (node (lf 3244369) (lf 5682227753418909384712) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 286725) (lf 3490133) (lf 7453151213295266594824) (lf 286725)) (node (lf 2617548835) (lf 1117012562409111563) (lf 13960151120) (lf 2617548835)) (node (lf 46734143692867) (lf 1026919679543509044) (lf 46734143692867) (lf 46734143692867)) (node (lf 7181459523) (lf 1035945570495938646) (lf 7181459523) (lf 7181459523))) (node (node (lf 106507) (lf 900803497418096664) (lf 6493947545257412608012) (lf 106507)) (node (lf 828759099600830600) (lf 7084369463003828371480) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 58829979623499) (lf 100064014712886) (lf 58829979623499) (lf 58829979623499)) (node (lf 13503584176538181550126) (lf 1130494775330652172) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5570224147) (lf 864791193073483830) (lf 90170020102166) (lf 5570224147)) (node (lf 11879702701) (lf 7084369473998944649260) (lf 11879702701) (lf 11879702701)) (node (lf 14027448521) (lf 8265042170506912530496) (lf 14027448521) (lf 14027448521)) (node (lf 136905708437688) (lf 137999044902938) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 101715631349897) (lf 105562445267008) (lf 91270471270436) (lf 101715631349897)) (node (lf 16711622839) (lf 1008900882987483180) (lf 16711622839) (lf 16711622839)) (node (lf 120410684874907) (lf 8486484168583169130568) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293467) (lf 138000521019440) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1204363) (lf 3408225) (lf 828750301493461000) (lf 1204363)) (node (lf 29140078338083) (lf 1035953267949748324) (lf 13556596806) (lf 29140078338083)) (node (lf 125907840344261) (lf 100064014319670) (lf 125907840344261) (lf 125907840344261)) (node (lf 13134550210374361710628) (lf 8486529217773582450784) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 11610988677) (lf 83572212875288) (lf 828759097855049740) (lf 11610988677)) (node (lf 94569476931722) (lf 7822284261949826400280) (lf 94569476931722) (lf 94569476931722)) (node (lf 44535388921925) (lf 1026930672914726970) (lf 44535388921925) (lf 44535388921925)) (node (lf 811059) (lf 1130485979774369812) (lf 811059) (lf 811059))) (node (node (lf 10182981044251920580612) (lf 100062672109579) (lf 999881586957139990) (lf 10182981044251920580612)) (node (lf 3959857203) (lf 1026915279751823404) (lf 3959857203) (lf 3959857203)) (node (lf 5839151171) (lf 8265096213702441074752) (lf 5839151171) (lf 5839151171)) (node (lf 17249018081) (lf 1130534359092019232) (lf 17249018081) (lf 17249018081))) (node (node (lf 10805797013) (lf 109958276907015) (lf 101166210400294) (lf 10805797013)) (node (lf 12953559213) (lf 864790088797077556) (lf 12953559213) (lf 12953559213)) (node (lf 1826911) (lf 954875278302806092) (lf 1826911) (lf 1826911)) (node (lf 3244331) (lf 138003608961118) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630814725) (lf 3473779) (lf 7453250292487068925960) (lf 4630814725)) (node (lf 15369412773) (lf 136347495776267) (lf 15972810856) (lf 15369412773)) (node (lf 56629748359235) (lf 900819989488533558) (lf 56629748359235) (lf 56629748359235)) (node (lf 135805726941351) (lf 1103458883646619656) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1433739) (lf 1026915282100977708) (lf 82473304375316) (lf 1433739)) (node (lf 103915460059301) (lf 8412634115505134338072) (lf 103915460059301) (lf 103915460059301)) (node (lf 990904631520952460) (lf 116555346772026) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1859763) (lf 134700107366420) (lf 1859763) (lf 1859763))) (node (node (lf 84022336846697872777953286) (lf 119855827861562) (lf 7453277323980437848090) (lf 84022336846697872777953286)) (node (lf 103916265447573) (lf 7527172396562072010796) (lf 103916265447573) (lf 103916265447573)) (node (lf 1531270608053633044) (lf 981890278997311552) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3178761) (lf 138001058676774) (lf 3178761) (lf 3178761))) (node (node (lf 990895282853200012) (lf 1117004865827602443) (lf 7453277332776530870314) (lf 990895282853200012)) (node (lf 8523309087) (lf 864790091615698996) (lf 8523309087) (lf 8523309087)) (node (lf 123710025162959) (lf 1026932873683042380) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211583) (lf 2007110) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1122439) (lf 3441023) (lf 7674755336560062316552) (lf 1122439)) (node (lf 15503515811) (lf 9150359763266782461976) (lf 15503515811) (lf 15503515811)) (node (lf 44535120453641) (lf 963870382929657910) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030076604459) (lf 137997836664840) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5436219409) (lf 918833289090400308) (lf 909808493555925012) (lf 5436219409)) (node (lf 909359) (lf 1026904285038542872) (lf 909359) (lf 909359)) (node (lf 14966972619) (lf 1035951066443415610) (lf 14966972619) (lf 14966972619)) (node (lf 7986667575) (lf 1130525562327777302) (lf 7986667575) (lf 7986667575))) (node (node (lf 13745439023113) (lf 136348770959418) (lf 792721502327144480) (lf 13745439023113)) (node (lf 135802102669463) (lf 8265096202707324796972) (lf 135802102669463) (lf 135802102669463)) (node (lf 12618104422856248573974) (lf 105561572851776) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3293455) (lf 1130500274902138922) (lf 3293455) (lf 3293455))) (node (node (lf 53328528744465) (lf 1008923973335646294) (lf 882802290967740464) (lf 53328528744465)) (node (lf 1153027620096835744) (lf 954862085505450036) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 141302345490593) (lf 8486529211176512684116) (lf 141302345490593) (lf 141302345490593)) (node (lf 3260743) (lf 1130534362313244752) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548883) (lf 3424599) (lf 828744803935240200) (lf 548883)) (node (lf 3422871587) (lf 119856096591962) (lf 1507432) (lf 3422871587)) (node (lf 55530505183301) (lf 1116991672091082804) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789603) (lf 8486511200076538052698) (lf 15369789603) (lf 15369789603))) (node (node (lf 1155211) (lf 963853892201398296) (lf 828752500785184780) (lf 1155211)) (node (lf 101166882275464) (lf 819738703521300504) (lf 101166882275464) (lf 101166882275464)) (node (lf 99740291179273090748661770) (lf 954868679756480570) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17248936145) (lf 1103489670241091596) (lf 17248936145) (lf 17248936145))) (node (node (lf 12013723795) (lf 918834388602028086) (lf 7453250300183650320406) (lf 12013723795)) (node (lf 1450159) (lf 7896026213243641315372) (lf 1450159) (lf 1450159)) (node (lf 15101206733) (lf 900825487046672448) (lf 15101206733) (lf 15101206733)) (node (lf 2056413) (lf 1130496975696117792) (lf 2056413) (lf 2056413))) (node (node (lf 828746454143238280) (lf 105561572507659) (lf 828759099465662500) (lf 828746454143238280)) (node (lf 12416622745) (lf 1026915281496997932) (lf 12416622745) (lf 12416622745)) (node (lf 9224362949183415074970) (lf 9150593976835685220424) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244321) (lf 16845766704) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597587) (lf 3539297) (lf 720650714149552136) (lf 1597587)) (node (lf 10773132750418740527108) (lf 1117018061242564708) (lf 14898937926) (lf 10773132750418740527108)) (node (lf 125907571875973) (lf 7896071254737473241142) (lf 125907571875973) (lf 125907571875973)) (node (lf 1099004218327990436) (lf 123153758896224) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 7527046280383705464964) (lf 94567328596012) (lf 12349177868) (lf 7527046280383705464964)) (node (lf 26941055131661) (lf 8412580072309605793816) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388872717) (lf 981896874993221690) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056437) (lf 1103473178103300116) (lf 2056437) (lf 2056437))) (node (node (lf 117110136283283) (lf 100064618856502) (lf 10067181590) (lf 117110136283283)) (node (lf 12282405043) (lf 94566456180780) (lf 12282405043) (lf 12282405043)) (node (lf 14698586323) (lf 9150539929242110165056) (lf 14698586323) (lf 14698586323)) (node (lf 17248821441) (lf 134702523777060) (lf 17248821441) (lf 17248821441))) (node (node (lf 10403094669) (lf 109960223506504) (lf 7453367402570055188518) (lf 10403094669)) (node (lf 1548461) (lf 1026919677798334516) (lf 1548461) (lf 1548461)) (node (lf 69825498701903) (lf 963882477557563468) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211569) (lf 134703328313412) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221568645) (lf 3408249) (lf 7453277314084833198088) (lf 13221568645)) (node (lf 125906229436549) (lf 9329164394) (lf 125906229436549) (lf 125906229436549)) (node (lf 56630151012419) (lf 8412634131997808754742) (lf 56630151012419) (lf 56630151012419)) (node (lf 135255434215590) (lf 1130488177992351752) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 1695919) (lf 94567328989228) (lf 7453205263087864905748) (lf 1695919)) (node (lf 846773498580123788) (lf 954846691000483864) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5436465223) (lf 1008923970718318650) (lf 5436465223) (lf 5436465223)) (node (lf 2007269) (lf 1130491477466808342) (lf 2007269) (lf 2007269))) (node (node (lf 84023517546408279781031942) (lf 123154631229498) (lf 909811792090808346) (lf 84023517546408279781031942)) (node (lf 9002839869819446395028) (lf 900814490588217388) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269653364932) (lf 8486511185782886891584) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3293449) (lf 137999849930790) (lf 3293449) (lf 3293449))) (node (node (lf 2214846487) (lf 1008922873824018516) (lf 12349423658) (lf 2214846487)) (node (lf 11732696716321784971294) (lf 8265042163909842763828) (lf 11732696716321784971294) (lf 11732696716321784971294)) (node (lf 123160269373646) (lf 1117004865827848268) (lf 123160269373646) (lf 123160269373646)) (node (lf 3350935) (lf 16442523718) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9739988966106397196292) (lf 117656804573195) (lf 8781559980984648679432) (lf 9739988966106397196292)) (node (lf 127005875364007) (lf 7084360455804573614104) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874249) (lf 981884782781349942) (lf 57729796874249) (lf 57729796874249)) (node (lf 876589) (lf 16442785800) (lf 876589) (lf 876589))) (node (node (lf 14026940557) (lf 1026919677798285323) (lf 8191264177221939052564) (lf 14026940557)) (node (lf 11745452199) (lf 1116976278525526040) (lf 11745452199) (lf 11745452199)) (node (lf 1712209) (lf 1035953265466703930) (lf 1712209) (lf 1712209)) (node (lf 16577781975) (lf 1130493676758532122) (lf 16577781975) (lf 16577781975))) (node (node (lf 1261021641035644936) (lf 900825487650652224) (lf 999900283084193824) (lf 1261021641035644936)) (node (lf 1107986675685277846) (lf 9150539918246993887276) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1108007568553951382) (lf 9150503904843137646664) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3162391) (lf 1103492970789290026) (lf 3162391) (lf 3162391))) (node (node (lf 10625756950164884619280) (lf 1035945571099918422) (lf 111062486171696) (lf 10625756950164884619280)) (node (lf 4765294659) (lf 963869283418030132) (lf 4765294659) (lf 4765294659)) (node (lf 1013431976714698912) (lf 116556689129556) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3260747) (lf 2056296) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1138821) (lf 3473755) (lf 8191029983444245594120) (lf 1138821)) (node (lf 12013838499) (lf 123154362876000) (lf 13153910852) (lf 12013838499)) (node (lf 97926681079912863791333380) (lf 954863182198292534) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 1026940568922259546) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 1026904284635267083) (lf 7453232280287582666764) (lf 1155085)) (node (lf 58827831877675) (lf 981868287690752024) (lf 58827831877675) (lf 58827831877675)) (node (lf 120410416455883) (lf 1026926274868150330) (lf 120410416455883) (lf 120410416455883)) (node (lf 17181819088) (lf 1130514566540247052) (lf 17181819088) (lf 17181819088))) (node (node (lf 7748434236364146507923) (lf 981884783385329718) (lf 96767089967126) (lf 7748434236364146507923)) (node (lf 106114751766673) (lf 819749697295401004) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085524113) (lf 8265060184905422045248) (lf 123709085524113) (lf 123709085524113)) (node (lf 2105533) (lf 1130511269347491872) (lf 2105533) (lf 2105533))) (node (node (lf 50031738740763) (lf 963880280480464968) (lf 122056797306916) (lf 50031738740763)) (node (lf 16711688377) (lf 1116987273641803820) (lf 16711688377) (lf 16711688377)) (node (lf 14832853197) (lf 9150611991234194735176) (lf 14832853197) (lf 14832853197)) (node (lf 3309861) (lf 1130534360165761072) (lf 3309861) (lf 3309861)))) (node (node (node (lf 872488965) (lf 3342697) (lf 828753600028393480) (lf 872488965)) (node (lf 12148056227) (lf 126450951569419) (lf 1071978764487606342) (lf 12148056227)) (node (lf 125908377182341) (lf 8486367065097252634678) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029942616135) (lf 1035953267077333092) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 647185) (lf 918828887084204043) (lf 76972793839628) (lf 647185)) (node (lf 3020251149) (lf 7527172385566955733016) (lf 3020251149) (lf 3020251149)) (node (lf 114912724082829) (lf 112157300195386) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056439) (lf 134702523645972) (lf 2056439) (lf 2056439))) (node (node (lf 117110136316053) (lf 105562176487482) (lf 7453223280784909303834) (lf 117110136316053)) (node (lf 12282388627) (lf 7896071249239915102252) (lf 12282388627) (lf 12282388627)) (node (lf 14430134467) (lf 8412679173491640680512) (lf 14430134467) (lf 14430134467)) (node (lf 3227907) (lf 1130514568150859812) (lf 3227907) (lf 3227907))) (node (node (lf 12684894357) (lf 1008918475777507404) (lf 111061815083046) (lf 12684894357)) (node (lf 4362526767) (lf 7379562419573154644020) (lf 4362526767) (lf 4362526767)) (node (lf 69825364451407) (lf 9150566957436944203852) (lf 69825364451407) (lf 69825364451407)) (node (lf 3391797) (lf 16845930564) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074183301) (lf 3506553) (lf 909828288926007304) (lf 11074183301)) (node (lf 56628540137507) (lf 6641602569237720039448) (lf 56628540137507) (lf 56628540137507)) (node (lf 98531217785703672605851654) (lf 7896161326730020814902) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498697) (lf 1130494775062216712) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 2214731789) (lf 94566456066059) (lf 7453232284685629177876) (lf 2214731789)) (node (lf 3288719403) (lf 8412679151501408124952) (lf 3288719403) (lf 3288719403)) (node (lf 6375989323) (lf 117656200593466) (lf 6375989323) (lf 6375989323)) (node (lf 8523817079) (lf 1130500273559961622) (lf 8523817079) (lf 8523817079))) (node (node (lf 118209782145171) (lf 126450682773515) (lf 909811794104107034) (lf 118209782145171)) (node (lf 3691405351) (lf 8043699245025388494892) (lf 3691405351) (lf 3691405351)) (node (lf 1098999269653250196) (lf 8486529200181396406336) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3244301) (lf 1130517866820010022) (lf 3244301) (lf 3244301))) (node (node (lf 6375596059) (lf 1035944469373550603) (lf 7674755355251759988778) (lf 6375596059)) (node (lf 106115557171361) (lf 7822338320538517733428) (lf 106115557171361) (lf 106115557171361)) (node (lf 53332689952801) (lf 8265105231896812109908) (lf 53332689952801) (lf 53332689952801)) (node (lf 3547567) (lf 1130517869235929162) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205143287027277830) (lf 810731499300257799) (lf 130851011411976) (lf 9740205143287027277830)) (node (lf 11208532105) (lf 7896017195049270280216) (lf 11208532105) (lf 11208532105)) (node (lf 114362699776136) (lf 1008906380545622070) (lf 114362699776136) (lf 114362699776136)) (node (lf 1957999) (lf 137997836943368) (lf 1957999) (lf 1957999))) (node (node (lf 11879587985) (lf 98965375500340) (lf 9932963860) (lf 11879587985)) (node (lf 1450033) (lf 7527082324569524437036) (lf 1450033) (lf 1450033)) (node (lf 53331750363153) (lf 126450951569466) (lf 53331750363153) (lf 53331750363153)) (node (lf 2039929) (lf 138001058578458) (lf 2039929) (lf 2039929))) (node (node (lf 84122774184073) (lf 1008911878707740736) (lf 999887084515278880) (lf 84122774184073)) (node (lf 106115288719541) (lf 963864885371519020) (lf 106115288719541) (lf 106115288719541)) (node (lf 1794139) (lf 8412670170690432434248) (lf 1794139) (lf 1794139)) (node (lf 3293463) (lf 16845717546) (lf 3293463) (lf 3293463))) (node (node (lf 12953329817) (lf 117656804900950) (lf 13154844740) (lf 12953329817)) (node (lf 97322144410151951708749891) (lf 981883681927544884) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1153045214430625952) (lf 9150566962934502342742) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3457357) (lf 1130534363252768862) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138823) (lf 3277151) (lf 7453178234893030866952) (lf 1138823)) (node (lf 12013887651) (lf 123154363039840) (lf 122058944790596) (lf 12013887651)) (node (lf 117111747289283) (lf 1026920777309962294) (lf 117111747289283) (lf 117111747289283)) (node (lf 7047258181) (lf 1035947769519194202) (lf 7047258181) (lf 7047258181))) (node (node (lf 9887797121270329483274) (lf 83572212711448) (lf 765688907164893196) (lf 9887797121270329483274)) (node (lf 90068884532267569981440010) (lf 83569997725720) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 981897982156300426) (lf 105561572507706) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 17181573296) (lf 134699570495500) (lf 17181573296) (lf 17181573296))) (node (node (lf 29138736029701) (lf 1035927978913873974) (lf 999900282413105174) (lf 29138736029701)) (node (lf 1450129) (lf 954857684640153644) (lf 1450129) (lf 1450129)) (node (lf 1728595) (lf 9150503900445091135552) (lf 1728595) (lf 1728595)) (node (lf 1153058959936684220) (lf 1130517866417356832) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 10404369013426501148682) (lf 1026930675263766600) (lf 7453250308979743342630) (lf 10404369013426501148682)) (node (lf 3959840811) (lf 7084369478396991160372) (lf 3959840811) (lf 3959840811)) (node (lf 1843421) (lf 1117002666804592712) (lf 1843421) (lf 1843421)) (node (lf 3260711) (lf 134704134553680) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409392645) (lf 3309935) (lf 747672311913824264) (lf 1409392645)) (node (lf 12148121765) (lf 126452897923174) (lf 8781650089261079969866) (lf 12148121765)) (node (lf 8412670170696942895236) (lf 8043681236124437119030) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 65427854647335) (lf 1117019159479009382) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1187979) (lf 963864887586111532) (lf 122055186694156) (lf 1187979)) (node (lf 3020201997) (lf 8265042148516679974936) (lf 3020201997) (lf 3020201997)) (node (lf 121510062301325) (lf 981901273039798330) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056419) (lf 137998641971220) (lf 2056419) (lf 2056419))) (node (node (lf 117110136283269) (lf 112159514787898) (lf 6494019610548032061466) (lf 117110136283269)) (node (lf 169328347856916) (lf 8486367059599694495788) (lf 169328347856916) (lf 169328347856916)) (node (lf 1744981) (lf 963875881829974080) (lf 1744981) (lf 1744981)) (node (lf 3318163) (lf 1130534359360454692) (lf 3318163) (lf 3318163))) (node (node (lf 14832279693) (lf 1035940073541779532) (lf 999890383721447462) (lf 14832279693)) (node (lf 3959873583) (lf 8043645206227906461748) (lf 3959873583) (lf 3959873583)) (node (lf 105785658228184424395685918) (lf 1008918475173527628) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3408183) (lf 1130534361507938372) (lf 3408183) (lf 3408183)))) (node (node (node (lf 73735) (lf 3416479) (lf 107761266884616) (lf 73735)) (node (lf 10847144912192639614982) (lf 7527046284777389129752) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120453701) (lf 954863185017077814) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621361843598311496) (lf 138001058430984) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 3288473609) (lf 98965375107124) (lf 7453277320681902964756) (lf 3288473609)) (node (lf 385067) (lf 981868290106933272) (lf 385067) (lf 385067)) (node (lf 7449862223) (lf 119853881704506) (lf 7449862223) (lf 7449862223)) (node (lf 8523800679) (lf 1130514567211335702) (lf 8523800679) (lf 8523800679))) (node (node (lf 963870386017198214) (lf 7114014731) (lf 91270202834976) (lf 963870386017198214)) (node (lf 11437512780695877238806) (lf 918828889097732140) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232641372183) (lf 1035933474525855808) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162383) (lf 134701315325990) (lf 3162383) (lf 3162383))) (node (node (lf 1318945) (lf 116557293273172) (lf 122057199960106) (lf 1318945)) (node (lf 141300197630113) (lf 8412634130898297126964) (lf 141300197630113) (lf 141300197630113)) (node (lf 193520556703776) (lf 981901275455766612) (lf 193520556703776) (lf 193520556703776)) (node (lf 3342661) (lf 1130534361910591562) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13490069641) (lf 819738704125280280) (lf 675616914617319436) (lf 13490069641)) (node (lf 12416589989) (lf 810731502924365848) (lf 12416589989) (lf 12416589989)) (node (lf 1663051) (lf 1026920779055136822) (lf 1663051) (lf 1663051)) (node (lf 69826438324271) (lf 1130485979237498892) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1204243) (lf 98964502642699) (lf 8191048005539336503318) (lf 1204243)) (node (lf 1369129474381430828) (lf 810742498040643628) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 12396644407632502259728) (lf 8456585274) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 25233924200) (lf 1130514567479771162) (lf 25233924200) (lf 25233924200))) (node (node (lf 101715094462601) (lf 1035933476472012864) (lf 909815092638990368) (lf 101715094462601)) (node (lf 12953526455) (lf 981879283881033772) (lf 12953526455) (lf 12953526455)) (node (lf 1558297154224209946) (lf 8412679177889687191624) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162395) (lf 1130534359763107882) (lf 3162395) (lf 3162395))) (node (node (lf 15101075617) (lf 1035947770123173978) (lf 12348883014) (lf 15101075617)) (node (lf 14161633475) (lf 1008905279691817012) (lf 14161633475) (lf 14161633475)) (node (lf 6778806307) (lf 8486529212276024311894) (lf 6778806307) (lf 6778806307)) (node (lf 3293521) (lf 6272523563778688778248) (lf 3293521) (lf 3293521)))))) (node (node (node (node (node (lf 548869) (lf 3539285) (lf 81372987424776) (lf 548869)) (node (lf 2885984291) (lf 1117012563684425818) (lf 999913478834339920) (lf 2885984291)) (node (lf 46734412128323) (lf 1035926878798266420) (lf 46734412128323) (lf 46734412128323)) (node (lf 7181459491) (lf 117656200757334) (lf 7181459491) (lf 7181459491))) (node (node (lf 221195) (lf 918817895927611416) (lf 7453178237092054122508) (lf 221195)) (node (lf 101166882275492) (lf 8412535036313332006936) (lf 101166882275492) (lf 101166882275492)) (node (lf 58829979639883) (lf 1116992771602710582) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911055) (lf 1130496974353940492) (lf 16040911055) (lf 16040911055))) (node (node (lf 10134659219) (lf 864791188308672523) (lf 7453232285785140805654) (lf 10134659219)) (node (lf 106114751783085) (lf 7379517379178834346028) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101206735) (lf 8412616123096857378880) (lf 15101206735) (lf 15101206735)) (node (lf 140754200461496) (lf 1130534358689366042) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 6789122479188201341064) (lf 1116998269764829248) (lf 828755800930730020) (lf 6789122479188201341064)) (node (lf 136901614297241) (lf 8486529189186280128556) (lf 136901614297241) (lf 136901614297241)) (node (lf 9224371956933029675210) (lf 9150566955237920948296) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326235) (lf 1130514568956166192) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1335435) (lf 3440993) (lf 7453205256490795139080) (lf 1335435)) (node (lf 55528894275619) (lf 125353654567012) (lf 111057654333510) (lf 55528894275619)) (node (lf 112713432342661) (lf 7379562420672666271798) (lf 112713432342661) (lf 112713432342661)) (node (lf 125909316706469) (lf 1026943867457142880) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 13758472325) (lf 810742500255236140) (lf 792710504929165324) (lf 13758472325)) (node (lf 95668988559498) (lf 7896071238244798824472) (lf 95668988559498) (lf 95668988559498)) (node (lf 44535388921869) (lf 1035937872303685690) (lf 44535388921869) (lf 44535388921869)) (node (lf 679987) (lf 1130488178797658132) (lf 679987) (lf 679987))) (node (node (lf 10268876947) (lf 100064887128118) (lf 111060741341206) (lf 10268876947)) (node (lf 3959873587) (lf 1035922479140782124) (lf 3959873587) (lf 3959873587)) (node (lf 5839151123) (lf 8412670166292385923136) (lf 5839151123) (lf 5839151123)) (node (lf 17249018049) (lf 1103473179177041956) (lf 17249018049) (lf 17249018049))) (node (node (lf 10805797005) (lf 109960223342664) (lf 909828290939273254) (lf 10805797005)) (node (lf 1581245) (lf 900818886352912436) (lf 1581245) (lf 1581245)) (node (lf 53332690034775) (lf 954875279644983372) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260715) (lf 16443179112) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9463472261) (lf 3506547) (lf 93467615510536) (lf 9463472261)) (node (lf 15369281669) (lf 136348770959466) (lf 1071978764487688286) (lf 15369281669)) (node (lf 47834058006599) (lf 7822338321638029361206) (lf 47834058006599) (lf 47834058006599)) (node (lf 135255904018658) (lf 1130480481410842632) (lf 135255904018658) (lf 135255904018658))) (node (node (lf 1695883) (lf 1026915282369413164) (lf 7453178241490100633620) (lf 1695883)) (node (lf 95119232770189) (lf 9150503878454858579992) (lf 95119232770189) (lf 95119232770189)) (node (lf 990906280989720716) (lf 1117009263874179130) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1728691) (lf 137998642249748) (lf 1728691) (lf 1728691))) (node (node (lf 84023517438318590189256710) (lf 119852807700491) (lf 909828290133966874) (lf 84023517438318590189256710)) (node (lf 101716973625493) (lf 7822320301741961707564) (lf 101716973625493) (lf 101716973625493)) (node (lf 186922681532436) (lf 9150566950839874437184) (lf 186922681532436) (lf 186922681532436)) (node (lf 3211529) (lf 1103489671985922086) (lf 3211529) (lf 3211529))) (node (node (lf 990895282450497676) (lf 112159246762060) (lf 96768432144426) (lf 990895282450497676)) (node (lf 8523276335) (lf 9150449850652492824628) (lf 8523276335) (lf 8523276335)) (node (lf 122610245099727) (lf 1035940071595622476) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244351) (lf 2056262) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1237127) (lf 3506559) (lf 111059801817096) (lf 1237127)) (node (lf 12282355879) (lf 774702707247513624) (lf 12282355879) (lf 12282355879)) (node (lf 57729259986953) (lf 963870384271835190) (lf 57729259986953) (lf 57729259986953)) (node (lf 13355938164155175485482) (lf 1130514566271811592) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 9731940489) (lf 963869285364187188) (lf 9932685332) (lf 9731940489)) (node (lf 11879702699) (lf 9150611964845915668504) (lf 11879702699) (lf 11879702699)) (node (lf 16040714443) (lf 123152416636986) (lf 16040714443) (lf 16040714443)) (node (lf 16712130791) (lf 137998776467478) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143619768329) (lf 9060728890) (lf 101165807747104) (lf 18143619768329)) (node (lf 135801968320663) (lf 8412670155297269645356) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653068439) (lf 1116998269160849472) (lf 135804653068439) (lf 135804653068439)) (node (lf 3326223) (lf 138001058709546) (lf 3326223) (lf 3326223))) (node (node (lf 53330676293657) (lf 1008923970718318603) (lf 909823886718713904) (lf 53330676293657)) (node (lf 1153027619828400288) (lf 8043744285419708792884) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 123709890896033) (lf 1026937270387376212) (lf 123709890896033) (lf 123709890896033)) (node (lf 3293511) (lf 16443490398) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548899) (lf 3490135) (lf 675614715594063880) (lf 548899)) (node (lf 6644097059) (lf 1026943869403299936) (lf 15973417070) (lf 6644097059)) (node (lf 55531042054213) (lf 864791188308705334) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007363) (lf 9150593986731289870426) (lf 15504007363) (lf 15504007363))) (node (node (lf 1269899) (lf 981868290710913048) (lf 90169349013516) (lf 1269899)) (node (lf 101166882259080) (lf 864774695634288664) (lf 101166882259080) (lf 101166882259080)) (node (lf 99740291233317385855918090) (lf 963875879145439290) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 17248936113) (lf 1130511268005314572) (lf 17248936113) (lf 17248936113))) (node (node (lf 14161207443) (lf 954863185621057590) (lf 93468555034646) (lf 14161207443)) (node (lf 12953460911) (lf 8043600165833586163756) (lf 12953460911) (lf 12953460911)) (node (lf 123709085556881) (lf 7822338327135587500096) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056381) (lf 1130500274231050272) (lf 2056381) (lf 2056381))) (node (node (lf 828750302635278472) (lf 105562445430848) (lf 96768029491236) (lf 828750302635278472)) (node (lf 16711622837) (lf 1035922479409578028) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956382669815962) (lf 1008916276150272072) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277089) (lf 1130525564072607792) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597603) (lf 3391845) (lf 7453223270889304653832) (lf 1597603)) (node (lf 10773348927599370608674) (lf 125352782102535) (lf 852038) (lf 10773348927599370608674)) (node (lf 125908377247941) (lf 8043645207327418089526) (lf 125908377247941) (lf 125908377247941)) (node (lf 134155788124324) (lf 1117015861346893920) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 139275) (lf 900814492534374444) (lf 882782497476739084) (lf 139275)) (node (lf 3288703019) (lf 8486367048604578218008) (lf 3288703019) (lf 3288703019)) (node (lf 12248998395249496195084) (lf 1008918473160097850) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2007267) (lf 1130494775867523092) (lf 2007267) (lf 2007267))) (node (node (lf 10268876933) (lf 100064014286859) (lf 130851950936086) (lf 10268876933)) (node (lf 12148170915) (lf 7379562415175108132908) (lf 12148170915) (lf 12148170915)) (node (lf 14295916739) (lf 954868682575216704) (lf 14295916739) (lf 14295916739)) (node (lf 3162371) (lf 138001058660388) (lf 3162371) (lf 3162371))) (node (node (lf 12684845205) (lf 954875280248963148) (lf 909818389160575014) (lf 12684845205)) (node (lf 4362559543) (lf 1035926877187293236) (lf 4362559543) (lf 4362559543)) (node (lf 69825498701855) (lf 8265123241897275113548) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244337) (lf 138001863196740) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10000375941) (lf 3424633) (lf 96766150443016) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 136348502573176) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630687883331) (lf 8486421108292781178934) (lf 56630687883331) (lf 56630687883331)) (node (lf 135255904018598) (lf 1130491476527284232) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 927837190414745734) (lf 1116987273641295883) (lf 87970862596116) (lf 927837190414745734)) (node (lf 846771849111306380) (lf 954846692342661144) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6376005711) (lf 1026938369496236090) (lf 6376005711) (lf 6376005711)) (node (lf 2007253) (lf 1130493676490096662) (lf 2007253) (lf 2007253))) (node (node (lf 100615582834835) (lf 125351036928011) (lf 10335338522) (lf 100615582834835)) (node (lf 9002857884217955877012) (lf 900814491930394668) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653364884) (lf 1008911876761583680) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3326217) (lf 1103492970520854566) (lf 3326217) (lf 3326217))) (node (node (lf 270367) (lf 1026937269984591879) (lf 882798992432857130) (lf 270367)) (node (lf 1581121) (lf 8412616116499787612212) (lf 1581121) (lf 1581121)) (node (lf 123160269340878) (lf 112158642618444) (lf 123160269340878) (lf 123160269340878)) (node (lf 3408193) (lf 16845176902) (lf 3408193) (lf 3408193)))) (node (node (node (lf 79791760533807327459983364) (lf 123154362793995) (lf 114358336749576) (lf 79791760533807327459983364)) (node (lf 8486322024707295297670) (lf 7379508360984463310872) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455598217) (lf 8412724203990356328502) (lf 114912455598217) (lf 114912455598217)) (node (lf 827469) (lf 16845438984) (lf 827469) (lf 827469))) (node (node (lf 10805715081) (lf 1035926879402246196) (lf 8781559987581718446100) (lf 10805715081)) (node (lf 16040452267) (lf 83571340296216) (lf 16040452267) (lf 16040452267)) (node (lf 53331750412365) (lf 125351439925306) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577781943) (lf 1130494776270176282) (lf 16577781943) (lf 16577781943))) (node (node (lf 1261025489527685128) (lf 918839886428602432) (lf 882793494874718240) (lf 1261025489527685128)) (node (lf 9076626847213796245654) (lf 954857687458938924) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135254360342678) (lf 918844283602698312) (lf 135254360342678) (lf 135254360342678)) (node (lf 3211543) (lf 1130514568553513002) (lf 3211543) (lf 3211543))) (node (node (lf 10625756967207516225552) (lf 1035945568885194763) (lf 909823888732012592) (lf 10625756967207516225552)) (node (lf 5033730115) (lf 963869284760207412) (lf 5033730115) (lf 5033730115)) (node (lf 1153045214564941984) (lf 1117009264277127252) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293515) (lf 16846274670) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1204357) (lf 3539291) (lf 8781325793804024987656) (lf 1204357)) (node (lf 15235063971) (lf 123154631311456) (lf 1071964470836248644) (lf 15235063971)) (node (lf 112713432342723) (lf 963870381587251254) (lf 112713432342723) (lf 112713432342723)) (node (lf 7047258211) (lf 9150612001129799385178) (lf 7047258211) (lf 7047258211))) (node (node (lf 9887652990688889487364) (lf 1035911486239457304) (lf 91268860657676) (lf 9887652990688889487364)) (node (lf 90067113590792198824411146) (lf 1008889885857628184) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410282221763) (lf 1035933474257109050) (lf 120410282221763) (lf 120410282221763)) (node (lf 17181819056) (lf 1130517865075179532) (lf 17181819056) (lf 17181819056))) (node (node (lf 1220629) (lf 1008906381149601846) (lf 101165136658454) (lf 1220629)) (node (lf 12953460909) (lf 819749698637578284) (lf 12953460909) (lf 12953460909)) (node (lf 14027399313) (lf 8412634137495366893632) (lf 14027399313) (lf 14027399313)) (node (lf 2007261) (lf 137999447277600) (lf 2007261) (lf 2007261))) (node (node (lf 50031738707987) (lf 981894678989979720) (lf 11006705700) (lf 50031738707987)) (node (lf 136902151184537) (lf 94566456573996) (lf 136902151184537) (lf 136902151184537)) (node (lf 1810651) (lf 1026930674659786824) (lf 1810651) (lf 1810651)) (node (lf 3162407) (lf 16443179078) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409359877) (lf 3441003) (lf 747672309632122888) (lf 1409359877)) (node (lf 15369281699) (lf 126453166194790) (lf 130849266532422) (lf 15369281699)) (node (lf 8412670172896167502018) (lf 864791191127326774) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61029942616103) (lf 1117018059967381604) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 647199) (lf 918828891312324652) (lf 1071933684510670860) (lf 647199)) (node (lf 26941055082509) (lf 7822320290746845429784) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 1117004865827602490) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023651) (lf 138001058529300) (lf 2023651) (lf 2023651))) (node (node (lf 12147925125) (lf 105557411708939) (lf 6272640667264605274138) (lf 12147925125)) (node (lf 819754100241744018) (lf 8043645201829859950636) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14430134419) (lf 8486466149786613104704) (lf 14430134419) (lf 14430134419)) (node (lf 3252619) (lf 16443015204) (lf 3252619) (lf 3252619))) (node (node (lf 12684894349) (lf 1026932871938015239) (lf 8781559997477323096102) (lf 12684894349)) (node (lf 8523358263) (lf 7527136372163099492404) (lf 8523358263) (lf 8523358263)) (node (lf 69825364451359) (lf 981896877409255500) (lf 69825364451359) (lf 69825364451359)) (node (lf 3506485) (lf 1130525565414785092) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221666949) (lf 3539321) (lf 12349145096) (lf 13221666949)) (node (lf 56628540203047) (lf 774702702684110872) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821735768226848774) (lf 8412670160794827784246) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500755017) (lf 1130496974085505032) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 3288473613) (lf 94567329153068) (lf 91269397528596) (lf 3288473613)) (node (lf 3288719399) (lf 963853890255241240) (lf 3288719399) (lf 3288719399)) (node (lf 7449731147) (lf 1008926169741606970) (lf 7449731147) (lf 7449731147)) (node (lf 8121147495) (lf 134702523662358) (lf 8121147495) (lf 8121147495))) (node (node (lf 819738705199775878) (lf 126453166161978) (lf 122056126218266) (lf 819738705199775878)) (node (lf 30239992635415) (lf 8265060173910305767468) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761367) (lf 1026926275271098432) (lf 1761367) (lf 1761367)) (node (lf 3260685) (lf 16443031590) (lf 3260685) (lf 3260685))) (node (node (lf 253975) (lf 1117009264881107028) (lf 111062083518506) (lf 253975)) (node (lf 106115557105825) (lf 7896125296833490157620) (lf 106115557105825) (lf 106115557105825)) (node (lf 193520556818512) (lf 8412679184486756958292) (lf 193520556818512) (lf 193520556818512)) (node (lf 3457347) (lf 16845979722) (lf 3457347) (lf 3457347)))) (node (node (node (lf 10268778629) (lf 810731504870522904) (lf 1071931485487693832) (lf 10268778629)) (node (lf 12416589991) (lf 8264952076524132401176) (lf 12416589991) (lf 12416589991)) (node (lf 13490487432) (lf 8486529194683838267446) (lf 13490487432) (lf 13490487432)) (node (lf 69826438324327) (lf 1103512759717183496) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14027071633) (lf 1116991671687872523) (lf 130851816718356) (lf 14027071633)) (node (lf 35737416622125) (lf 8043591158634331406380) (lf 35737416622125) (lf 35737416622125)) (node (lf 101553310987325458780586000) (lf 1117019159478976570) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 206716307161192) (lf 1130511268944838682) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 101715094462613) (lf 1026926274868150279) (lf 87967910117408) (lf 101715094462613)) (node (lf 12416639157) (lf 963864886713696300) (lf 12416639157) (lf 12416639157)) (node (lf 52232909840411) (lf 954873079279550536) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326231) (lf 1130525563669954602) (lf 3326231) (lf 3326231))) (node (node (lf 15100813465) (lf 117657073336406) (lf 111063023042630) (lf 15100813465)) (node (lf 13624713411) (lf 981883683269722164) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 981902374967394390) (lf 1859683) (lf 1859683)) (node (lf 3178833) (lf 134706147213416) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 7674539163777948139528) (lf 1204359)) (node (lf 15235113123) (lf 123154631475296) (lf 13154189380) (lf 15235113123)) (node (lf 125907840311491) (lf 1035927976698921014) (lf 125907840311491) (lf 125907840311491)) (node (lf 7047258149) (lf 1117012562409242714) (lf 7047258149) (lf 7047258149))) (node (node (lf 9887797121270128132100) (lf 1116976279532273688) (lf 7453250294686092181516) (lf 9887797121270128132100)) (node (lf 783720904639398026) (lf 1116976278525132824) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 981896882577490058) (lf 963880277192015930) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 974931) (lf 137998105378828) (lf 974931) (lf 974931))) (node (node (lf 46732801155093) (lf 1035927976698888203) (lf 101165136936982) (lf 46732801155093)) (node (lf 12953460881) (lf 963864884029112364) (lf 12953460881) (lf 12953460881)) (node (lf 5839167571) (lf 918839885556187200) (lf 5839167571) (lf 5839167571)) (node (lf 8523735135) (lf 16442982432) (lf 8523735135) (lf 8523735135))) (node (node (lf 85232590957989897410068490) (lf 1026930672914726923) (lf 8781415882289246978086) (lf 85232590957989897410068490)) (node (lf 3959775259) (lf 8412535051706494795828) (lf 3959775259) (lf 3959775259)) (node (lf 14832804045) (lf 109959619362888) (lf 14832804045) (lf 14832804045)) (node (lf 3309863) (lf 138002669437008) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483134469) (lf 3482023) (lf 8781397851398063046664) (lf 2483134469)) (node (lf 11611185285) (lf 126452293746699) (lf 122059750096976) (lf 11611185285)) (node (lf 8412670172895966150788) (lf 8265042165009354391606) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108203214782563847118798918) (lf 126452293779558) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1187975) (lf 981879286095626284) (lf 9396092940) (lf 1187975)) (node (lf 97318390292645) (lf 8412616101106624823320) (lf 97318390292645) (lf 97318390292645)) (node (lf 990906280989769924) (lf 1008922871206674490) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2056403) (lf 1130514567077117972) (lf 2056403) (lf 2056403))) (node (node (lf 7822230218758660702340) (lf 116557292929082) (lf 7453250302382673575962) (lf 7822230218758660702340)) (node (lf 1387137825643986964) (lf 864785693569187884) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 46734814781461) (lf 8265123235300205346880) (lf 46734814781461) (lf 46734814781461)) (node (lf 3350935) (lf 1130496976098770982) (lf 3350935) (lf 3350935))) (node (node (lf 846764701211852940) (lf 1035940071326973963) (lf 8781650069469870669862) (lf 846764701211852940)) (node (lf 3959873567) (lf 8265006135112823734324) (lf 3959873567) (lf 3959873567)) (node (lf 105785658223678075989245982) (lf 8486529206778466173004) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3359035) (lf 138002265882694) (lf 3359035) (lf 3359035)))) (node (node (node (lf 188423) (lf 3359103) (lf 909801896486158344) (lf 188423)) (node (lf 10847144912193109417990) (lf 8043555118842196099096) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729259987013) (lf 8043744286519220420662) (lf 57729259987013) (lf 57729259987013)) (node (lf 1621361843598295112) (lf 1103489669972656136) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 5435957257) (lf 864790088797028363) (lf 909828289731313684) (lf 5435957257)) (node (lf 7449468971) (lf 8412724187497681911832) (lf 7449468971) (lf 7449468971)) (node (lf 14027448523) (lf 1117012562409111610) (lf 14027448523) (lf 14027448523)) (node (lf 8523800663) (lf 1130517865746268182) (lf 8523800663) (lf 8523800663))) (node (node (lf 963870385950048390) (lf 9329000506) (lf 8191102054232423186464) (lf 963870385950048390)) (node (lf 101717107957911) (lf 9150503889449974857772) (lf 101717107957911) (lf 101717107957911)) (node (lf 12618104422856248672326) (lf 9150620994035402981440) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3211535) (lf 137999850209318) (lf 3211535) (lf 3211535))) (node (node (lf 35736342749209) (lf 116557561708628) (lf 909828291610361904) (lf 35736342749209)) (node (lf 869298094524989600) (lf 918833287144243252) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 123710025212113) (lf 8412724220483030745172) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162439) (lf 1130525566220091472) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13490135177) (lf 83571943882776) (lf 7453160222693544607756) (lf 13490135177)) (node (lf 11879620745) (lf 9150395792063801491480) (lf 11879620745) (lf 11879620745)) (node (lf 50033081294923) (lf 1035927976967716918) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826438291535) (lf 1130488178260787212) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1543675923) (lf 100064618299446) (lf 828750302432985110) (lf 1543675923)) (node (lf 1369121227842879504) (lf 9150395803058917769260) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 123709085573325) (lf 136347898544186) (lf 123709085573325) (lf 123709085573325)) (node (lf 140754200477940) (lf 1130517866014703642) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 88520954912905) (lf 1035933474257109003) (lf 122056528871456) (lf 88520954912905)) (node (lf 106115288719513) (lf 9150566939844758159404) (lf 106115288719513) (lf 106115288719513)) (node (lf 1558295504352788506) (lf 963880278534307912) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195163) (lf 138001058758704) (lf 3195163) (lf 3195163))) (node (node (lf 123708011454617) (lf 1035947767908483083) (lf 936859785516154954) (lf 123708011454617)) (node (lf 15235375299) (lf 1008905281033994292) (lf 15235375299) (lf 15235375299)) (node (lf 7181492323) (lf 1026938369899003990) (lf 7181492323) (lf 7181492323)) (node (lf 3342673) (lf 7453115184498247565320) (lf 3342673) (lf 3342673)))))))
set_option maxRecDepth 524288 in
private def p37888 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bdc9eb86ad0d7a4f645d08c37072a320c36a93dd27bf08a43158c78a7bb0cec9edc7b90faa215c37d53d98d5a1af41be862b0ce2355a9ebc6ad0d821af435a8c8506da0dcc139862b0ce238e29eac28305023bcc1558eec83c3038c05d81e109ed4f4e1be8389174139ee0b381651d52069c73d53d19de2199477e5269a4d239322dbc4c909ce138c27485b725ea03947ef8fd50aee3bfa2dbc1950b6e3c0a9e7c709172e2e045bb8b610aba12147df53cd8e124f2e38593c9a4ca1a729e3c6bd0d6a4f16326868aa787138c06753c1a6ce3cfc7b5825f0c723dea9dfc4e90b994ef61f88010a77713647a653b982124bb2755ceab02c63b3a99ed33d00c21d8c3ce80bb0cfe0982989c0bb26261e8a9d5c8590f414e569d593951d0d4ede0b3806ca76b1c2424e939f094600d404c53b390921e6a9d8ced31d62395c9d7c16502894eb606e80d71c8d4eae15b82ad1e514ea64248748a72701849c953a78cca3d429d2c05f01764d040a653a38e12155c2ae85d11eb51cc639887ab06054e8607280baa66718dc31d8fce9073037406b93332606391a39bc79b0e6e20e4341539f8e12024c24e8e93096a3f0a9cec0e101ba393a9cdc33b27334b6c37c5347807a025c9a38752a72f1e8c9a3d34705fd4e561558e8282ff01240bf5393806e01b29c8cf51271f18ec7df5349a692026a9c6c85b0ea54e2e1a992f8a7133bbc31d8ef8a70f3d3431a8f5ea70b0224030820b26c24e0e14c93818f324dfe42d87a2a6fb01849b0537b839602ec04c93798eba21643a8537780a602b29bac0670e1e1c349ba808102f205d40e153758e1e1c340238049038d4c0e26f9302a673135c26d8fbe8e7f1fa405d873f0ecd1cf63cb879f0e621cf43a287e726714dce3b080baa6e302ec3ae87610e621cdc3a287e326734ce4038536f817611543b0936d90921f8a9b5c5cd0ad14da63cf881f0fcd1ec63d882fea6cf01840318f4ca6cb13942e8536384060a9a9b0c20b04b54c0e046870926054d7e1f8855d08b14d7601582a6a6b7069c78753598c6e3e4a9abc4db1f094bde04792f6a6ab1c2c34d535381761d7439887ab05fd4d46081933ea69f01b40018144a69b039426892f4a697025c17d93498ea64d1e42d87aca68b4d0405d533fa67e02ea9a1c8490ee14d063b888490ec14cfe3b1933da50205123d8c73d0f614cee932869aa673001c22a53378cca3b7299ac08701123bc2999c0e501ba39aa998cf2f05563d9a997c8590ed94cb602f803901b6059c979c06d01764bcc3a2532b90761e0a994c70b0d2d4c9e10c82a6a64b4c6c3c45307a60e1e5a991c8590f2d4c8642d877ea63f0b4498ec213054d49c62518709096e12d47e98fbd1fca018c26683ed08ba4c647fa84e50b9a17442e9855724e14c6e42c87dea633133403181d501761d743b087310e6e1fdc3f184f70b4e114a98bc0bb262b1dfc989c85b0ebd4c46398874500d94c3e0838156a61b0964985c77310761e72984c14500da1db4983c8590e891da642d8768a60b0c6c1f45303896a127293fc09324fd4c060d38ea0a5ff1dd4105825925fb1cf43cf52fb8f3e02ec39e8764a5ef1c2497b52f98416096297bc10b03454bd617d80bb0f564bce42c875ca5e313647e95259a4b21bda977c4ed097d4bb638492eb811e068a974c69725cf1a74271868aa5cb1b3c211859f0a994aae95587bea5370e9c2d1929a90bf150c40286fb0e831d0442a47438e86217a971c31b0e561a72970c15306dd4b7e36b86570ded4b7619e92db909a1ed642e87b4a5b3213437d52cf8da24b3a96bc517019d4a9e95385d6901320243a1c74310961bea96ac7310fee13e2969c6e10896157a968c4ed0d354b3e196834aa59b03342e752cb8e464b26375929ea58f1d0441485d8a58b1bac365872707021c0a961c6cb0e461c02960c6cb0e461bfa95fc6a706794af636a86faa577085401852b98d9e045c2a752b78bb2147c41392b59006150a959c5210af51eee43087baa563175c400885d10494abe367852b0b4204cc2a752ad90be4aae43087b2a553168438e52a789da1a52952c32306794a8e37492a18e4e1b2c1ca870290072144401477b8e821dea94fc6cb0dfd0c7e4308808861f0c7c18780cea53b087c17782a0a53707e405181c4a533050c2b0525d8d7a1abc92e5297874e1c7294ac6b70d5e1c9437f52938bae4a464278851104d4a3e3668628a51b147c2a042c5802e00b421c429f84260b1414f528b8da20e241d18348a51341bc23190608e0f1c943834001800a000416b825b250f0bfc3cb928590b21eaa0bfc06501de05fc04052838fca4a0641d8772842f031c0658030842b085410b86c8a4ff1394250527d8d2a1a7417584e9019d49ee2cd84c2a4f31c9c38347058dce1c1227dc4cb09f549de2ba926524d1206642c8818a4eb166c26352738d961c1a938c45309ee49be3ef926d90b21fda2b8c5710d7215aa935c5e90bce1c72934ce670aee39c2933c6d1048a18ba24cc09307ee1262932c5e324c713842e6526180ca03cc2378080893312c426f8498a4bf168c1d6871ca4bb0e9c92dc5a30e3920be42e882e8a2b166c38e45038a06145406752599096495e430885ea4ab1b6437d52538d721ac439283870e05494636d86faa49f14bc2988030a49b0864176826ea497169c924c5230af1) (ReplayFast.packedGroup 6 0x248e16c870907820f1438f89251e064d349328efe8f7f04641858ef305b20a4c36086b506a6099c777836b00c20df41bb838312460a441778f070f7e3bac0e783d101c2260c97a84db1df11efe7838ef305b21c2452687bf1aca0f1438f8f0324ca3bfc4c1934c949b3c1c384870b19fa1c7c99d8f028f7f1c3435686bf0766302c577832507421efc43087b3067a045c524c11f0a9e37b24adcb29172e0ecc59f492380c23bc499a850384164e0c97c411986160a4c28181191ddd140e241870f0e164c9c2db850316522e5c1d98b3f06fa0f82281c70f0a0516de387811d0a070b241398ef484a33ca464c411da5162ca208cc2930616120c387870b04a204641e783e107ca0df41ca83930239120e3878091011a0b34466411d80c20c2c77982d905261c2408e8483124632144928c6b27c61e5c42c87ab05f6034407280cf1dfe16dc9328f070e3e3c0a241c11d06163bcc16c82930e1e0f041ac8b971492390c765815700560a9c77882c9270a090478286531c7104761858ef305b20a4c3878b2912b6308467d83591d96055c01582a71de20b249c282411e0a194c67741199dde01841858ef305b20a4c387870927be3bac2818cfd19ba2ca44af895d19320edc61093e31dea1e7c3cd83770706207c4248bb1153a1cec3d2829b1de20a9c017820304260b440d980ab1d4e127c65a811d02323bf424180108a074f7c77593d700ce3bbc1858ef305261b0435a8f2906d60e0c52680d101ba039406b82011c9a3bfc73f9375011a140a526cf2906a60b649f283b3149a4a1c9f1c06127c54f96030898505f61ebc424879b27c74be412c93631de14f7e777806106163bcc16c8293039e0f440708c991306359417d92f507821ebc26488490f36097c9e3867f1e0d4f5e77786c10d6a3b2c1b9835927a73ca461052e984e60b22185c29306260c2c5cb83b306362cfa794d2e9075e3ca2974cc85076630da945cb9707822c52794c3c11ac90c2e1898b2885270c2c1498cfd0d5a1b0435e92e91dea09f4776862b19de08a45d8928b06ee3ca2974ccfd0d821ad497b93d306da4ba29e9d2f719fa1b0435a827706e64ba661083b706363262185c29319fa1ab436086bd0d6a0c2c97b93d325d24f5c64c83b718420dcc1bb827317623cac315822919dd4f5e154832b1eca4bdc76a93d30e1e1c2c1be83e518424fa41ac82731e854ba69e982a906561c3c38592e919320df41ca838907ca308467d8bb10646069c9ca822327c54f5696d833aa5d34bdc67e86c10d6a1c2c1db8c2106e609ac13392e8a7a74bdc67e870f0d821ad438583e106da3ca664c8c83876e3082185cef51de60a4c4af8cfd05521c2479480c1019a0c2c77682ab056e3bc473f82a505de006478380ad0e3e3c0c2e6870b0a1a1a6a185c2931de6257c15482730502393406e830b1dde3bcc16c895d12b233f46418ef09e530b64149895d12be256467e82a905463bc415593d51dda393413980dd1dde320e105829d0f4a1e8c424885b0f361eb497c83b706050fbe192833a8657023c1f7430b84260a92149c2a90e1e1c2c149830b06a60c9c1e083af149a29246b2832b1de20a94151802b04320b9c77783e106b20e4c0ab8eca8657293415486c127ca4a2c605832b07df0a941cec02b25d90cae35686bd19063ca2185c29327ce1efc43087b305521c3c36086b50e160cac9eb83b307de0e7404792f706da30dc1f0830b05463d9a1cec2a91de20e7404893d2a7af0a4c1548a4d27ae4bdc778839d27a7080c15243ef8d5a1af41f7837d06ee2f1419d82230c564fba1f7c6ad0d7a30dc9e9833b04464f7a195c2930d821ad419583eea7cf1b0435a829307420cac19383ef864a0e7497b93d707660fbc9f3827327a60dcc61b53e7a5ee023c38786ad0e121b0435a836d17420d2c08481a287df1b0435a83ef27a64a2c1b68ba087df1c3c35686c1178a30dc1bb8348873b0aa4384870b1de2024415282a3003200bc10982190182033416982e705de12847768eef1de63c1c77e82b700c2096404584d71cfe1e7c056881f09461fbc24683ef1dee12ec34d429385260e749f593e707664fc477a93d504e609f47268eef1de6017406e8731a5f21cc43cb53f19dda3bd435686bd0c564fbc61b8c7904524f4a9f7c37d06ee2f141148d56a7cf1ab435e8c8527de3bb49f8837727cd4fc638786ad0d821af41a493e6a7df3bd452682a90e1609f41be83831de6359415683d11cfe3bac07480510d3a02b42868200a7d70e74154870f0d5a1af4385835307820ebc5268a491aca4fac77a827304fa0e241c98eef1de60f946058aef06b20ab47658e7f02ae03a402881b3005602b4753824f023e18a42178deca7d71ab436086bd1dda4a2c9f3cc0b190708a43158e38873b0e7464183c1075e35949f293eb27cd4fb618d83e4a7d70e4c57786c12516302c97b808f0d5a1c2435e81a302124fa43158e3904523aac78453e985220f640d393951d120ac479553e78e1e1c2c1f181a71d160ac479753e58e1e1c2c9f08223072a0e247218c0b27c70cec9ecc7b90faa215c9284c83a5ee0e7436086b527ae0ecc9ec822327c609cc1b98c3727a60e54641833b0daa4f6a9f1d2f70e1e1b0435a870b27c54f6697b870f0d821ad438593d927c70db461b93e186360f829ecc6c127b20ddc9458c36a7b3)) (q (ReplayFast.packedGroup 6 0x3e1ca5280cf294f023474a82cd055a22b2a52cf871ede1c3c38580f701da3c6c1f294a39d2a0b34a21c2ad2885527e3848093293a1272a4cc70f01220a8c15380cf04265262128c067032a1c34384937b05ba527c04984e7093a128406783f704a2131aa50c4cf01be017423284fd0b4e115aa4fc0870aee3f5406f81d500ba133c05d876110921f8c3af885b0efe1d7442c874500ce3efc232819901fa0034001948d88a601bca27c55702c205629bdc57703aa021c0cb94971ed652349bd41979faa133ca458fbe832b06540cb944f293e03249de549f873e4ef47bb8021003a0a9aa4dc023019d523e25083f7098e008c067825181d60942a27c5770e120e7ca478021003a008c06480cb054e513a9dec0870e1e0e7c7bb809104320bbc1519497054e3d6c7ec820304260b8479c8039277a3f7c271949aa77b017406f84cb01761d7c42d8733277a3f2aa4ec511019d523e2bb839f291e3daca4b8fbea937033c348949981da0b42a4bc09105de0a9c017870909ce1282a4ac68b0c624beaa47c39f0aee0654043805d0e1213649bd948d09da03dc27194911ede51fc049849d01a600d406784a301320b4c9bc548d89b215dc043870d0e12522c04984e7093a1284251802f07d60fdc263948f01d24c6406782ef1ee1522e02e8f6f1faa024410c82ef01be522a9bdc4d90aee021c02e8709291a13b427194911ede3c34a3f8093093a036c01a84a326f6524e16c947aa923138c35e86b50122086417793c4a91b13642bb80870e1a1c24a46809309ce127425084a3005e0fac1fb84c7012a523c98c947f05de0a9a98cc08701be119498c548f85a60b6406782a701d63d92a46c05d1e363dbc7ea80db01220864177948b854e11947a8821305c23cd4a35c0bb007251aaa44cf850d223f0aa43cff50aba3ba2a42c6bf0d6a15cc3848ed31eee3df42ae871f1bed520e74d93031fbd520675093031fc951fe7bb8e871ee215dc9818f6ea8fb0e7c2ae8ccaa8f73d943488f70a8f30e7c0cf47678ece02eaa3bc39f289b1994a25944ca8eb3b942bb8edca8e70b749f48f6aa8e3212439a4c6ba66a1c24a388ce1033e040c6355471a7f20e7c7698f770e3e15742df546f8e161a52a36c0bb28d71d7442c874500e151a6251849ca8cf11940b2806ea8cb128c27b546382ca051aa30c05d02ce051aa2fc05d006601c2a2ec0fd0331516e08c93d11e0d12463328490a8b30ebc0f5540d85ba5032a2bc0bb0eba21643a2805d28ab00ec2308070a8a71c3c38681c4a8a31c243fd87ff10921f343f1876708aa02ec1f583f105ba513e2508f6ea89b0a6c339848ca8970b741cf800d001e067c244829ca893119c9b8c05d26e1511e2ae93a4a6734ce47e984d31fb951163ae80baa8870f441cf8b18a8834cd4778943f84164beaa1ec46509f950ee1cf8cd6a8730b941708f62a86f1c247b7871f0aee387297dd2fb04b550d633b8c20a8671af435a865119e950c626d8f16a80b501405d484390ba210c354542f86260a8aa16c21305a11f4604b87d10f3d50ae105839f05520a5aa03c709280e0ebc1db8ce0a8531c24a13cc2f1a9250961e08c90a8471e340f5541b80ba506aa10c39f0795507e154941880eb017403a541d8aae174c2e5541b807201b2a0cc035012d505e0b380db05ae4c22a0acf7d057e3cf2a09c0971d09279e38686b50e161afc044808501163c347438f6f1ed64c0c2ae85730be23dc42ea89e6a623017498854118cca3f62a07c035006e3a140d68eaea81b0b947be540ba7d23dac7c28f1705ba502606e830387a20c0a9a7c5d509f94c2602e934f103e1e7c12c800b000a4c229a7c05d0e9a1dd49a752f189ba4bc2a03c70918da0ecc60c54058ec61f2641d87c8a6234c443ae540386b23b52a00c10303a202241cf835903324f949a18780a7ff1d9414b93fd903e1ea298ec09126394fee175868aa7f34fe478342bf84260afa9fcc39f1ef94fd60e9808727e94fde1738f3e8587023416182a2a7eb0f2c0cc87cb103e1e129bcd37901754fce42d93f18ebe02ea9f7c39f262b02ec98a8198a7d70bac34a53e981220862176c2ed07a50afe04882bf05494f9e9d48754a7cb040c0a253df873e0a5a9ebc5230b4e15ea9c1c5a71c514d360448296a64f4bb408481c8a5d31c3c16882cf25170b9c15347c190ba1f02943c83b0f4d1d6e3e6875aa50b0a64794c0971d4f1ea43e8c81f0eb10bb640087d08433086417682a69907207c39d4c6b9dca1c7c7744a4d808e072242fc52110bd1d063a0880494934a442ec49258daa1be2408c85d1021213e9a187a49003214442747bf8eca02ea241c80f1056219a185c85d10010a4e0b1833c823b0c9419e411985260c2c08e811884a31c2c06780ed0d39047697b84830e1e1c2438587bf124a047412883e50346069c01582cd054e260e1778696924b120c38786c10d6a0dcc1b68267264e09cc1be82c912b51efe241870f0d821ad41e7895b0b6e0dcc1b68267264e4ba208cc7bf023216de1e78f29190633f208cc2930f7e04741858ef305b21c3c385825107c2046477893350b6e0b2477782810416393414c80dd12471e8494282fa82331c2c387830b0f7e09441f283e107260e2408c80c91de60a4c38686ad0d7e0bb41778eef1e0e0184526892318162bbc64283591d96055c0838a491d4d) (q (ReplayFast.packedGroup 6 0x1a147c792d11fbe4c0c26f93551d351a167db8ff51f96136c16f805d01761d7442c87450ec221243f1879b12a60ba434249539fea0b7c7e584db00ba1af435a8f5b0ca2082c31d826112a6115422b835306b2001c2ab8ee500de52ce0b0815ca6e3065404e8ff5276a3f2c26d8093010e3ddc10c8f5b05c618eca5981d326e152ce04e8f77276a0374a5b82e71f1d4dc67db93711f953ede3848fcb08c211947db84991fbd4ed60ca809d1fea1af435a8fd9276a03740698f8f1d360b0c7bb8665073e3f2c3238ff30c6a33d2a58cf5b1fea1af435a8fcb29571944a3bc63b19e90b0e17382c2a76b02747ec8195013a3fd426b808700ba074c17280bb0ebe216c3bf87a30fd64ed49f494771eed507e14e800b03314ed60ca809d1fea135c04381d300ba0b9405d875f10b61e8c7ad93b51eee19941cf820b05394ed604e81951fea135c04381d300ba0b9405d93b51f1e0244172935305520a9410982b91e714ed6048875d10b21d4404e808705ce0b0c151941f1d354d5615693b4813b0654a589355013951a6232809300ba1c24a3454a781761d7442c87f70ec221243f180930e12119427e84f90b4e128c22983eb093d4d569aa82e92651526e31a8fe2a6ab1a14a4d9354a5a31c2c9685469a952115c1f585a728cb519424f53b5a8d252e2342c70b1ed21a5204ec09d032a1a14148830d05e53da6049870927691a160ca94b1013a0754043839f0d0a1c2ca4d8f690d35526e26f94a69ed31c7c384896701261c347b4849d0942033ca53945587ee03ac2634f698e16137c34a46858d0a034c06f94808d0b3d8c10582dd0d6a1c2435e865101264bc402e80bb0eba1d7c3b0885910b621243a287f70f461f8c14b86851f2a4c6415683f71d4212dc24f46858e123f4c04992f11ed21a147f293b589be03e4a4d84a08d0b017423286849ed333e479ec6391ff11a1604987090b6616a422984f707d6128c24f409da962024c0ca92f103aa021c02e87090d0a033416984a107ee02749f482e91ed63da47b2803b08c20374a36409da962024c3848685019a128401782d31e7a0b9c152809d01ba037ca5693031f11027615481950e1252c404984a107ee4bc40ea808700ba02ec3ae88590e8a4c6438f935509da4c0c043805d01761d7442c875101261c2424e84a3013a4ed4742863b29554c6602e8fd328aa3ef279ed4b101261c2434280cd09420fac24e84a305a606547b58f7d263252cc069947e8d0b52c40ca94b71e7a4fa47b593e925e2021c0ea805d281a02ec3b2881f107a3df438f86850c6a3deaa5bc09301a2037406980df28fe0a9c01080cf09be3e241618e969e7b0654a1c87092962024c97881d5010e017438580bb0eba21643a88f3d29660a8c15382a9005e128424f84df09461a6c16194b7297300d404d54b79d2e3a147498465296b18ec9b854b38e3e0654978808703aa50e402e80bb0eca207c41e8f6b1e7e18ec3424f3d8126021c3848f7d05460a9c154802f0426127c79e84a324e200e404d8ea0a96315dc7eb54ab81761d9440f883d0d094dde3b2881f107a3f7416f92f10e3e3efc7ee86850c6a3f6a937cfdd0d7a1ad4328939119f1065ea558296832b021c02e8709032a065c9bb809309ce1274a4b84a11f96128c7bb83eb07ee3edc01d846124de3f7c9818e9b01a6529416982eb05e23e3c7ad82ad04160a5c03893a90f49529604984e70e125292937c08700ba037c266926f05a6074ca36526f899a037c345863109f249bca545377832e021c02e8fd926ee0b4c17582f105de3e3c7ad8f7701ba082c0e98fcb09a64bec31c8ff2a6ef4ddc27181971fb2021c3488f8f26f63fcc7bb81d305aa1a2c3188fcb28af03742699448a6ef065c7ec808700ba3f7c06f84cb26ee0b4c17582ef1f1e3ddc0e982af26a54dde0cb8fdf26ee515c7bb81d3032e52bc7ec546b899601741f8946aa95f1a2c31884cb01be021c02e82dd01761d7c3b0885b10921dfc3d187e328963f2ca54c05d28d7119422a54578e16024415182a70042033c18c869ca6ef065c7ec8fdf032e3f2c23280c3018e132c06f8195010e01740e982511eee0b7405d875d0ebe216442d87f70f4613e42518485094a129c14d8fb71d360aa49bb425180ba08641538f5b04260b84a358f38832f065c12880cd018a15dc0ea8195010e1c24a2b849d0962143428594a91f763ebc2358fce9f77119c2308fbaa95b03740698e88a8af0bc417582d31f0e3d447ed8fbf01ba136431c9448832f094417882eb05a60334062857703aa0654043805d0e12065ca56849d0942128c1f583f7295e3e247e18fb101ba1364a2b54af83aa021c02e80df099e4c6405d8faf0eba11a496a54ad80ba3f547c38f5101be133c10580bb0eba1d7c42c885b0f561e8c17f94ab8cda0a72a53c709294d52a665585a91945523e385869c84a315dc0ca870904a213b4271868b0d2218c49bd948f2932529e04994a58942008ca4f549989c61a449bd94a52932033c03493c6a9333e1c38794a6a91f07540438f6b28fe51ec7bd84d901a60b64a24537b81220a9c010949884a31c3438482510126139ca47849c84a3065c16e82510aee07540ca808700ba51d47ea810301be133c98a41978aee07540438709032e4dec04984e700461282128c577032a1c3c033825109c61a44a4c949f1ede) (ReplayFast.packedGroup 6 0x12747aa84b70c763eec2398ca6a89b01a417480ce816b027427280b49d031c2474b92651d014e7e38486bd0d6a4b44328847f24ca3c6c7928f0b0cca51da23fcfd51fca199423f53498e123c3c9328f88a4e31c247a492651e1a0b0c7404f499d2e0b0c7b84ea19efa0b0c75040b5832e037c06980dd016a027402e84e11f7a3f547c48e9707e20b0c7b884fb10b61f847a4949b08a93d2606f8f3388ce3f8a27dc77f0f461fac9a4447f8d7a1ad4a558f54832f027438787091e660a4416e839f08fe024c272849d0b9a13ec938819729763e143d0939f289a525404a82ad1fa619ec1668b2c8f431c2c276869c832f024c384809d09ca12841fb8faf010e064c387870d1e9a065c9cf8fc3012a3d220cbc20b0076017423480710e8a21643d08196a98319b414b527189f61c2404e847f09ca173479982dd0e16136c26692711f620bc4a5d94a50d393ec6049870909ca12841fb83eb005a008c2e6849d0a1a0b74043805d1eaa3ec4105803b08c201c43a288590e5e1e5c00892f90202040c1a98ec11dbe055c0bb8f9ea4e3024c384809d09ca127404381930e1e1c349388f491fc952ee049870909420fdc011849d05d23da406780eb24e913ee23f80930e12027427284a107ee0fac2e885571e660b7404381d300ba02ec3b088490fc63f1c02e8fbb08a511fe7eb809d1e6613ec7db8709099217341cf84d7099611fc2438cb5289a14347f2544da9120bd4a2654958e1e1c243858fc31f0a499478b83e507a23262a26c70b2817143434e4fb789a63f5a27dcf3305ba074c043805d01761d7c42d877f0f461faca268fb71e660b7404381d300ba02ec3ae88590fee1eac04e945f1fde4f3427d8fbea79b1c242e685d31f9e4f34a054fcf85ea522427e846d1f9d13ee384809d28be17342e98f3305ba021c0e9805d01761d84424879b0ebe216c3d1875d10b21fdc1cf870f0e163d64105829d090a3f4ca4a84fb1f86499428683e51972322c1db92f8a92b0baca4a419583a6021c0ca5495a8be3f4c02e9494a8bf13a47e94fb79e660b7404381d300ba02ec3af885b0fd61e8c3bf8fb7289b4d247eb543f80ba50f60038070a76b4e44a1f5349873e0b740e9808728993ede799839f0e163edc9a493b51fba0bc4a4c869ca76b4ed41788feea6933ccc16e808703a6017405d876110921e6c9a48f5126c218e47ed53499e660b7404381d300ba02ec3b088490fc61d7c42d87a30efe1d7442c87f7073e0274384944b26923ef42e8855708a6119c7f64fb79e660b7404381d300ba02ec3ae88590fee0e7c04e87091f6e0ba49da8fdd09d252642e68fd50ba650f29dacf3305ba021c0e9805d01761d8442487e30ebe216c3d1877f0eba21643fb8745073e0274384944b2632119427b845309461214253855728be257c14d85d10552030c27480ad1d413ede04e86bd0d6a4ed47ee84e91f6d4ed679982dd010e074c02e80bb0ec221243f1875f10b61e8c3bf875d10b21fdc1cf809d28964d2498c82eb1fdd4d2602e870908ca13dc22984850aae0a742e8820b09d23d8a98cc05d0e123ef42e8855708b218c43458fee9f7b13842748fe489ef0174384846508a6507427b4f3383a602740438709276a024c272849d0942128c01783f71e6652cca4b82a7054a0b9c1548fbd1fa63e147d784d100764e7c9a494c09f7b136c2668fbd29024c6401d93e7013552ce38481930e1e1c347b584cd1ee2504e9818f49a4ca0712799c70909ca17442ab809309420fdc1f58023005e01747ba8219292e0a9ca1c82e701761d743b0885910921d143f193191e923ccc7a64f4980ba114c22c84610c763d229dac09d276a4ce4a099419a7d23dd2a09d4bb05ca074c04e94bf282650640e980871eb20b9402e80bb29660324799c0910ec221243cd875d10b21eac3a282e500ba3e14a6082a9054a00ac101821304b23ccc1a9835928363b6c0b08156a9830b9417f54b381220a8c154875d10b21eac17282ff1f09506604882e5010e074c02e80bb0ec221243cd87e30eba21643a294191ea24e4412d825f0406003c002835306b20a9c22c806d1dba03242ab94b2a833021c7ac83f10122017405d876110921f8c384863b08b2155c2e880cd054e080c97d54138122021c02e80bb05ce0afc16182a3054e0aa410194130eba21643a880871e663a4c01c8096a827021c02e80bb0eba21643a894190072504c342c05d0d0950663ae88590ea2021ca0c8e82a97f0b9404381d300ba02ec3b088490fc63dbc79f8f6b00ba1c241f8863b08b251ac2ab8f71297b13842e854bb813a4ed47f754938ec221243cd875d10b21d147be809104323d8ca1c805d282a0b9c102941b054e09640b0802100560d4c1ac81571dd14ed60e9808700ba1c2427485cd0ba652ec9f48f6b29164ed47bd87df0fc6119c42c88490fee1d8427e9493017552ee274935526f63dd2a5bc3592611522ea418fbf1ed6132ca488fc2a907134c2668f6f29223f529e2c2d905c23d0a9bdc70b05de4dec34e53b58e1213a42e8855700ba4dc41f884590c621a2c1778f74a6e33dbca48948aa6ab13a4968c6bd0d6a3ede17593c4832b040c1ac93a4813b065404e93b505be4dc24a9c20b0d0b18ec97d42df8d0a021c0e9839f05bd1a1606980df29050b7e7fa82df0e123f2c26d809300ba02ec3ae88590ea2)))) (q (q (ReplayFast.packedGroup 6 0x1746d780bb05ba001c9f493631ecd36be9b1846509d2001c9f4875d10b21fdc27e8fa509ce11947b3809d0e1236bc1cf85ab19c14d8e13b80069eb30b747864e1b8ec221243f1875f10b61dfca6294a88fd30b6c97c4007800e02743f484c91c364b447ac8fc78e12064c387870d2672504c7e14f598e1213242e6809d0326136c99c8fe5012612747b484990a120b9c7dd93f91941386e2648e1b25e23fd426d94c69c37132496847e98fd2001c70d81d3010e0174968943901761d8442487e31fde4e7c7e34e1b813a1c2435e86b5018e033427084e909ca3ef47408f551faa194431d8e1b19b6387433283b3297e350c18b82a28fd3001c04e87090fd24b447ac8f5b1eaa3d8c38f80f919c2282c50680cf073e4fda7acc1d3010e01743f492d128723d6405d475b9fbe3ddc07c875a9eb350e404e87090d7a1ad432894c71eb218ec4fe8cdb1c3a0e7c38f94b91eed3d663af885b0f460274043870929260e7c10594c119b91fa600387e928723ebc35e86b50ca23d640e9808700ba02ec3b088490f360334063809d0e124ddc31d8cdb1c3a0e7c1e0871f1eee4d8c130537783a6021c02e80bb013a1c247fa8fe52926137c9bb8f33873e198c66e47e983a6001c043805d09ce138c7ea8f551f860fc417080bb0ec221243f184f71e66115227bc6391fc509463f0885b0fd5001e00384c9099a13449688fd2800f094400392d1287213da3adc09105ce033a27bc7090ba2155c968808703a6017405d876110921f8c2278fc6891f024c24e444f80ba11943ad400783a6094404e808700ba13a4272943901761d743af876110b2216c42487f70fd61f8c0038f4d1ea23d8c1f893bd09ed001e04381d300ba02ec3af885b0fd61e8c3ae88590ea2139406680c7013a50fc232945f1f7e113c247848b0cca001c3f4543f810e074c02e80bb0ebe216c3f587a30eba21643a286b509d21af432884e501960274a278fbf089e50fc245544f810e074c02e80bb0ec221243f1875f10b61dfc3ae88590e8a027438494b5073e067c66d80fd001a000c081863b08a601bca278ee8a96b021c0e9805d017652d4a494c6b899e3f2a128cc6b04a2027496894c6a99303d406754c78e123f2c7e9871f19c2282c1cf8f6b29730b9ca32546f80ba02ec3ae88590e8a01c400292faa8cb0244151943b8632033a635c25100ba0274635942f89da51baa15c39f03393ebe06680c7013a1c247e58fd30e3e33841cf942f1ed531ae0e984c9019a031c04384e71f7e3d3417080bb0eba1d7c42c885b0ea21dfc3d187eb089e122c003944b0fd33dac16182a31d260aa404d444f85c2030c0638087094612942538faf1d260b0c0298f6b285602b2128c25125a250e423284cd013a021c0c9805d0e121b0435a81d301761d7c3b0876310b6212441d877f0fc620743ad85570fd203d422780930942008c01680cf05ce31ac0af815902f60daa227c76110921f8c3af885b0fd61ad435e8651099a0274043844f29523fbc9c8863b09164ef624884a726e33cfc1618e84889f1c241f8844f1fb23f7438f8e1c8fd34b443b088490fc61d7c42d877f0eba21643fb81d31a06119426687e9295218ec7ad934f1e15340e276870b0e1a17c404e87091fea3c94a4985d528751fa604e80871a051d6e229845707d60fc4a4a93911fb9094623284cd09da021c02e81d30eb650e427580bb0eba1d7c3b0885910b621243a287f70efe1f8c9b8855704a24ef43f4816102e601bc003803729523b2431d8eae8fd3032c063870902b21fa401685d328c94ef6065809d03261c3c38686c10d6a531c0af815906d605dc0e14251810e074c02e80bb0ec620ec40e875f10b61dfc06680c7013a064c635948704a20a9c2ae82030d0a3b429b8c76110921f8c3af885b0efe074c23284cd013a021c02e84531a0700340cd475b83a61334043805d0eb602ec1708f588eb71d6c2ab8d0309ce074c0658465099a13b404e805d00d61c243ae875f0ec2216442d88490e8a1fdc3bf87e3298a52a427e8ee70ba61fa40b0806f08f2000c6508d890b564ef23f4c0c301961b0435a815d04020f641b5475b89ce074c06680c708ca1334043805d1b5e02ec16e82e126e23cfc1f882c30546114c74282a90fd2129c3ad94b89b5f01743af876110b621243bf87e3298a114a681c4e703a61334276809d010e017438687090e1617c468180bb05ba0b849b88f5b1e7e3c2c16185d509863a142538dae9a07139c0658465099a13b404e805d00d61c2436086b50ebe1d8442d88490efe1f8ca6284532952155c77394c702be056423c836b06fe32846c483b31a053b9e77386391eb615747684ee79fe6157477354c783a6021c07e819aa98b074c04e8087001a0fc40cf839f26e1530e067808d038952ae05d9341028d526e1f583f1292a3f52a1ec0bb0eba1d8442c88490e8a1f8ca1e84528ff30bc4266868b0c621fe29cfd39f07d60fc47eb94958e12520604984a0a73f136c38485d10aae017422c863b1eb11fe622b87df10b21fdc27e41978e1a025425384c3196a32e433b8cb2816b00d41f884a701321d543a9884910b61f8c3fc84f6813b0274384819701b6037c05a8fc324ca3c5a740c4e11f8502d604e819701b6034c06f8e81011a03749a49271073e034403587090d7a1ad405a944d25a24e7ca4086512606) (ReplayFast.packedGroup 6 0x3be43ad8f6a9c3b001c3848eef0eb63cfa4a2c0070e123bf47b7875ba6ba068a39fc0070232121405c470183ae076c77292f71e0502e6045846500ba027605d92d50eb9003602e808b0e7e51aa003c00701be037406d809d01721d6c3809349001a3e3a380c09d000e037406980df0172251470e82e91ed21d6c0688709073e33744a4944d09c21c046d794108e03027405c8e1d0e121ab435e86b50e1609c413b862b1ff2191c3808cd919b6194c66f4e1d8e1202743ad839f0172338466e86bd0d6a194466d86771b0b3d8c79e8fd298d73cf47b1475b813a001c06e80df0172036c384875b295a4d247ca8f65011a3e3c10c871f1e8631ac9ac8e1c98d7001c06e875b017252b40468f6504321af435a86488eb7027400380dd01a6037c05c894501b61af435a8ea124e21d6c03493e905d23ddc7b48f331d023dec3238635286d1d6e00380d326e2036c06f927101723a8404e8c6b0eb6531a4fec30d019d1d6e38486bd0d6a18ec32889fd1c3a1c7c3ad4c6b813a001c06e80d301be02e44a287090d7a1ad43288faf0c763874635871f08ce3fca635c7090a0a36124a2c7090d7a1ad47c48fe51e920e7c6d78cdd19c23f7c33286771faa336c2728c6b0ca102e600380dd01721a447c647eba6421f8205cc00701be034c06e80d1013a1c247c48e971e920bac1cf808d128a033c05c82771f3d02e63f587090d7a1ad47aa84f70c9a336a003d319000e027438787090e163f1c05c92f126ae4f341cf8cdd19c219ec7fa926507ca3c94240c3d1192102e67e393191fc602e403482f10992529404e8709073e526466e89490902033c2888cac81733d647f193bd1f8e001c04e870f0e121c2c1cf80b924ca0f9464883d11e2d02e67f48fc7073e02743848ce1263216b466b93bb000e1c3c38580b9280e06760fe83e48173027405b80b9010e01741a992f90f3e207c3c2819c9eb33f8c9de8fc7263213642698f59000e02741cf94291f623edaa14c2910e1e1c247ec9303059a3a6ca09c2ad16414ef698c8f59000e3e249de82f1291252942698f86a77b001c7e393bd1f09501ea039428a77b4c647ac800709a613647c38fb11f1d3f1e98c8f59277a4bc47f784db1f8e3f2a9fcc3d128514fde1c1836aa79b4c649788f591fca3f7c26d8fc6a6af4d5c7ca53bda632001c9bb8f6b09b2520ca598f76a6ef13249bd473180ba1cc298cd3bd1eb2074c043805d26ee4c6416c80bb0ebe216c3bf93cd013a021ca1553cd85e24fa47b884e30d1618c47b594491ef54e9e9d38f62a6334c649dec00726514e7e043819ca633074c98c82dd013a021c02e80bb0ebe216c3bf942aa6334c64a488f74a6334ddc7ac8f551ee20b8404882ef054e0a8c0e9820305524c629bbc0071f194d3e1cf835918314c66043805d01761d84424879b013a4bd412c8353280d3f8e003948e9f9f1c7c31d8e1c9eb3001c3d04a019f1e157476a400d9b5e3e52003c09d0e120bd4003806905d2003426482df1eb252249788fef09ae31ac07c80cf141a19ec5004f5985be132417484d309b231ac7b48691267131ae3848fdf1faa52ec2e642df89921c2426684cb18d61734a5d8fbe801b074c16f800d000e0ba49f4806905ea027474094891eb23ccc3848fce9e671c247be8f710e3e03e450680ce9d033a047b58d031f9636be384839f0e3e3382681cfd30fd7138c7e142df801a001c17493e9013a021c02e87091a063ccca0680bb0ebe1d8442d88490fd61f8c6d782df0b9a52eca0c8fd707e2124498c4daf810e017400393e905d200346818f33281a02ec034809d0e1236bc7e7c39f19c2252438f80cf01f23f92799c2f500ba1a2c348947b0c62526c7f182dd08ce4dba681c00d000e4fa4043805d1a06386ca0680bb0ebe216c3f5800d1c36001c9f4809d010e506416f84e109ca3ef42488fd49c3713a42718fde9a07003400393e9013a340ca06808700ba02ec3af885b0f461dfc04e87091b5e0e7c66e819f001653026d7c00d000e0ba49f4809d0e12524c7b8871f1ed238843308f6e9a071c2427384e31faa3ccc7b8400d83a636bc003808700ba0034a3980bb0eba21643d587f71a06386c7acd3e9013a1c247e585cd1fde52ec7ba839f19ba19947df4e1ba79a3f2a681c08700ba001c006947301761d7442c87f71a0636bc00382e927d201a404e87091f9e3dac2ea839f1e2e2524a64400d9b5e001c9f4808700ba119470d8f59281a02ec3b088490fc61d7c42d87eb0efe001c9f4809d010e017438482df0ba2155c2299419001a51e216fc09d010e3fd47bb82df09223f627acc465000e0ba49f48f590ff3119402e87090ba217342ab85d30ff13d66276809d00d61c247bb94af073e4ddc7ec4e1b800e4fa4043805d1c36503405d8d039b5e001c17493e900d202740c987091a0603d40678949141a1c7c9fc4d038ec620ec40e85a5000e4fa404e87091a061c7c67085bb073e175478649b3894e26ca70dc00705d236bc345863127d201a404e808700ba1c247ac80f5019e024c4a48a0d1c360f0c05d4f598b4a1194276809d010e0174035870d0e121c2c2f8934f1eb23c3405d839f1c364dde4a48ca1093a128420b8474a69f1c242ea934f13f65142248c3f109214d8e3848ce119ae16ac6654dafa85e001c9f4809d0e12139c0e98daf1ed63ccc7df4daf810e)) (q (ReplayFast.packedGroup 6 0x17442ab8ec301261284017802d07d64bb47838eef2712136c22c87e7103e1e7c945800700ba4d847784ec38d0a1c2422785d10aae02e4a1c86b50d7e3b0c97b856e9d874ce4003805d1e0e3bbc77e8f330c760fc415f84591dda1f9c102881f0f3e096a227c6b501721af432894390d0a001c02e87090e02113c04984a1005a0fac1fb92ed1dee3c1c781938908c2136c38f8455147e1f8c42487610176034c7e393031cfd113e35a80b90d7a1944a1c8685000e046436086bf2672113c76192f70e7e0dcc2b982e713660224980866527223f6476e871f26314c06384808f034603f497b80070e023ba4a438f6306b24e947b4c0db01a63fca761c6b50d7a19440038eff1e0e3bbc7818f3301f21c7c31d809105ce28f4067444f81724ce4003870128721a1408c805d0e121b0435a80df1ed2023c97b81a30e7e0dcc07e810905ce26cc761808901761d8442487e30ee2113c7d8855d266d3da606f9339000e3c1c7778efd0c76003239fc70f0e1a1c2439f4f33800e516a342d3010d0a033406580b927d2340c97b8709018e068c0158f330d7a1ad43234d03800e046477f8f071ed24f42342c00726023ef406680c702321c243428d031df2068c01582a71ed619947df8f691f853ef606680c7000e046438484e11f7a139477f8fd50346199401582a71ee11a1635a80b90d7a194498080cd000e1afc3428f691fca3bfc7aa8fdf0c764bdc38f8edf0ae64c662ae8e048d0b001c38080b92872033406381190e121b0435a868525ee068c1b9802b01fa0424153894501b6034c4d98ff30cca3c6c0d38e9493671ad435e86511eee3b9c4d9468589920334063800702323c1c7778efd27a2022c16182a71cfe080c0698684a60302e4a1749458992001c08c805d128a022405d876110921dc47d886651ea23b747fc8ebe9f6301747748ec91ff23d8a4a2c4c9019a031c02e806b128a3cfc769808b06b202ec9a093b085bf03340638709034600ac153810901fa4bdc00381190d821ad41b982df09ca3ec496ac1d71dd23b74938c6651da53ec6a0680df0992001c08c805d1f623b9c04480bb0ec221243b893a700ba18ec7748ec91ff30d649d74fb18d6a1af432880df09920334063805d001a3f747a889451dba3afc10580891f610b7e97b86c10d6a0dcc06680c70e12068c01582a7281a042407e802d08ca037c27684c9000e017438084eb093e128c76182df290a022404e4ff3a6023c92761c0070e021ad435e8651281a01747fa8f771eb63b9476180890c76082c7d8c35902ca4cf464042dfa81a037c02e82df1dce0224a534ee79efa18ec79f42df8d6a1af4328940d01be01744d9808905bd26ce7be8f3f1da61fe638f835919011d6e0038f071dde18ec35a86bd0ca20b9406f84ed0992017438084eb1e061c7c51f82df81761d743b0885910921fdc3f1946881731a4417580070e1e1c3438480b90ff202e416f8691000e26cc3ad92d093671c34384808f011a024c73f84c313663bf23adc31d289902e616f86911f8e001c38486b50d7e031c26484e709d21c043ad80b91dfe386c7ea92f70346022c76f857301fa15746fb8ccb07863b9a3adc00709d21c0426480c70d223f1c175805d0eb6022416e80bb0eba21643a28fb08173001c274870109ce132406382df0d223f1c17587090d6a1afc05c89451dfa3f6404482dd25ee068c76e857301fa15746fb8ccb1dcf0f049d240b99dce4fa400384e90e02132406580c70d223f1c175805d0e1202e497b81a3005603f40848f330c6251ac00687e505ba20ec7bb8ed31d621dcc7acc55d28c53cce36086b504de09dc1b640b99dce4fa400384e90e02132406180c70d223f1c77882dd0172128c25284a71dee39fc029831301593b9e00384e90e02139c26480c70d223f1c17587091dce3d444a28efd1fb20b840448f329dcf001c27487010992031c17587091eb24bdc0d1802b054e3b9c7f1c2dd05c23cfa773c3f1011611943488fc700ba003405d876110921f8c77384529eb3001c274870109921a447e38eef05c200347a4c6391e090b7e3488fc705d6001c387870d0e123d2416f87f99dfe1cfe04781a3003e04247ac80ce85bf1a447e38f49000e1c3c386870905be1cfc77c808f034651340848f588e7f1a447e38f4925a10b7e17586911f8e3d24345863105be0b74044800700ba1c24266846525a21fe438080bb0e7e1d743b0885910921fdc3f194a109f23c0c7ec84a3011e12727e3c00701b6034c06f8f1d1d2e069c77f4f49800e13a438084e70992031c16f82dd01121a4402e870901761d743b0885910921d143b88fb11e923bfc70d92f703463b7c07e81091f6f1574a318ec09f63001c02e87091df24bdc0d18edb02123af47d7c0371ef705940364f49800e0174384873f1dfa3f6497b81a31dba03f4084855d28c63afa799d2f703463b7407e84f786b2511a16fc69105d6001c387870d0e123ccc27b93e91ee23bc416f808f034604247a4944d1eb303ac07a81c89e93001c77892f71da61c2404781a302123ac40b280370232017427384e9128a3ddc3ad848908ca15740378f3d88a6387698d874489ef4b4479982eb000e031c27384e91c3a1d6c4a2870105c213da799c0d301be3d2227bc08b0992001c02e80bb0ec221243f1873f1dfe386c27b92f726be3b7a3adc0070e12) (q (ReplayFast.packedGroup 6 0x3bdc23084530aae15742e88f028d0b001c02e92f71de64cd478380dd09b602ec3ae876110b221243a287e30cf6525401683eb07ee3bdc01d8461291919ee385844f89be1a6a16fc06909ce0bc4a4f948e82931c2405a800700ba052405880b70e0213942e894952602155c1f583f725ee3bdc77c8fbb00763cf4038414981724f1438480b50126001c0a48f851df23d3406e92f70346042475e4149817202d49e281490e12024c36086b50d7e113c97b81a306e600b425082df09be139476f8f551fca3f7c2b983590e3e1574633444fa78a0524003805d1e0e3bcc777938909b60374a20844f292a0fdc77b846128de1cf4004825a889f001c78384db27123bbc38486b50d7a194426f84e50eda3bfc3ad89fe8293001c02e84e7292e525401683f725da3bdc7798ef91dde3bc401d846101ba01c43a288590f2e3d249b040b5800e0464227814927d23ccc97b92d5089e05249f48f330e12023c0d1810901723dc497b800702322514a0680b500ba01ac387870b0d0a3f4c76e8ebf1ede00dc0b28089262202ec3d092f10cf63f547ec926507ca50c41e8818915651a16227814927d23ccc384808f0346042405c8f7125ee001c08c8945281a0174035870f0e16022c61286850176135426b848709963b247fa8fe502ca49941f28f2503120f445544685800e04649f48c2500ba1d7442c87450d0a19947d78eb08d0b1d7442c874500ba3ebc7644149889e02e400387090e16340c97b814903ae073c380933b1d99052605c844f2872340c384808f034604247b892f72632113ca1c80b91a06052434284d71fdd1a16195808b0e12023c0d1810901fa3dc497b805d01761d8442487710d0a022c757468580ba3b547598ff91e850526384808f0346042407e92f71ed23ec205ac44f0172001c08c814927d23ccc97b8f71128a4b54799940d267228047eb870925ee1ad435f92ff281a017404580bb0eba21643c48745000e046497b8c250e12023c0d1810909c23ef434280b50cca39ec7f983d103d528067998709011e068c08480fd25ee4ce4003811900ba280404580bb0ec221243b88c251dc61994a4394631d913b8e02e8eb11eb23dda612d2711dd1280602e8f6f1dba3afc7ec808902ca1574a5549459f0e3d943328f948293113c05c80072872309497b81490e024c0416f8fbc829302e42279439184a1c2404781a3021203f401586b525ee3dc435f894525fe113ca1c80b9184a023c97b8f710e12068c01580fd0212251499c805d1dc602ec3b088490ee23f1c22780b92872309497b8ee30e12023c0d180fd0d821ad41b98f7126720524500832b1d5f0aa47574ee38d7e1ad42b986bd0ca2022c7ee8edd1fb24e442ae89ee9d5f01749a94a019f0e500c76a8a0101164e920a4cc25011e4bdc7b88709034600ac07e8109128a4ce402e814913663bb404493b4928b03341538944984b4ce400387090e163c1c77e8eef184a073c380933b1dd5309631d808b000e3bcc06e94491e091db6048800700ba0334153820325f6096c380873d08ca3ef2227c0b9000e1c246129337089e01a4a4782f11df2023c0d180cf02124cf2227cc2501724d5c97b844f03ae3b8a227c0b9184a4d5c04792f71ee21c240d1801f02124c0c17780fd278a017497985d10aae4d6479f8ed11d5e3d440448165028e1db43b9885910761d143b1844f01754d6e289869c889f1b0435a83730172001c08c870f0e121c2c2658487089e501c93283e4a5e702e46129357011e4bdc7b887090346007c084930305de4f1402e93591e7e503c7688eaf1eb602240b293bb25e54d6605c8c25266e4d5c04792f71ee21c240d18109278a3af2981c70b019e4cf434e4ebd9db64c0c75e533d8e1e1c3499e5357800e3bf4003937b26933bc43318118a66f309405c870f0e1a1c24681808f0346007c0849337291e0bc4067933d81ee03b40e45337984a340c97b930101723dc4384808f034604249e293c705de052498ccf511dba3afc981c35902ca4c22980c0070e121ad435f870125ff15bc2e84f7181b603749ad94ac82930fc4269808b278a1c2404781a3021203f497b805d01761d743af876110b2216c42487450e661dc43cd81491ee23f1e7688eaf2746518a7b8c709011e068c08480fd25ee01741058011006e3a94761c35925f10526384808f0346042497b8eb11da6052479f4d03800e3c02612c0b90f3b138ca47473f85ba0b647b246859f8e01747588ed31ee200dca33444f9f8e3d5476f8ec1029305949c940b981721c34384868502924fa4174873f1a063ccc2768093093a1284a2a944c82931a140038709089e052404984a11df200b40d14149889e02e4a1c8685000e046402e87090d821ad4761808f25ee068c39f837301fa04241738c250ba2155c7d892ff0cca3d4476e8ebf04160d640b281490ee620ec3ce938f04c14bfe97b8f6f1da6075c7b44fb180ba3ba47be8f6303ae0d6497f8fb0984b0b9c97b800702321c047768f691ed63f2c7a88edd0e3e0d64612829506122c5a7b4c709011e068c08480fd25ee001c08c805d0116135c3328f3f1d623b4c0b28359028a1dcc41d87630176036c0698f0d034e3a1a776c0070e021c2404781a3021203f497b805d1efa3fd47d8808925e21dcc41d87631ed202ea761c0071df1113e05c94390d0a001c02e8709089e) (ReplayFast.packedGroup 6 0x3b7c73e8edb094e065c31d83c11b9511fe161829108fe1f7c9b887a11ea911fe384847f18d11f7e31d8fc31d261e862538c510cee314a23fcc7f090a313a04dc0871dd23f9475094151fa6040c04d40b98d821ad404381d30eda0dcc27b86bd0ca202e47a88edd1fba4e443fc8fd8817302dc04882e7054613dc04381d30d6a1db4360837308fe02e44a2447f8d6a1af4328870908fe3d8c7a68f5b1ebe15dc31a8c6888ff1afc35a85730e1211fc6348c5f2666521c7e9447f8aee3fd4999847e8cf74ce49b380071cce19ec4a987de8edb1ad427b933926ce02dc04882e7054e00ac01082a305520b0c15f870f0e1a1b043b689530f420a0c1b5815702ea071a4a9c0f909c2033a3b6c4f7016e024417382a70eda1f7e35a86bd0ca2001c3848e551cf239949348fcf1ce113de05b809105ce0a9c16180070e1a1b0435a86bf0d22130c3ef84e909ee3c0c77c8efd1c9a3bbc77f8e7f0eda129c1b98ecb0ae60d642ae8c488fbf024417382a70042519227bc08709ee1a4405b809105ce0a8c15482a705860afc148936726aa522c3d0876d0fbe3d4476e8fbf1faa3a547ec82e106b2040c40dc55d01b24e923efd3550d6a1b041b99367010e0b0c348809105ce0a9c10182a305520afc3ef8103103615dc4a2c311280d206e7ef8fcb1e723a6c04dc3f1007e129c06c809b002251c43aa47df8e1a130c38494751dbe39f42538cad1b6e0f0462547a1800e19ec733476d8056008436086b50d7e0a0c1b5856902bd19ee0038e551cd6394472382e1007e129c06c85b7a6f2026a05bc0b709ee074ca2d44f783a64d5438040b98aee51d41ac8f5a816f1ad405c86bd0ca213dca2d86c1016e0dcc1cf85b71ea23b747ee939106b2307a2dbc4f70172516c36086b5016e0dcc7f193350cf61d6c27085b68eb71c2435a86bf25fd16de1cf876d0eb61ad435e86510f423d8c33285b71e8a0f6464c47a186b23b6c7748c2528ed1db61cf933926ce1d6c3b68f631eaa1f7c785476d86b23b6c7748c250c7650ca3adc6b50d7a19446108c1f0cca361227bc0b90d821ad405b83731ede3cfc76983591efa1af435a8f6b0ca23b9c23fc66118fd02e605c93491df902e605b80b90d821ad41b98fe3266a1afc35a93550ae64b44348839f08fe1d6ca3a84f71ea23efc7ec83590aba305a3adc709280e3064665875b07b207fc54a81431db113de2bb8fe888ff1afc35a857309924d9c386870b0be21d6ca3a847f02063d447df8fd9094213da3adc70918324d8c7ad83591dc911fe264857728ea3c8470d810301c64c52227c6c10d6a0dcc00387091caa392c934934e81731b0435a83731ede3cfc76983591da61c2435a86bf26aa3dac2b98f770aba15dc62f40b7817202dca2d847f089e1ad435e865101e2019c1cf875b1ea23efc7ee863b12ae27f23adc39f0d6a1af43288fef0cca33d499993868cf70e7c33d866519fa1c7ca58467b8d6a1af43288fd31fea15dc33d447f816e02e423f844f0eb605e406187a10b8a1db223fc0b9016e13247f193350f4213849b3847f1ea23efc25089531fb911fe05b93350172113c3d084e11fc611fa342c45b26e911fe1cf868508fe3f0a342c39f0d6a1af4328936709921a1433284fb19ea216c3af80bb01c63c2c31d8f168d0b132403386c10d6a3c9407180bb0ebe216c3bf819901fa040476481750d0a055a3efc0e327e613ea3d0c4eb09da1e847ec8fdd073e1c7c93747a18f423fd41cf866529611e8635a86bd0ca215dc740867b8e120e7c6d78c6b19b5113e00386bd0d6a39547338e79073e199432894771cc902de96880b7000e1ad435f84e9089e19ec726444f89d202dc00386b50d7e1e84227867b1ce11e8600386b50d7e399c33dc5690eb5113e9b384c9016e03d405c8fe3266a15dc33d885b0ebe1f8440d80bb089e05e43ad85570b72174c3b6c31b04011d6e0bc80670d821ad40ae868585060daa227c57726ce13a42648691000e1c34384870b1cd639941cf83f119c2113c2f58cd6889f16ac227467b89d21e8c3bf85770e120e7c05a866d19b912763d180071caa082c1cf8663053902de3488fe3093a3bfc77580e3016e4b4224ed2d10d2202e47f184e9016e128424e8f2101c6386a250cfd501c63c6a24ec39f0e161c342f886b50d7e15dc2b49362889f13d422942df800e393c0718e6a8173001c72b82831ecd02de99a80071eea0c6c05b80b9029339341418ef4817313a41a98007280e49a41418f9b0aee3e9205bc4c926ce02ec3b088490f36031c17580b727c63bba05bc4c926ce02ec3b088490f3613a436086b5016e0dac97c8f511eb615dca0340b5816a0a5a05bc4c926ce02ec3b088490f361d7c42d877f09d2001c1cf80b50506096472a40b58016082c0cf8f510aee3d6a003c0b9000e017438480b50126052403493e90e7e0b7c22780b1016e073c38084e50ba21734a4a849d2602155c1f583f709464bdc77c8eeb1f76178c2298eff0fbe49b43ad444f8e12024c003870b0cf63be40d1802d089e128233dc70901260174342867b03463dc401680fd0212128424f84c909be1394251876d017602240428ed31eee3a1c0d389e68edb01743ae876110b221243fb87710eb63b7c7db8fde8eb7119427c467b800e01743848ef31d964cd478380dd09b602ec3b088490fc619eca4a83eb07ee))))) (q (q (q (ReplayFast.packedGroup 6 0x4ca404d80b70e161c3c1f28149094207c227dc0f3011a02b428580f30e121ad435f808d015a4dd4286867a89430bc427180f300d2514c04680ce83e302dca474149a7d2001c3848e571cb2393c0f8839f07a23264648948f1cca12146458e750a1612ec644845f1cc102de04d80070292128405b809b27d24cd413c84fa8cf715bc2e544fb83a64fa4a0682e900d2001c73c8e5709ae19941cf895f12b213ec42d875f0176254c16f44a181360ba405b84e90d1618c434893e9266a1c240e9867b1ede3f542508fbf1fb60b7403184cd08c602ec3ae876110b221243fb87e309fa507422b467b83a6026c17480b709d21a2c318869127d24cd413c80071cae0b7c7358e651cea0b74265806307e2118c9b7414984f2399a05bc09b029209e405b4651a6260a720a4c09b27d21a4413c80071cae0e7c0a4409b81363c0224ec04d24c111fe177868a817302e41d98c52816b0aac590409b813602d4994444f80c2096a14bc0910e1e4c7c15140b581361c3c05a809105de0a8c153802104260b4414b80e908fd0a5e05a82ef01220a8c154809b278a074c04382971ea23e1c78d806107a203849bb92f4852f026c05a870f01220bbc15182a704260b4401082a9278a074c043800726ee0a5c27480cf01ce113c72c42978e161c3c1f293c503a6021c14b844f01ce11fe3ce80ce889f001c72a8e4f273a01841e892f4852f001c38687090e1639647878f8f01ce15dc06784e30be23e242ea8d3f19ae0ecc70841f18e1e0b340038e570fbe396205ac09b278a074c0438709016a3d447b7806104160e7c0f882972796001c7338047073e3d440308f87278a074c0438fd9089e216c3af87c508fe3f5424e8651030a3e6a328c0ef00ca02042898200893b001c733806503a61c3c35a870b0d7e0f3c1f09421030a0d4c1ac867b1db911fe07284cf0175113e043877f0366129c75f42979ede3e1c3878709059a3a5415680d716420a5c59687a310b61d7c05d85b51fb249947ea84cd1f7d07c67b7839f1ea2082c0038e6700ca3e1c9e281d3010e1c3c38687090e160f9478d83d101c232640f780e7008e100427485cd0ba617d4289808102c207c43c7883b0f4e5302200c70919223274386870b1fb216a42f78c9283df3dbc7c3870f294502d604d870f0e121e8405a926501ee07bc7c6847f011a113c0328047093a19440c28400893b15dc24e467b8ad2057224ec70924ca3fa2227c0f70e12499404d93c5010e001c72a844f24d201841058651093a05ec42d87990f8a19ec9c594068cf7019c046839f03a6021c00386ad0d7a0f3ca10835302ae00ac00b80fd033e1e0c41d87a7052e0aa415580ad1ca212ec1c48629049d11fe1cf809b278a074c043870f0e120b3423f867b055a035c59088ab165215dc2438f5b0176082c9ff447f800e1c2493494131c8d07be07b870924ca4f140e980070e1e395c7b28f3f1eee019403084d50aee19440c281ef011a011c200c08105020b2428580ac83df001c72b80871d0e035c05d875d0ebe216442d87510efe035c043819b0502000c9ca8096816b1e84271809b278a074c043870f0e121c2c1f280b51e7e3d0c785839f07a203844998c991922121c2bb80bb1eb61d742e688590ba61e240f740b58e161c3c04d83e50f42138c9e280870e12018405a85cd0ba2155ca2980ed1eea0e7c10586850ff210044f38a0108fe251417c8f13052e1e94424879b04b20edc5968281059128062698f1688ff01840e98087017606543af87611d9a216c424877f0f461f8c23f8f1693cf0f444a247f9800e39ba342c09b0f42018405a93c50e161c3c1f284e30e1217442e694531eea0e7c076808d0aae001c72c8f0f00ca011c20087f90d0a25140f18f7f28023b540be80810502142416480ac928b3264242850d19151fe62698f848d0b001c72c806103a6021c05d81950ebe1d8476a885b10921dfc3d187e31f0a11fea25868508a510060238065011a1b0435e86b50d7e1944a03837302aa054c9308401050211fa3efc0071c9e510c72344818ec602ea05ac0610e161c3c04d83e5278a074c043848128a61f7c1cf89450ff215dc79083d101c2326424380bb0ebe216c3bf87a3016a0aac79c82811f491fe6023870b0e1e0f9435687090d821af435a8651280e32441b983d102fa4984140862d1e2a3c243fc8f22928b011c35687090d821af435a8f8f0aee1944a03837302fa49841408f810c5a3cac7c987f98c4233623efc0950e161c3c1f284ed278a074c0438f651e1a3ddca3f80e127f2135405d83530ec221243cd93c08903001c3848e571cb2393c934839f09011e8604d948e8edb132c9d0467b8e1e0b343848e891d3615dc59093950502194638786c10d6a1c2c1b583e1280d13de26580bb01ca038c78744a78202066223fc22100610b0e0309400816f001c387870d1cf249a47388daf016e395a0cbc81f0f0a06620a4c70b0e1a17c4003870924d239c47358e4f0baa335a05cc709184230642428c12816f0b0c0e2409b8136001c0a4409b83a6021c27b80b701220b9c153802105861c3436086bd0d6a19443b683730172254c261809b1ea23b747ee939106b231fc3358c4e81371c3416184c301220afc17382a305520a9c010808703a619ec35a86bd0ca24d9c1018291013611fc0cb82831e89065e38684c306b2) (ReplayFast.packedGroup 6 0x140a10cc5cd0b9e14cc2c641f1a50e1e0a0f0c08705c20d648899011221a41fc06e839f04160ab49cb829c8347207c3e541858e261c6c1f0414985c2074c1cf92f9079a1e6c42487c682330f9c38a83de8177469c1ac9118816f16ac5b840b58f9a1fc204fc8590ef9010604f80411f35026e16b80d725f20ab43e84041830a026c0d281a70116064c36086b525ee027c1b681190e1602d438783e10cc6501c2438485016e4fa439f8ed900be075c05d8275272a3cbc75b8e8b0082035c2db40bb816a027c7bf40b78136064c36086b525ee027c1b681190e1602d438783e1280e121c0c286630e12023c0d180fd034e022c38680b702924f140f884c3098a499424e870102c23b640a2877310761d8c05d8f8d01ae3a2a0c2c09b016a027c101808b03261b0435a92f706da0464385870f07c2501c243818527d209d439f81e10e7e3dfc78981d700be03841e8933125e9078604592f709f613da0c2c09b0d821ad497b809f06da1c2c05a870f07c2080c24492f7032604640f093c5029202dca038487082e0194047870f0e1a1ab438486c10d7a068c01580fd021207241a580e70156093c31484bb084a02040b08ed903ae05149a08400813f02d404d92f7000e027c7338f871dba09ec14093c500be3d4479a8359040a09643cf881f0eb206140d38e95010a035c15b803f012d061604d80b5013e001c733827b1ea20a0479a8205278a4bdc76e805f06b209643cb88590f561b0435a83731f0e064c08c870f0e160f9478d80e107a2303c17d829505520cac7b7409f8326046497b870f0d5a1b0435a808b043209ec1408373016e12240d3818505a20694195834f1fc619ec04f93950d0a0f3c0fe808b0e12075c31092f50992135424385cd1eb60d6458746218d7a1ab431580e501ae3a1474b8e9f1d060d6424e8b110c423a3a342c6ad0d6a1c2c37f839a813f3f8c38782d1016e1b0435a837301161c247a18eb31d123cac7b2940300820ac41028259161e1e7c242881f0eb2027a33dced51cfa3a949ca80d7268d1226385870f07ca4bdc36086b506e6022c0c98119280e121c24492f7016e4f1427b808f0e12068c07e81090cf63c2c7848ea906b2081402082590022320c3cf467b8e12023c0d1810903ae4f1497b80b70cf603841e880bb25ea1d74154885906561e240f581631d560aac758467b816e3d0c7598f2b28060814986839c89ef4bdc7668ed51d9e073c07083d125ea0aa4155832b1da50866045819302324bdc04780070e1e1b0435a870b1cb2392c33182d900be075c1f2939d1c9e13dc1e8832b04320aa41b992f5090e4fe2331c08b034a069c97b80070e12396472593ad1c8e392416c805f03ae00f433180970ea6216c3af876d017639ac26a92651ce1198e00382a9055a0cac72b44fb80c63b6a27bd2f7000e39649ce8e4b1c9e075c1e884f71c9203fc0b1800725ee392c02f808b0e1207ac3c6878f109220ec3b88763028e02ec2ab84c909aa174473844f7800e395c72c870f035a391c16682ad0cc6256a200c08b09ee02ec7c480e11e390e7607f8163028902d600380b504ee09e472e42df805a10fa05cc08f12a502d604d92f7011e1c2436086b506e602d40d1802b25163f8c0478709034600ac94581a501ea069c0c9811925ee1c3435686bd0d6a1afc05c8203029209fc974862b06360b7c27d92650ada153c200867b098a0e747ee8edd1d2a3cd47ec82b10e3e4f3a33dc02d002e11bc21e44fb8e1a130c27d40b987b20a0c05c42df8e12023c0d180fd003e064c08c92f70e1a0bac34880cf09861324274870103e23dbc76e8fd51d2a3f647df8089103507c60f894068293052476c4203800e397205cd407000e1c3472a8e671c96395c1ac84850cca02e473c8691098502d604d80b506260caa0f0c203280d02d6385809b25ee1b0435a8373016a0a0c16f870f04fe0f8c07881e12772062c20b80650326046497b86b50d7e02042b78f9b0e120e7428485cb080219947d544178092105a27dc39d1f35105e387870d149910064d98f6a873b501c612848501720d6479f86651ec50b7e04d80b501e21a44141827f06260cac0f0c70f0e160f8c04d92f70d821ad41b98fe31f361af43608221280e019497b80b703260464047870d0116121c24484851ece3b640eb81490172130c25f81ad008e3d1410592f90f3e207c3b2873b0ffa0b7c0b0808108b6105c01880fd0022078475480411e1107860f08f9e85bf1d943ba80bb028a03fc75480e31d81080e2428ed9029202e20f8c485017105261ac8f44817302e461440b780be018476840b58326046497b808f000e39547338e4f1c960b840e78359016a39e43328e5705ce0e7415340b58116018400382eb0d2239ac16f84cb01761d84424879b016a0984101820b054e395a05ac0071cea18e4732409b800e026c05a8e4d04f63bd205ac0b701364fa438787090e1605240f880b504f609d41648f9b27920e7c3848f7f1f4a15dc59082ab1e5d02d60f8839f029202dc04d93e9000e100405a82731cb902d60038e590e1e1c2472882c901691286034836102ad10060039277291d07c6a0c809a8293026c13c814883df00bc21f4149800e09dc72e40b78e161c3c05b83e501364fa400381491cce3e1c78d8f6f03de0f441cf8401008e4fa4387948f09f609d41644149816e)) (q (ReplayFast.packedGroup 6 0x114e031845288b3018c22c445780c6115a12ec06104b90986030826084bf018412f414d80be05320a3c05f028d052e02f814a828b017c0a2448b8116122a04cc08501310a76044829c86571b2c19544a182f612823c7c85110191e2642e87f28e072124381478390921e4a3b5c8490ed51dfe42c94448dff216437f477d8faa1f4a3b9c7d50f851dc63ea87b88edb20ac41447659056203a3b1c82b10090fd641f83f48ec320fc418475f907e1fd2383c8610e0d1d763e688348eb31f3441047538f9a1ffa3a4c7cd0fb91cfe40f883c8e77207c3ca47399076207239ac83b0f1d1c0642d87008e67216c3c846a9908e1aa2397c8450d511c1e42086a887eb1f5c1fa40118e760042382c73900211c0e39a80108e031ccc00846ff8e5e00421e5c39f03a60b741e5448780c21fa20e5c1cb090d1ab6048929c8d0b1b2c383467b8d961c1214fc091053d198e3659278815b0234056462b8d9a18aa1a6c6d106990d3e368834e8937024c24d449f8126127a137c06904dd0a9e04882a68543024415042a381220a8a152c0910549153e367854e8b131c242c4458b8e12162a2c6c7090b19161e384858682bb019c0ae415f80ce057a040c0650101056e033815a82b3019c0ac462f8d9a18ba316c6cd0c59155636785548aa31b3c2a8454d8d9e15322a9c6cf0aa50d2e368834a86a31b441a843498da20d22314c6cb0e05163e384858e8c4311f402045b183a61c0227dc6e7258113de034924c894f001c7384489800e39aa1f3c0071ccd0bfe0038e6483c3001c730417d800e39620bac0071ce9055e0f0806702ea05f417f91452342471404381d305c20e7c105829d0f52207c3c285b123be121c86e817702ad0c06033817b02ad0bfe16c82ff060244e4843913f22620214156820b09f50c061f391d705b2082c24480dd060242e2244c2d909ee3ffa1f3c08705b2467481c83e721290bfe8eb817305b2022417f90c722724074843803704160374156928485ff02240b982d900ce074c1cf848904160a743d2884905fe055c0b0817b0c410bfe16c820b05fd1226044909521aa0ab4080848882e7019c0b9930e82fb07840be91452342471404381d3073e0b84105829d0f52207c3c291df090e43740bb8487055e4372243c087094d0706033817b038105f60be91d6855f041c14dc06702ad05f60ba81e10536198c314817d203a44c424390c702ee451a0bec20b01120b641cf8685053a1e8c42d87ad055e05dc0be9168855f43340bec2af02f918a616c90392272456c06e81d3073e0f4431490d502ee469a331c0670cc619ec80e9131090e4c3c863448781ba0b640b48487272519ee0338685261e19ea342c2d9041604040cb467b85b20224105839f053a1e8c42d87ad200a5024866466385b2019c81c913922b603740e9839f07a218a498790d48c5305a41ef81ea8537022416c817503c246d4105829b02c205ec0b9862110921e9414e839f228d18863a4905521be16de06e93928537082c16c806702ae03f40cb91471df606dc0dc80e90a06080493587290d3905d60ba9145053646822d8c08728b90a6e8e282e1010e082c1cf829d0f4a21243cd806126c247bc31c91e683830bfc0ab417583c20a6c0ba91d6837f070438d81be8a070f6c38e432b8dd21bfa0bac32b02e913ee14c87a310b61eb40be44f781ae0c06156825a85ff03f40cb425b81120e7c14e87a9103e1d640cb8003012d05f616c82fe82eb05d48a3820b01120b6414091350556096c14c417584160b640cb80fd020205f403390df02ea055a0bec06702fa055a17fc0e10601096e3d1885b0f5a1e94424879b00c20b6412d82ff01c245f431c917085ff0b6417f432b80ce05e40ab80fd04160b640cb82d9228e0a0489a915505564e1431c914c832f02240e9839f032d0a6e16c919d2272074c1cf829b22b60f44070839f05b20cac8d343df81121e3c3c5883b10b61e9c3bf941e865702241409183040e0aac491829c85370224033817902ae00ac012801701fa043408390d50536425406b82ad007a0f7a14dc06702f203bc040845b01de02247a781b703321e043c1884910761f6c3d3829d0536003c00282070552460c056828109460d2c1278615084a10548d641e183c20cac8a291a1238a444c04381d3073e040c170820b032f065c14e44898536065e0cb87a886570cac8eb82d9091243ec1ac820b0112018497c879b10921e9414c82ab226a0a048a344898416022403082d9073e0a743d288490f363b0c105806105b244a412d8639224112160e9806106b24f92195d139220e040c0e9919d073e022416c81990f0620ec3d3829d040e460c14091a686030f4418041e183c20cac8d0919d207244e48838089073e074c08184850331121e3a488490f5e0c0a242c0dd00ba0e7c04482d90f021e0c424883b0e921e9c14e8005090a4edc8ad448580ba06cc7bd90d4882f105c9d2814d0b6a1dd40d183cc882f16cc2d8940507990cae0f0832b06b2449a200c0870366066408090c286570b84195901d228a43ec06e81d7282e4c24898816505f706cc86341e185f607848d0919d207244e484a82d901120f9e1cf80dd006a0ab41efcf29053507861ac81e121f50bee17d91b506570b84030808723ae0e7c105829d0f4a21243cd92f885f744e48a29087227e01841708085055a) (q (ReplayFast.packedGroup 6 0x1f24130939f079a16d433f923c8803040c3cd42fb85b6082c17d42af82ae027c8da82af02490f2e30986c8855f0abc105806103a60f2a157c1b305b6082c1cf879b053a040c3d293b3055e065e83f87d704fa440a092c841032e04921eec3dd21d5065e1ec820b00c2065a1eec165224d065e07a81610402178c3e190ed21ca074c26c80b0824b210416d820b032e09f4092419781ea0b6c1058061032e0b6c1058061073e074c058829d09921e943d393b326560f7404680cf00ce10021eec359090d065e17581d30162065c08090e909a243ba1e5d1ff23ee133405842fb873e1f141e5425b82ae48041419066824b1e6c09281010fae41e205dc08905ba4fba059c3ab069102c604482dd073e1942057c59b097d027e0ab91b5013e034405980af0162411406d80df01a645848ea909f227e02ec8c4827d239501ce233863900e64c1c22740bb840a02ec88691cb1ede3db41ee40bb86b2121498582588163055c12d80af813e02c406891b502ae02ec06d80df01a602bc8989151210e0bec00383bf21f6451c77d83dd87b205ec3f443bf86b203fc243930b028902be04f80bb01a642e4057809f0176037c06d800702ae06cc78c9179037a06ec34943718faa10e2057c09f0176036c8da820b015e02cc0308371219a0e7c0808037053a1e949d493b30e0601cc9be844522e10dc604f80bb015e02cc8da837121be040401b83be87af0f741eb871c877f082c030839f053a1e949d493b30e0601cc9be844523ed0dc605983bf0383082c1cf837103810efe05980af077e040401b820b00c20e7c14e87a527524d0c9d9870300e612149be844522410efe16190c28177055c05d884486b704fc2d081c481f314ac2a640eba4fa17aa05dc0bb236a027c059815701d6409c071906504160e7c14e87a527664df48358637107d03ae141820b01660e7c14e87a5276602cc3f840bb81f2055c8da809f01d64154059820b073e0a743d293b301760abe243835302e503ae10580b3050603ac1cf837102e503e68da8841236a082c0ab82830f864012075c20b20220e7c242884f0539027e07c91cb01f246d41df8157227e03ac84f803500da1d1c3b4938d03a6018404382e10e8a1dfc99194b7221a09f48c4820509de113c1a9835506b6027c86c8177055d03ae075913e89df0814a0d930704b103ae075808d05c2074ca5b910d00ce021c030827d23124764102941b0e8a4c8c3bf844f099218dc8ed82eb019d113635b862884bb207c12e43df865a0d221dfc0f902ae411412dc283239503e607c91b502ae096c22683df09de0efc3a244ef9076421a1efc0f904b6055c8da844d210e0b6c10583df05320ac489a827d228d113622681cf22620efc3a2806d006e0bea1dfc2db04164c8c9d58487077e0a72226c44d2262451c16d820b09de1d143a5932327561cd42439459053913bea0d827d226911368a383d905b6082ca5b90fb02f606cc863803700da1d1499193ab090e0a741d783c11565101e9f3809887eb1d3c3a984fc824b1f0c868409f813e04921efc2db011201843d2937f27524ecc9f8806d00ea4df401a84492161096e41880f8824b040437f819b01320494300844d0a52101c1fa41f18e6e4df207cd1b505b6082c044806102ae096c07880eb01ea03e480e90271ffe074c832839f07be07c414e882b03da000c9bf875127e213bc04c425b82ae096c422d01d0506451a12dd1b50416211415a825a81770a0c05d8486908b46d416d820b011201840ab81d3108a3ffc1cf82c3011a0a74808937f00ce4fc426480cf20be0bac26d906c908b46d44228156908f134404e484585b6082c1cf829d0f4a4ecc14187f18fe24df2420c20b0f36040486f483f8d2241b241ec4a301311a4e349871c907700d4036483581ea49ac28d43cb879e0f641e5835302e602ea418c82b0e8a01b400180050f3520ae1cf82dd013e4eac414800b053920a61cf81d3033120861d682ce8f1714ac9724033806601ca397d38d0f150fd61fa872e903f4da422b47d785621f5a40ed30b04c1206e9408704901f1d142db480d82ce449a402c02f08751ffe3a5873503d91ff60948235006107c60cc81f105391fde98384868feb1b44365839a8fe71c1c3d947f1a40618e48fb47e9840206dc93547e38a161a723efc42524ba4a3a3eec7650d511f6e9d4806c8f6303b425d80ac8e9b1ec43a647d7807e081c04b8ea705311f561fd83f90d911f4e391927286e30d4c1b847d18eda175a3d1c0d7007e0adc3d147c781ee146a3dcd38d012d055e8da804102ae0d4c3dc87c723ad1f361be82008f8f46d402087c702ad1f1614e937f0f891f2e378836a8f8f0d4c10582d7090e1e649bf829d073e454a3e1c1010f351ee68a291c50f5b0b741cf820b06e30a743d293b304b10da61b486bb06e11ea612f936908a9105e0ed841684b70b7412d47a3810a4d2a04dc08501351e8603092fa8f3f022ca2b400d89a60032398c2d70e611cf6031873c8f3b0734996479b85ba065a0a4c06102911e5e04493de86070b641814491811612420cac2e103291e5626a935e873b07341ce4793839a51823c8c1cd282d01c602e807080db0174036407380ba01ca037c05d00dd0666043819884b3018412c429981120a620cdc0870335067e043819e88ab018c22a4097810a025a246c08b0919) (ReplayFast.packedGroup 6 0x21549284e558cda249a49ec093011e12a6299858c856b0ad4012829b095202440479149073e4732254c08d011e05ec0bb81be856b009414d815f011a023c15a817702e612a44b28e510e261c540e244a9804a0a6c15a813111ba240c191811706034f6419e42b5804a0234048808f037e0c0425483ad115a42b415a91cc8953023404781c70b4612a449e4e518dd218a2254c093011a42b42549200901b0e944064e4f80a602b215ec7b5057a0d0210ec21d043e1b22726c3ad13dd392e04584d50efd392617081db26e5391e02580809c3b195c92291bb0c7648ba70dc0670ae136be6d78991081e26e26d7c411081626721eec3dd1b5e05948978665221d36be86d866521ed36162668465055e115a64ec2ad1939340e02a813e993b025c753934c990703041004a3f83a2040c0cc4a3b919a19ac45b483d8fb61d52203c40700d906e606980350bc620f428d4125837204923dcc06d0f721d1a511c05f2955081e10382b12699284e37489ff8e4a4a7a4eac60f0dde1b224dfc10b02bd052e0e693450295268e19683ab069524ce2eb8825104e0c2c40085470a86117c34f86f6923f168c05581c89197495c39048158a3e150a409c59d0bdd203618883e890070e5433147e9847a0d223ebc5990e391f162cc854c8f871bac96144af8daa217a1d0c5330b110e5e1cb8a130b3a0e8451d87250d964a7c35a86eb101a247a1cbc4af13fe0e8451d8a3f010e022c2be881310060e5c4ea85210f8a288c39183a114764a7c35b928f080615021cbc5a10fae0e5c21487a78a9a1b0c94744af8f86165c38483a1147611063658c82872f0e8451d872313460e5c25785a113a90e5e3d388cb075a268c1d08a3b0d960e5c4ea844113fe1c2438e43978f4e232c1d68397074228ec365854d0d7e1c721cbc7e9072e275421787d68f5b02ac16843978f4e232c1cb811713460e8451d86cb095e0eb449989ff0e12320a220c087011620543284437886e006c2204397937e268c1cb89d50f5a0eb425783a114761b2c0428c9d11e2340a64ec9a3072e27543d683ad095e32724dfc9a3072e275425787ad075a361420589bf074228ec36580850156340a6c2c9a3072e27543d683ad095e0e8451d86cb1f6a320a681ce99190532761d08a3b0d96022c7eb8c838e461c724f7c0ed015923c602984b711330fdc21c4831a53e1adc3154815874228ec41887e78a421d7e40988030a8112be257859d142512be3f3808b010a20543af889913fe16544df84f3081612ba44cc81310061c4c1d08a3b0a421504418c403081e288c94786b7253d0e5e1cb859f0fd10e5e63489ff147e022c04285550a9e1474295883113de204c40886df0b661e3c4128561072e284c2e585d7247242f427984b7137d0e5e35c83a114761c9431483a114760e5c44c8143070a247a1cbc3a1147628fc929839711e2247a635c5a90bb131a62c9852d0a9d248e0fb8b0e87430e843eb48618a3e1e2618585408743218442687c10f120e8450948ab8a5a154a3d2c249069d1e263f487ad011621844268811010e248c3c48c6913aa19444ff859510aa1db418587c101121e9405588ab109131a651f808701160214418857d13fe164c2a98403085210bc4d189bf09e612ba62fc42f0aa5313e378857298971cac18d8696984b14ac2a84b718b561762587c7290a2617d2554c6c30c564a3c02c83f908712a562cc8a4d8a56153a4f3c3a30e3925fe217862c92ab1ca438e48f1876e25fa1d0c955147e021c04483a107820c9448f83b311e225fc1ba83ab0e5a07f41f14923822e279c49189d4946b0c2c2d58a01904a175a4f3c117147e1b5409d88f10df621343da811d12a926ce214928e92b7183401849598e2a1a524a2c5a10a9915f62d4857c9063021c045851d0a5a20c223dc07f08f524ce043808b0ca2148495a88129247021c0448861109a1f04185854311571a9c1d0895490c34af451f485d8e564c1242dc72b0e3921660f385dc90a304e42a9484f8c1a182c01848498a86150408b84030392131c422c1dd09da1772420c52d0b0d20fe366871c8f4b021c04483a90f4920ee184943a906315fc4ff41fb83f6033a415c50d0bd52036406871c903f04ec1a7480d874e25fc1d789548fe304cc2a747e7810e022c2d085970fcd1fa64df866b14691f9e4ff865113a91f5e51187c58cd228d23e1c3ad0f5b232c3d3c66d14691e964aa88f10f370c941d0476985de084c150474b8b2e1c7239bd3d710261cd640086fa8e5f138428c80ce8ca314842bf400980c21f9c9b692fd26e6002422745f38116135c3bf45ed8b464a6c1d394c28b8f16542c645b583d61cbc04b44ef891e52041fb9274888b075c0e981db21f910061f8846705f71154157ce1d00e10a762ce81c884c3171c299858684b717cc38985ec838305dc14d41978d920854018860b049d055e0eb8359028902c629985910b82161a04fd1d7013e46d4058825b01b6034c8bd920122a6055c0d990b882af0f7416d81c0824b06dc38e40b1a2a6027c8da825b016204940b08157020e0a6c1a987ac82af20348bd4125a1d605a48bd40b1a2a6055c04f91b5024a0bec157819701ea082c0b082010bc610040589118832f03d416d820b02c208040d985e30802065c058c17306a61a4416d820b00c20e7c0e980b1053a1e943d393b32656)))) (q (q (ReplayFast.packedGroup 6 0x3f1490a922b22e6146c0c08f0d9d9a080425c885a880f036c235845b019602fc0339123242a48ac0b3851b094612ec8598035080d052e2308467243e119c78a8f0f1dfe116c25380cb017e49047f5851b0972052c8c081811d9a216c100414b9db6116c23380cb017e3bfc920851b097642fc06984b12476134c04580692376019c896805b02ce3c34225814a9e1b3c3451c4f15a1ce193e23390f48aeb1ed41a0425187e2134c06586310b9e17342ab857504a21162325c64f0d6e192a789c1b50e393c3e8fc846724193c3694986fc9e17059c8624c5f8a56167c62f4f098dda1fba783c6d50e413bfe783846d1dfe48ba0a5c35905c2052a783ceff1e0b01948304f038e564a5a780c0ab098d3bfe23284631dfb01948394efb94921bf2128c25109153be61f8848a894f032c03287090b9a129a77bc7b50675140e28186fc9deb058c2ec4ed3817e05841008ed285f70e147604005801e001417d4ef38a3e4b4a769c06700ca3b4a778c3a725513bbe08f85469ddb0e643e94eeb80ca11e276ec06520ea18ec8304edb9db63b7276ac0cb00ce173c76a85cc9dd301a40338065207644240b3915c9dcf019c772c52b0add3b7676e839500d246e4033912b1dc63b7405f8ee5040245fc0b3838506b221f2772c3991db93b8e03290709dbf079c8bf4edda4163b6e06580670b9e17343748ed58a6615ba769ced11da6400c033806502c64032769c0671da201948124ed19da2059c0b490c09da3432c0b290fe9d9f059c8b64ecd817e3b2e1d382009d933b248de91b30c6a46fa764cec9246618dc91a4ec98c7218ec9234ec38fa2219a760c06900ce0da248fc3ad123d3afe3da833c9d7b266444281e712d93ace38e85a11d63168c21c4eaf8756496a64ec06700ca445c829816722cd1fbe03486090c991f7637087dd25a51e5e28f92d30bae0c7c4114785823e2052004c2d700111cf639e844e8eaf0814171844e8e7f251409f4683808e039c04045818b024baa04bc48d0d061cfc3f7400b873e0ab404b81990006002c64e40978f0a4cac9fe87570f2e001404b419f8aee067a64ec2d519393aae0e8810302993aa629a8ea787fe1b22752c1d702993a862ca849504c107c631d866503e13a7e1d681c5053a04249754e9b89ce0ffc24d4e9983f63a2a0ffc06700ca07fc0c44e9780ce056401280ce9d2b1b5c37b4e938a5639fe37886c88d3f1a7c3508e7e9d1716742f8437986f2268a742c609251d2266315928f00b22262741c6f10ad13a06198812d069d39d6018924f0256153a72ac3ad01560b3250fc41b085a00c216fc01705bd285e3da833e915b22b418049fb811a024412482ce915b02340488311047a0b2a3cfc07f051d0c06180879f1159229633b895e91030c7c2b0430191020c0445289f791a227a63368a4693c70adc84d48a5807e1c9c7288727114a0e9c3658e83117a237692d88a09187278c4f485a913ed229645285a5117222fe049808f0b2e162a452ce65074e155c01f8727056a031c2e783e303ea0244047914b07820e7c4528143222122e645c89fb0b56283245cc5a70b66287a2f6c0c70126023c35c85cf0b1d12962cd8e84860300fc18084a50bd922a60ff83e88a1314242fa46a98d521d8c2a045ed9102024450b82952399129618085ed03ba024c04684a50eda177427686731cea229e2d184c28bdb031c062801d011e17b4450c6731ce9129642a92511ca90c0601f88a906021292256c2450c55129645c86db074e220446184a50a423a2c2cb88be894b024c046808f0df6213442a830b0eda3a042a1854103ba045c2ee81c70b4622dc25684a521550c064548301011a023c1d381c7022e04ec92888a70a0721343da811c8603167c51d403f9d060e54450803f11ba397445483930712140c2d088a710e60c9c45c811f0601140e1c488a7072621cc19386db0a0622e4747c11f1d0d140e1c483930d9e0e9c281835a9d17024c047851d0a42163445f4e87a7b60cf2740c08d011e07140df8597022e281c45f49418cd6233246ec03f1cba22b21dec241059500fe1ca88a1007e0ef44814881874e02340478e808f3f19b44af43bd87260e2446e83231102023404783a724a221343da833d022e047c0e385a1128100fe1ca88a1056a0234048808f07260e241d3835b07b23a1c72a8e8b07260e241d3835b07b23a1c0628093011a02440138e8f007e0ef415b907b06b242421ded10b06b2466201fc26f04f618c40e983bd007e427c84c90a31ffa1e7c84e403f8c620adc01f904123924714069840123853a3e1c4866d1d1d3a1e1cf82951d0e249c747c8f527b20fba745d08321f244f41ac82b7226e09cc8994e89909a1ed41f74e87811a023c15882ab21093a16049808d0a1a130a741c09300813a062ce81fd038939d633689c0940f14842a149d98126023c2c98e74914325944958327074e024c0468025002a023c1c98389114223e41ad83db008227640e3813f0d9e1c724ecc5a10b2e27645038521023e39fe2a18e7d867a39ee3b8880686b702340128015011e0d6c0df4e79811a02441664e758a5a1632738c08d01220b3a72cc3a91cb139761d28e5c9cdf0e941664e6b8782263a733c0350803134c2004e5d811a024472e4e659caa22a2730c8a70cda23d272ec3110599396611e82ce93cf1b444f34e578ec6) (q (ReplayFast.packedGroup 6 0xfcc23592131e3a01b21f9c2e302d2036c02d922723d617cc40742c180d246c214fcf4d08b6032c05f81ed0a36128c782800902d2036c01b829f08d60b0485a429f9e9a116c06580bf03da146c2518f05001205a406d803700d20a7c84982c1907a3d0a14fcf4d08b6032c05f81ed0a36128c782800902d2036c01b806d0e8e4e347a1829f215e12c41f9429f819201a4032802105420a7c160828887e705a406d803700ce016c03687450e8e4cbc991938d1e8641f4858909d01fe1e4c1ce82db1e8a4df41ab8e4b0a4a0fcc3ee4f4d819602fc22d81ed0a363c147a4c4bb1e713c8690b846b246d1f6e0348f2083db3c14004816901b600dc0f687db0f1907b62e98f05001205a406d81ec9e8b022410587009e87035404c4f3f9c3627ca795c5a114990d1601180130b320d1278dd28f1e2b1b0c2a94f1380d23ac6376864c881b116c20647ff82ce1ffc0364a238e5217c24d7c7410df9177e40387710681052e2c5857713c10026004859d0295083e3a085408297052c004845b019602fc2d1851a8297002422d8023002626bc1128f05245611a490a854b1d610026327806700123c54233912d08b6052c2ef8009000e083c78a846108ce3c6c78485a51c3643d48f98f13144649ac0b391809e3701a48dd4f1580d246c403391230bbe47a40a585df0012083c00385a51e2a059c8738fc522e63c4c9354f1585ae002406e814b03b252da511c4d900b607642ae886d01ba0b5c3bf8a230e8a000c036420f88b6032c05f851b094601a4033805b1e2a119c79e91f3237644b425884bb01ba0b5c0ec923b041e42fa78ac45b019602fc28d84a300d2019c02d91e9224646c479c80dd03b20b5c25884bb244a42cc107ce4b006a1d4404c40098bbe052c107845b019602fc28d806900ce019402d904f20c2404c81d84d903b241cc22f863920ba12c425d906720021e5406b8008841f052c032906100ce404c2ae8069207639b43fc85a5041e3c4c70d90730c7227b4325868d0e393c4e38a81b50bdd36be396871d07aa17ba2efc0650bbe401c2ef8f14935f083c79590e68bbf052c2ef864f135e3c3c38a85a51c36116c06580bf00d2019c13e81b50bde146c348864b1b5e119c8dd912d248a157431d89ec9b5f01a40338f390962464c8b99123236248c491284dd05c63c6a4d7c0650d224184034864b0b4a386c0338065202640ec76e855d13d922ee23292048bbf22ec3274225844a177a45dc8bb0e220f9c34948bb88b622ec3108daf1e7a3f1245dc3e70e39193e2ef85e1844a3cca2efc065251241ca112c46508ce49020a5c45b0c9e052c11288bb08ca118423385df135e490422d846508c2177c78484670e52001c38e81b51e1e01a4033827d232e46048dd912d0072036c0b3806d0e8a4c8c34892450c761d5a2efc5e1243a177c90d49af8c9e052c11288bb135e06d4233806900ce46048dd912d23e6274606d8167039a27424d7c45b08c23c2439489ae9e1318847d949af800e1c7245dc64f0296089439489af000e116c9158fc508d248542f088ba935f052c112922d00d2019c2f191f9224646c48b980db02ce073491789af23d2274616b94b6935f09f48c9803900d246c4036874526461a4491888c98c6e1d5a3adc2db26f908960a5864f00ca089483080651dc61d6c22d8e6d20de117482e85e10e5222ee78985f48bc3008c009854b068b166c21c422580ca415c0a5864f1dc626bc03290611e5e01943ad85df0bc2116c7368f3f2002008c009843b20e61d6c2ef85e11e860d141d6806900ca40ec83086390bc640a406a808500ce404c0e688bb13a21a44325907504fa232447782e309b640c411287a0917701a4032903b20c218e406a808500ce404c0e680c900420b5c45d82ad0542411a45dc05b11924d4c78488ba9e870194736871c9e7f004c726871c9b5f019473649d180ca413a3adc0cb00ce1d6a4d7c50d0295232e9cc92a48c43008c00986cf0d9a10f21f3c0cb00ca008ca4a862107cd22ee22388ba881b36bc4d7840d13a1101e43f8251a7b604720a5c4070296094431ec46508ce18f478b8a108c7b01a431e91ba84a309440a58edb143201944658a110cae41ca465c0cb1e32173c771463d9db6286431e863b0dee212c4658a1c84a3101c0328f3f04a23cbe82e845f20e509460a58edb143227340328f3f20e2101c22d80230026100c21c825125123cba128c4a300ca12c4833806900ca40ec83982510c72284279fc14b1db62864203846108ce2734797cf2f0df93cf62338461243d3ce690a846b245d101e0a58edb143248bc203865714213cd642687b525493cce915846d245d3cbe426830b0a8d193e873864f041d3cae23290f0841f0194803420d841e08343834f258e0e212a77fc06500ce3bf60ee818893a71d0437b4933941e19a450a414b8ba6052c032906102963bfc22d8edb019602fc034806520de41c481d8efd0a36117c31c84a320ba12c48338251147224cc792842f13a53bf60a58efc9e5318243154f258cae19645104f238d861adc2b74f2180ca0a2278ec5f30e893c6e045879c894f0b84a5b414b9dfe052c2538f17080d3c663768ee69e2f116c06580bf08c2487c92092430a36128c25882512475129e2338407819648b42e786ed1da9052e78a8f0f1dfe116c25380cb017e052c917846b080e) (ReplayFast.packedGroup 6 0x16a42d58dd29e2f15d4426475f8a82157c22e85d68bc314dc36445c58bc21712328c5210ebe19426d0ce231c823684704844b0b4e48b2627c53702aa313a787c0e501393c363348d269e1319a46a54f058d561c72780c79b25560fba333c5ff0cee199a76ec3b319e13b46207928c9d9b0c441684eb3819200c2757c1410ac1274e4e9854090b70e9442d4e9f9e6a4942403c8070ee24a92749c6390931238e00488e29c9709043174e49848218aa2efc5df0a8d264e00489929b0b349c4fdc6691a5525063348d7e910f01fc0c4486d9bbe19a46f04869a57e150a16ac009134e19a44ce409789ae025a0f8c2d503e120f62ce8e9e80170b6400547fd84861ff205dc1d30175026e030809a906b0184724480f81be36121dfc1d7077d003606f800c8e630374398464f8db2193a404cf3d1e71067e0ea819e8fff1b3c74947dd8e524d6a181c0e10605124626984908f2b018c3ca42e3952a0b8a3dcc5a31e01052e1f3814a8bdb1ba42f6439d80be0e723c9c3a913f51dde3928e508eeb19cc4a0437982620de23b7c755129d1d5e14186988eab021c044879a8e870e6493941739d0605ca39ec6e725411cee19d86a70a811b8606e8005800a1cf2327c51f0ac518f676890568c4316642a745e98dc21b6436f8e408bc3178494445c58bc241ca223c035088d160608985808b7b14b42c445b78d921f542dac6110061126636a92590e4111260fb81fb0b8a0562223c0d30f71105e27285830b990d7e2ce83ad12a90706083835f03810f6e108826e87ab1ccc3cc406d9e4a1be2004c06700da00241ea846722590f56033806520250b062d181c884a7167c2a942258a421502107c3db10a907fe290878883731d0c39040d581aa16d20a5c62105810266290820e801301b4112806d04a6002404c814b08ce46042e9803703d9052e129806d013200240b285e31c36052c446855d07a9052e004811704a607fc2f18e1b03ba174c036809902ca119c07f85b700b60f540ec84d90aba06e40a5886d12e61ddc3ac86fd0b7216f442b877d07a60edc1dc83b301ba105a1eac06d08ce490a0a5c55d0295094e004809902ca01b42db825307aa16942ae8e1b029622321eac06d04a6026400481650b6e045c03380651db6227c0c483d5044a3b6c22d84611e12119c2328007019602fc034851b0b461c748dd8f170d1a28e431d924487ab0f544c38961075e0e0c494425380da094c223863d0131111e2d2855d1c362792129c45b019602fc327851b094601b404c84611e1200240b2846708ca001c08b806900b61bf442a876d1e7a46ec24c82c1247642fc26983f104a61772171c0670ae2032c17143db8eda1772171cc690b99052e1cc89f28133002407f806d022e116c0338065029602648148189039a0b8c2668449088e134c8378897111a051c8338f190ede1264444938d20ba102c02188871e8612d480042e382960194004811700ce02640c4902900d240ec036835910d207340328e6d0ff203fc22d805b05c64cfc07180d520de17a480042e380d2019481d82d705c6413c83a86910c9d0266036822508b6032c05f800900da052c1ed851b094601a4032903b01fe16dc39d9001007a1d543b78775271a4bf404c80d7209e1a4483a8edd04fa1d5c818475580ca01a40ab903a8e77019473687f908b617a61608f2e87b701942f18e1b20e215740fb888c8297019473687f90b6e01b4004811708b602fc0b081632052052c82e845d20de0f6c10085e90bce178c2aa8e1b20e215744e5840b023e26c475788e687b70f6c1ea81fd019602fc92d851a8297019400481632052058473687f90b6e116c05f80230026052c1008ecd07b63aca0a5c45b068a01b40328009022e05840b19029029641bc39d80651cda1fe44aa473b899a019407f80c900b600840db81a9075a400481082a101b2074405d90468297019473687f90932419c39d83450bc649ac70d90710aba06a40a590208e77032c05f873a8ea3019c88d473b9e1a146a2f9c3591221094e01e808501fe07347a180d50eaa1d449a187030efe094c0a245b780ca12f678790568583032c05f80130976146c7268729068a1c72118c73b046106e60ec855d028d01b67828f0f00da3c1400482c123d2116c2f9862100da002478281b900ca0bfc22d80cb017e004c25e8f330a36393493541b98f26045c22d8f33216612640b280dd019602fc034805b2362489416b85b70e8a1d1c9c681b90fba48b224cc023002612c424c8c6908711f760ec8e4a8f27019c89145f39e723c12160cfc5022e116c06580bf0046004c1608f331e72146c21c843b0bce153c36183f384fa18aa160cf330b460fcc03282ff0d261434766816100d2019c89190b32362034c16043f387e612f67a48f32881b11ac7d643f388b602fc00980ad075a0fcc36786cd0c4210347d643f380ca0bfc22d80cb106a3cca036c06d22e50b060eb84a680db01b4327429f8db220242af41ed839a036c3ff406d839e3c14004845b019602fc0f6851b053e0b041f984bd0b46128c0b480db006e019417f805b0e3a1a4c346879308d601b43a28747271a3d0c85390b7215e0b5c25885f321611e4e0b48037216a47ac7a193e70b6d12f608b871703910fce06580bf08b6146c25d84b5097a3f140b480db006e019417f805b0e3a1a4c3468f2105c6))) (q (ReplayFast.packedGroup 6 0x42be36d90ae9403169c50091ad0fcd41fe338907e8a8b39ec2a245b989021ce42dc47f38dca1fcc75351db8646047c19e51d7a12638e28eac5a101f134c61cc92c2816f16a405b4ad18b5216ac56846298b5234c21c3c3870c51472e2078224a39305dc0bd81c2a38b108c6dd51c389ce0ff4a4047e78fce4aca8dfc1170a8d46f62d385d888eb1a7413f8474809f070c0e2804f027d46d606185ce8e6f1b6439b51ad88064bba77ac8151dea15827fcc82510c63fe28d3c4e5091d14d629a86c8a343079c2ec519d826e09341a74a35946a4a328ccc40b09e64ac41124ff98dbe16ac7fc5189872a21728c1c053038d45e62cb8440a2e3287c9475027823e409a8b6c5a3088145a6272849aa2cf102c946426584ca19323ecc38325c11bfe37f87d908294586377864ca267079c1e94fdd8cda2c226d2d2930df52dae6d286730cd62daa6d2cda50cda2d426e0cdc11fb92d3e5a7865717252e0e00c802f08712df6026828883ff07fc5be866b0cda2d524e9d1331705135e123862e83e3480490784d703e11a8635386a113a542ae2d1801b014e10cc2634f67a156387a6c7c4e1092a12fa6c6c9a7001219b44574d83801222122ead241230217549214d73957a363c6b98d8d1ece360a0f8d20f23f246a48f091cd03e248028adc6d50db61b5c6404a01a7ae169c5004be797ce2fdc2d38bee97cf16ac2d48be6a2ab02f4100835aa2a7023c04681c6a2a31b6c36c8c2ca29b08040e240e98386071c0748200898f131c262514b85ce0a828a3c3f70935451636a8e86a27f44fc335866d16c144fe5cb86731b9d44f613986289fdf017c9a84dcd9fde373289cc5ab1d863c1a6ddc5a11b7544de0fc83e496fb2df43398db29a6316ac69851358b663c1a899c66d0cd62d5a898c5ab093144be2148e84a253088c9cd457f832615fa3e7c7cf07a5449e1ff928ea2430fdc24f4f1d8a563c7288cc6d50db632127c4cf890681444e63c91118cde3142886cdff0ce22dd26ddc1330aa92e0e6dd86731705442e3388b3ea20f18349474df18b5237c2881c6ef0c221b226fdc5b30b5237ea87fc1e721e143f6040828ea1f713cc2eb4f1b82663c6a87cc1e7258d43de2cf842f0f4d43d62d98df8a1e3292437d50ef8b2614b42a68c6907ee015c21d50ed822e4a92875c60d046e18aa874c52d0b26153231fc5ff0c7d439e26f90e589ce1a6286fc66b1899437637785b6a1b3164c29690d580b201542a950d18a462d8a866cf3d093d432e9498924a00b0bd480250c7823e150a861c11f1e2d43062ce85ea9ff31c847fc85d6a173103c2a0509b89be426a85bc3130fb942d602c843c95ef19b457b50b18cee1b7439050af8646210c96c50ab8cda2dfa5ecc66b17b1429e3358dd09b6319ac6d8509f8a161ee284ec11f0d3d426e286848ea13319bc60150958cde373a849c66d1719191e35586af0c8d39f673e8546a12316ac390463f8896195c31f4b0b8cda2c2a31fc6fb10a61d8431f50418cd24102842c66d1bd9420e6958b898cda2cca4adc62f0c5610cc4ad4b6796ce2e243388de696cf2d9c83fc66916d53d7e7af8deca0fb4fac34e4765a7f61a723afc76d0eca1d8c36f851f0b561d7a83dce430cda2e62403c807102941e63368d62a0eb1ba4960506d960219b460550658c1221a637788689f373e6c928505586464f72820c66d1675409e73e87848be314342f850259ffa2bf4806c671180540160ee83d293fb0c744fe4fd99fb22f22801c50b0d293ff6334866d15f53fe627686750d293fd6276869b8cea1a6a7f9c2291d4f0c8c19d43fd87fa3a9a7f7c66b0cda2d7a7f4c7230d293f96794864b04e21a627efc2231e513706336866b15e91e0e3c1822c971319a43368b6696bb3f7c5c486710cde2d725c4cb890ce637026e6cb950ce637327f1c4e70d293f7e33586690cda2d627eecafd0ce62f7a7e7c3231f9d3f6e3358d0e9d2b194c74a486984d6193234fc69f10d13e961898fa49fb319dc5e14fd79f5e38da7eac66b0cd2370a68bc66b0cd2345a7e9c7630a8d3f3e111833a9f973f0c24d4fc79e7a126a7e1c4df09ce1a6a7dfc4df09353ef65ee866b18053eee95f85449f6f19bc68d4fb586261a727d8c5ab256d3ebe3378dcc9f5b19ac68b4f2f9e5e302a7d5c66f17bd3e9612082c89f3f14840364f9b86464f527cad24f0a9905ce0b985709f270c441438289072602027c7c3a51d993c5e78b86fa9f1b024c927854d0a9e0fdc09580309f134b6c37e4f7d8b3e3df27c3c3130d31131ea408501098d3e162ec92910ded37c62d58df09f03167c21888509eff00244d64f7d885e15327bdc009135525b6004896c934f00244d34f77805600b415380cd290128064088a009eeb045c08e479b83261e6a7b8c5211edf02ac1d68f6d90921bf27b5d2eb038d0cfe191833e9ed310943dc4f678daa3d8a7b2c2ed0df53d8e08f885e9ebf19a46f44f5b8d4e0cea7acc31305a13d5636d86f89ea309ac3254f4d87fe5202424c5a3109a2154185876d10913d262868f458e521a52036c5ff0dae01b2415c59b0e5220aa7a1c11d25b6249279ec3ff07ee4a3a10fc21f042618aa79cc6c30d6e15a279ac4251d093cce201928e9e5f0edc5d048698df621343da830b10d13c969ea86fc9e33182478c4f218cd2301278ec6e90ad13c6637386469ba7) (q (ReplayFast.packedGroup 6 0x4af294bc1a1252d0a8e17382a29cff14cc73f5363a64e1c729b0d313263e1a5a097c017025e4ad2161d12b2372455c16191dca48f45248e6924721c14d7e82b914923524734870911b02ca0b0a861c10b05353c0654f8aed14fe29946edc2951e012216785888495b72fc46ed90c315b54c9e99381c4a19f0fdc01850078b46165c315862f0c160b1421c805725693c2e9ae90cf1e16401a9aed35d202605a4880535d82c60594814535b98da089462e50a7a14e390a9acd49500814d5e0ac836ea6ab019c01853518a421aa2923c2dd248d3bce426884b0f6a0c7c9a883ef17de2f946038ef317a54d4667c8cc919563bcc66a534f8a1a27ba923c39f248d2c7e2d58b1e8f23460483991f3225a1e448dd5331992e195c6444b99a6622e6267fccff075e321a959cc930b52324260cc3b70e3e30649598c14a55b4ab41f75079a0f22d02398d07123ba47c439891b8829347748dc915722560d640a443d1a2fe0f448f84c2f985e16a46185289a5124b7a9a6c0cd26d54d2e10b80310a360324871534988be41829a2c59726894d1e905871f241d4d1629d81a1267e4d068b4858ca67f165c95885890936068410b4da18b96368299ecfc3091d35ee91785d5225a15746bd53138d3a4c4c34b4d6d9b3a19ac6b652f183724af49878e8925e130e66118c38a6772f4c7cd8c448bbf30342ef8deea673069c0c44c1187663042764c6d50df606e442585a524ae4c6497f46298c523b246845337a41e48348e691f924020fc431a8665012d4c3698683b325e14cd63368d9e9bdb4cd46f68def0a42388a6f6c6fd109a19b41858ded044a3882983c3af052a3212977cbe5044a2fda7cfcf9f260d4ba68ad86f9109a4bbc96f52dba5b64ba2663cd2d0766331a65ec5a90a8232f41d98d22a66b4cd43368e42a66b1bf4426830b0a824212999c36f021e1b22998ce43052a33fa829c46308da414a2f0c6f10bc14cbe31586c506912d3e5a78b98a65b18ac362860b0c1a0d3c994c12900611ab634c84a30d3a1ca4389870b0c56256c35692092402473482b91e1240a482c2e281db05ba022c26a805d01ba0272904d20909d206842e65211865e0cc40184df5875610846fa4b95866648423d8c0530f612bfe5ca8b9116562bfc5b685ff0dba0c94354461197322e5c5c985ff0c214c7e06080c30d154c6629992b096ef2e145c085a716ed4c0e98c868b2606085a98cc0c9260600c298ad2450e3e490a989c4e30a35484619a8030a40f138428d50e38d161a62407d1ab23f6481c9089059101e438a988c04112a94c3e5f38bcca61b18a4682530b8b9e13a42708698a41313a410c4d6f9b3e19ac6b74d5f909a212c3da830b24ae4bfc5da8d5107de08946484cf78e421b7467b83b31abd06e636a81b89beb04ec9844de38b4214b42c681ad18d1203e31c8037101d30e664d83c11871374e2d58df495a7374c5694dd98df6378c426830b0a8e37742d38dd889d700c406784eb0b9606842c64fd99fb20c9490453099d020d3c1978030a60f126498283c124114c1661b86771869482664c8677192d3f667ec8bc49f3f249442583b3076e495c61090b1183d384638f92089bc738b46f18e2b1c2238bc3508f9ea607053c1b4530182760d42505ca1d1416169c4fa529b8e420f0494d52ff99be1c8297ec5a11ce925562ce89549b4336847174cdf876e0ecc60d85a918311f9e6748cdf0b521f9a944cd0d1a3e102c697527b99fe3c0460640998dfa49ec04c9288a5f702ac45352f982a60da2223d057088e42b297bc13106a14bce74186f10d8e0daa978cca10b66327a60bc3b3076e305a96dd2db12494bbe18592ed044a31741d78cc8a5db31b41d78ce0a5d33544492884d06160894a128c2ea5bf359c6b08d0d1a5e352404c92dea5c347841e8916a9bab0ebc5504ad39baa16cc6ed4ad195a22b6c2d98ad29a7f18a469f4c23876e0ecc6114d51985632361e08c8c9a8f351c2d48d50a5b70edc42683b3061630541128c18a5ab0714968c0c304014b1e19a836aa57f07cc06752b78b46131295ad2eb037d4ac62cb8586a557321c622865719014a861928323183546666448c9119164664646529d840206fa94dc6291925252e4a585ab12854a6674489249a7f341469f8d4d1a6616cc22591fa976b2efc5da8bbd176e2ee42d49198a52f14ec2c45293977a16cc5dd52918dae3812945cb9d07822e92944cf2517c949ee7928bf6892749ec277849324fd4a1e012925aa50b0a6c2b75279801222ba93bc725259149c61118284a4df0a347238286a4831b7c920526d8a2611e2934c281031149862d9926090bb0e2442e526583ba169474552618a464a6292dc015027e454a8c4c1fd2311120e36f84830e41496637389fea1a3030c2e8450f8a42434227fc50f09fe033a929c623044949360ee8a48a48f04049fa51ff8cb22ed2308d1ff16dd183e37686c90b6b183c2da42658c220992920c31f0a4616cc2b0814106e512be2578b648907120c2b045b78dda16da77ac84d10962154185831f0eda3bd291ec0e3013948d61858ff8a467142c97152318e564f82440c88110951fce11483230fe5485e11a82430061484e377826b2407183c32651ff9702148458090af162d47de1c9885c8fb31bc43ec51ef8cda355a8f3cb8b0cda38da8efc117102946b633886691729) (ReplayFast.packedGroup 6 0x91c21c802900461cbc9c480b9144707ec28380ea817316742fa85ef017206fa397c7290b3a07dc2fa872f0bdd18f60df863d03263c045118aa115de299c6ed8a8094474af44268c0f076e1f461d98a8283570c74727830d063604bc39482c50d9a3ca431586bd0d8a1adc306895506e209bc026805705160e6c0fb81bf035626fc0c441ff83fe44fa2e1c59d019e141c2e18a2283ff373495e81f3909a07fc5b541ab83ee16749ba92b4825f0b1455481ab025e41940f993610e2a34fc061931f0d321ec43e387d1271a071497590e52616351e37881530add34fe097906503e64d8438a86cd03562ed45548e4f0fa208dc15f85b70706326c1c18e83240e1a6427492f904ce1a2a64dd30b26ce4834872920b169e351c69f47d1a0ca4d8438a870b0d9a2ed431586c50d6e0dc40268057051e0a240e4838304ce438a0f9c12f20ca06ac18e8e4f054607cc313827f04e209f444c82608b6f08049c64261a41a47e48e690ad20ae48048d484d308ce18e406982db000907ce186831d06360b1455486cd0c561af436286b706e20054009804d00ae46440f9868f0d163a6c6b392b1271507ce067938b25a2326c803412f83560b1455486cd025e2ed40f98223048e189c11b80fb0872226419b8029008209842db930b21ca44fc6af86750c9609cc9a34261825e06ac0f9862711322aa43668bb500820b1411b83370d921bcc123843900520a9411182ed21ca159c13091e1240247e48e6911b0116018c26982dd03ae1f44068931f26a61a6407693668fa34784727920726ce42b490280d926a509862d2822304e60a04130931f0d3213b489f8dcd257a21543e889d284c31694130920705e6171433a8d6f037237320f9c6cd176a3ca431586bd0d8a1adc306837126c2014c02680570e2a0a3c14481c9073609bc0f980cd05e246625dac3a70e564c4c34e81f901da4d8a097c1ab058a1b3418d831d061a393c0978223048e189c11b827f04e209f421c8899066e080c01487d504c218c43258691215a483490091f920ae481406c8e6684c303ec37982ed04c2033a176d13f1b9a4af45da8d47109a461c3da83ef1b8104be0d582a3063a393c18d830d05ea0b1455486cd1e5218ac35e86c50d6e18341b8826f009a015c145839b02c20bb474d868f0d22359c95892eb025e07740bd85c50ad24a22176c39b0d6e0a8c17a82ed200e1c540e4817b1e4644fc6e68b2f243a0ecc5b650a7a30a441486983bf2315401e6b386952562137c28d42ed873605847b587151ace4bac09781dd214d06ae38981ab05da41949b042ed835644dc2cb871315520c7418682ed0c4e08dc15f827f04e209f486690070d2245846b38e830b8a482c9868d6ea00f1a543259207241e46a49a3920d2402473431b86651c7d0bb618e8e4f061a0bd40d58353226e165c38682c50d9a3ca431586c50d6e18341b882a1009a015c80386910d164e2c2e292b525d60e0c92381dd05da35b2803c7130d2a401c28d92d1232305841c190ad088e47341589190835744dc2cb870d0e261b340d5869726c219d47948223048e357c89f41aba26e165c38687130d9a0c740d584390c1618ac111827d227e357c33a92ee9abf0b1421c802f066e0dc436984031b9a357c95e52ef8d2a481c9a3913e83570c74727830d05ea1c4c00c8247009a0a84794826f1ace06ac1455289858635b497782ed251106ae89b839b02c218ac35b85971e522aa480381dd0356429e0bd856905864bbc94482ed214d4bbe6e98b2f05da2db289bc71b0e260c6c89b931281f7238c7bd80091f36242a006c639001901ee03d80fa9f631bec426830b25de3e6c9ad4df5886a37d27bfcf7f1326002475e89991f6226529cac5a122a604cc8aa42398c1a08e43155393a7d24e3c324421f843e0a9a9c8c6c50d6e0daa9c7c689054d4e360e481c50212340a871d2d10f8e438a9c5d2d125694e2602b813e9c1f1404a4e4dfb866a4baa6e9cdfb1ba6383a9c3c93d268a00c26b3d2070d2a13a43454cff99fe359a9c2d32712a930661d98c18857f0afc15380c1019a0bbc8cc537d8e5207dc9b15291891e01028ccc51b0d313246306862a976b2ed495e884d0f6a0fbc6498c910b52466229ac6f10a6917a62f49290a6f70b3c1688309054d4de609981f70bde06fc2c0854ea6ef105c2b843f980ae06bc21c83f90b194dd62e09371035217ba9b8c5c107414dae3358b30a67b4cf402052ad826631a28e0ccf90cae32aa8c3c6730cda32d26a3c3b316ff2ca43358b1a96db19cc3368d1a8d431a84305862a95ff2db45bf852115fd326e38a81c8978f2f1c6a38c9b255a33da4f1d1c113c6461a9b4ccc70fcf0ecc3f35367a39a478415690ac965f4af442a8b03165d463e98f8698a29b02f48a650cf8126433a873d0a11e7a45a4872caa92562439c7e350a19e7a127ca40908f8a024392599c70926cd0ade15b91c721520ac48c742b796660aac15b90a09667423c156918a96070edc1d98b02965f2ccc5978b390ebe2cd29b3cb951cfd48865dc82251779487690e8b6a895312a42c58ded89c2173a682cce1044a3322607c7b5174a0f041f78b9c974b2e947cd8c0e8c5318a468246a1875618ac31786c5233a10e204ccded01321a845b7521da57a21543368ce719521d7c669471fa43a1c7c9104ba3875e2e8a176d13f05da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e85e91dd23e2455c06b800a81ab18bc315860b087100f687586cd007a03542d08221032e3a143048421033a1ca434b869d0cea1a1c28c934f1f8e4de411b9311054606d42f785a505da4bf4034916103310bb62e181b9227d0a8e11087290d3a14649a780810c123ca431886210d7219341399057241a42b490091f901a6399a11bc3a703fa4e120cec1971e52088c01e8e850842182411085a101aa43ac3668bb5033a4bf4034916101f5067605e93950e2a4c4a0cbc03d0442168406a90eb032e1ca434b869d0a0e067494786c30c16154c345812b018a3aca0cec19701aa1ca434e85070d2e00f411090eb08421a2c06280c925f9065e06a90eb032e1c549b041978d9a00f42d080d5033a4e546c693610e16088492782370c5e4a3c2a986c50d6e04ac0cb42378d9a00f42d080d5033a4e546c6822108424bf2110c43509ad06761d3872b033a2ed206ac03d063a03547428f290c1210d47278223046e09fc138827d04410986348864a84430a8c2d0864d0dde03ec7c68260825f06e47648c2f07822e9206ac2a301aa04bc306823704c60ccc110412f86360354162803d0b4204bc394843508421b3417681170256152410b8fc7262206d40d785ef0b1a1694275803100ce174431ec6f10add13ae27585c394a625942dbc3b3131113ae89f81b909d60ecc452895689d71b544708fd91d0d0bb606a82c5025e00f431086b90d861b1c315827104fa0daa162c62f251e09c413e9390825f0354151830d063a0c6c01e8421086a13ac1629395025e04ac6c68b9505da00c2275c4350842031c0658b9505da032c2108435018e4bf219bc383029e05ce1b482710c561b1435b836c825f10d421082a3063a0c6c2d0939502e60e0c7608b95025e0bb6306823704c60882097c5a1086a4e542108e7482031a4c34784ea81ab00f42d087a701aa00f4210827f04fa080c366810112aa0c7412380ad04e208dc11182a3063604bc09582171f8e0982097c0ad0b421ca49bc8a95025e06a40ae935e8203035411b824704460c3418e831b007a168407d8101251e1b0c3058553025604cc10b82ed0061040606a8223063603ec11b8247061a0c7401e842102024bf406382eda2aa0b16345851b12b105ce05682010391040601e842101aa088c07d827d04fe08dc123813325fa0ad40c640d5861a0c7418d803d0c5e18ac21a86c30c1a09bc03b80b98736020414540778b421fc201ec6cd155201dc88384d71d0a18bc94782a504461af436286b70c160354873810101720d4c16281730e521a5c34e8675263e141c34580c501920b4c1338373032e4fdc08380fd268a055408580810ba20bb401e913f1b9a4af40dc884d0f6a0cdc1d983f9a30e2dfa19bd29307de4fd2176d0a923c6468c8f991ed23d247c4827808509a6117c31c81db01a651ba0b9c07709ae3a1406a82c50d9a18bc94786bd02024d84389871502e616dc9c680c121c50b1605689ef231d05ce03b8e8501aa4d8438a87130d9a2aa488384d70c5e4a3c30580b90d7a040487386b70d8a0a941c18ec1058a049c10b8031011e02340e2821902e6326a162c3831d821c543899153032e0a760a7836c81731af408086b70d8a088c05c87290d2e1a7498f8507269e1a2c06280c905e2065c0cc81f7024e06fc08581ffa4d2062a0ccc39b24dd04061d3872b12aa4d8206ac077251e1adc362862f04e209f41b58077251e1af43668aa9220e135c31782230c160c6c05c895501aa0c74056827d04e209fc1528101027e4d148668260820304bc0d491f520ae48348e690ad21c24524069803508d601c41cf810103a606649908746825f06fc861863c81ab01dc317827d04e24a3c35b86c506d601dc26b862f04fa09fc186831b251e182c11191071d0a2aa405c859d0e5207dc06a8127042e1a2c34a818f0bde019c15a895281ab07dc0c840b981f60bb49a2933f0136085c2e7409b8b2e4e1a03bc6cd058a04bc2ce87290172439c34b869d0a0e01dc832868b04ce01044aa809b00ae04fc0da83f9070617bc97c85d0813702e409786cd21ce01044aa859d08062aa406a81a90b1a07fa01ed141211244ec864803d0135035605c8077025e1ca434e85070d2e419434582670cea1ec423f80d5093a0a241118353058a06fc0c992eb21ca17042d281590f223c2c78081b915d6195c56140d582c20e0c0fb80d484232e6493d40d5a15a4b848b590e126ce00f40e780d480ef04bc39480b90d3a1ec4283869721ce0b1455486cd00ee4e2424e829d07360104146828f04220bc431383370d161914364429d874e07f414e4077825e1ca405c869d0f62146428386970cea16741628aa90d9a4df40fb870f0bde169403b811700ae10e4017860b066e18ac36482230da644fc39088630f6a0d046e0407783ee1ca42ce85ef0d9a4df43878449058a06fc04792eb019e17043448076835716942f740778de6057c0c58189050201dc31586c506e102e6224812f058a0c740d58e4f1132170c3879389017111260098023087102e62e1830d063a1ca42ce86cd0172112431586c50d6e0dc400a8a2288930b14123827104fa10e41b4802902b2112497945c3861a0c7416283831d82170c21c80290e5d170e0fb801500ae06fc2e192ea91331ca42ce86cd0e3a1af444c804083570c74727830d025e1ca42ce82c50356) (ReplayFast.packedGroup 6 0x168c25181b1032618ac11186cd01a2084404c833710d20e6c1768fa30da61b2219bcb4f266a19b432b8e3e81a3172c87582a50d9a0cdc31888690736473488d920b1f464d1c04482dd03ae1b2434486450d0e47e48d480cf09b2082c06887a0866f172c87582a5032618ac3668217066e0b0e0b982c2866f088c33a931f1c8e08047858ad103723c02161c6990586383a0b9c27d02e5085e1cd86f303ff3e8c36441b18226042c2b786b50de20e6c9bb91cd05ba15c49049336820300c49c4808f011a02f494e407b807a168c03d842f1e3501ee6c6803d046e168c875807b251e1b0c35e86c50c1604040d88031042e05ee0478093043222fa080c07b251e182c36286c321d600f407382370b46131c04680a30062049c0808115029e0544742862f044605ec3088da10bd21bec3368ef31c0e38b42d38e2082f7172c947860b098e02343178e8521d60a940bd915b257a212c92b81ff097e1404067830d058619d40dc92ff253630ba161d34704e60bca0ffd28f0d6e1b1435e862f0d9a42848e1827d268d0406093928f0c16168c263862f0216069c0ff407b807a08dc875841f00f61b0c36281010362433c018808f0b8d06c62d18127252e068408a858d02a212542e7410180f61824875816102020314063868b0b9a3ce40d883830126023c9a392012292482c2bb8a0c8363031c2e680c5011e0a9415a826f058622e445e866d13e1040601e807b0c4e107c4ad86090d6e1b1420190eb054a039c08084bb0a02144406785cd061a3ce415b81b10706099c159c14f06dd06c63088b2f15fd040601e807b0c4e107c4ad81270c121b1435e86c30806039c0d88115029e05440e4810112b219d41598da125be4ba495583af23810ace0bd915b257a06e496d884d10962b4c98686570616495c11292ff1a8504064ad8151024e08dc2d190eb0d9a070c38e91c902f2040435641c98b4623c415181c6836300f403d8627083e256c30486b70d8a1af42fb86c30806039c11b85a321d61b340c9810b0392130c0d881a70e3a0acc1c1836c8567049c1528161077e172c0c5818902021d5c13d8675214e0cdc30882b90566471a19bc3371ba60f4483c43378372337c19b43bf877e111c6438e231bde390460686e306464d42223d36920f10efe8ad86fb109a0c2c40883bf26b64b7c1d78d04877f0cdc60c8ec8866f0cdc7cf84eb03710cde61783c1256507260858127007a107c20180e70b4643ac36688f1214249fc15191c305ea0c342b981c903ba0cdc13783bf0e5e308c6d043bfa5be18a49a382830b8901ee01e90eb054a039c2d186cd0c5601ec047808d0126130c25483bf0e2a088c20185c3088e045c7308f1706821b543db8fd313bd111e06385cd0126023c2238383239a482c9009149073e15dc4a44447818e17341118403056a111c36a92bd1096495c2b8848b04fe09f40c6448b811e031c2e682b5088a023434b800b0cea22e497f929b1225111e49886db1f610efe047809309520104046802502c23dac0e2869302fe06040469367088d07c613a836e82f7308c83c412f861a1a2434c407b807a08dc875841f006218ac15280e70d9a07c438a812f0a7606842e388f10962125483e807a825f1c5407e84a3054604bc2e583bf02f610e69059201229213540ea857703361e1c05a848b07e247e20bdc5cb024e088c2018161070609f4139869d0d2e12ec28085110cea06fc067817b0d120b0c2b58ad31ba6194421c915b0df64b6c32b86a7109a0c2c1128cbd1c1915ae6d085e91f6110e66e9915b0df621343da830b0676337c91043bf824e042c0d481fe825f0a8c1118403025e049c0a8856b06e314dc2b7412f8a6e1c3c38a85a3032606c408884c30bc21b2428085110da61bb4067830d0d2e0bb433a812f198e1f9c5e342a389625204273895883e300f411b90eb083e00c409385a303e214ec0d085c711e2071a0f8c03d046e43ac20f8031024e18ac15285a30d9a0a8c21c83710706053c434818d04ea09fc98181f086e3172c09380fd0b46010438e8371038e070c25d83bf02f605e482b91cd241648048a4920500ba037c05dc4d501750efe0b0856b0fe206348e6911b21c209d41df91a88fe3172c111827d04e60a0434c82c30cea171432686510e8f4cec6d04651a5e2374a2b5c6b90d7604521b8c127021615ac0c6818b04ea09fc0d383708ad709f4139828126720dc221cc12711e242840e3827f04fa042c0c642a3807a08dc875841f006218ac36682a30062054429b84390a0217342b544eba60a0f049984439854a10e42d184c309d61942397d15b1ec919460a88127031510e62d180410e3a049c13e827305020dc421c84eb82a214dc09381a7022a1aec2b7443982a2049c0c443718b46130c0e485010d1a0bcc95f42a38a6e155c0938223007a107c20180e70b4611f447890a10962520493f81c703920bd413f827d04e2139c2b48c4f0326077440786d305da0a8c1b88cc70ca2361a1b8c6fb1eca303c42642ed9f620842151d31520a6384211bc43309ad06761c18ec080f7024c06792bf063a01ea073c5a30d9a0e9c395831b24ba1c7434e928f0962010201ed0eb0d9a00f41d6824106263e94794862f0c560b4404886bd0d8a1adc3058053014225541b8934b003e4bf2056c0e70159065e3058421251d040618e830d0201)) (q (ReplayFast.packedGroup 6 0xc9438341df80e60e4c1be88910286245a039c06722461d440ef838d11d20e0c48b839312ea0b040b082f314321b640338065202641541028039076a01cc89641df8ea2002417982c114321b642ab806700ca224480982fb26ba440478580db062a0e241bb834712ea245c882925503be00e44258071063e04ec3a289cd1032147c42f8561076e13642dd431580ce01941608a191122404c2ab82f30ea20bec88080db26ba002436c886f11d249547438f1710961a9c01c831f00e215849d4831485f7019c03290131122002443780cb017e08041e7838906fa0f644748917222a0d5417080dd05f6431408f8037139a01c463493a90b9244ac18ac4d910690bee0ee8117036605ac84087790f46285a179c06700d24422176c5930e390b0603480670582442476d85a51c36279416080690aba46c2160c2c12596245a160c2c11db6169470d89e50aba050c448839923f10b161db897485830bec48b82c1072a25d448b82c3876e2872160c067223e445c50e863914220edc39e8974857b1cac18b869685772794947840308524a344e642b790c22132152c06900ce1bbc8b086c506e50a8e034864a842f10a48744211a13613ba0ffc0ab256d074e1d592f683930e8c42e41b1875646720ccc59126e1064e2cb929682e71bac392838682931bc4999836f0a6a4d52089c2bb057a1f3a088c315060e033a087c049010104361d487e882034a3c8758a1e81fb0ea438e40f781ee4f0a07dc2eb299103ae3b2869481cf182425640d180fe054c0c640b9a1c2415c0b2911a80171b3400583ab048a4cbc3158389071a0ddc36186bd0d8a1adc4aa919d069e045c094813b0d424a142d180a31efe4cb2051c08f011a4532005c03d001602661d680ab04823d62005c03d01ce002c4b68009135a0ecc49d400b807a168c005850d094a1ca434e831d0e5203aa005c03d046e168c875800b085e065c317928f04461b0c36286b70aa604ac03d803100ce052407d407b811a024c262400b80f600f407382370016007c0328067017e04fc10080091109002e03d803d01ce08dc2d184a321d61854005928f0d86182c1528099014602dc01892971b1e173a05bc08f01261632051c93d1e4600c40838155021603f41cd91f5241a47348fc914921c20fb422f88290086043a04cc03d0b46002c742928f0c1643ac15286b70d8a18bc111807b01ce08dc2518615098e023405186830062026405b80b901a212fc28086830202088c05b85cb01fa04348fa905723f2482c900914900760fb42bb81d50336043e20a87490f0d04361a985cb0d06088c13e827302923a5c10081b105e619d4328933516ed0406404905d269241ca068c2c5214102e601e80e700f63a1431782230b464a3c30584c70d0602dc35b86c50216052205bc5cb073647d49069057241611ac9868746813343ac947860b098e023401886b70d8618bc9a68f39001a49fc1ed819912a612fa005c07b007a039c11b85a321d6107c08080990d86182431380b900164a5c0d0858d092a173c006c1551e45002e05c82a50d6e1b14361810101a2043408785cb01fa128c21c85a30016041c1b080e9001a12ec288929c801b172c2618683036e171405b91dd22ae490c9169239237248fc83882dd03a6003205bc5cb261e35cc2ea930d0221002e08a81170b960dcc222826704ee09ec08984bb056e002c5bb8dd3016e12bc5bc41138b96168c26186990b8a06cc34584c9022646548ee912b20e245fc04482dd0f39044e2e5930d1af6044619b8da0821f168c4788f4d05464b52086c6b70d8a00940858109021a0dcc1b6827b04ce383c0c985a3098617140d38f0b15722aec55b8a01157904364788f4d05464b4416040b9873602e4060830d21f903469a680b902aa15ba05cc39b04de02e418e8286813343ac03d8099054a00f42d190eb046e039c20f81010a7606842c68495096223c494b80fd004a1b340688b330b9d03461cd92052292473485691f9099a021c0e9882905ba036403193168177490c916846720e1026687582a5013218ac01e823701ce01ec20f810101fa1b340688631021a172c434839b2292473490588290f024ecc3ad91a904e209d485091e120ae480402e80dd0175043629b86ed06e20554086839b03fd034687582a5013200f411b80e700f6107c08085a30d9a04442e580d1021e041c08681c9042e03a438786c906ca0d9c8a4920d239a482c8fc920123520e7c2bb863919b5034601e841f0222172c87580990c5608dc073807b020203f40128403094603445ca81130d7205261b6827306e5044e0128115022e172c87582a50c56088c36681732142010436486d3042209cc08981490bbe0cdc6ec4113a1d60a942e5817321420844140827306a6088c089931f04021e440d8930d15a6374c2e2865710be13b456d8a351be508468a491cd2236482c8fc92010aee51f20d8c3d10e61044e2e582c281a30e6c068911b241615748fc4111a1d60a9404c803d046e039c03d841f020203f425186cd0a6e04440838155021a07241cd8041240245248e686c91052159c3c3920b23f202d426a85771df1044629b85570c5603f431e80d1a1d60a941cd9149239a446c16e88290f024d0c7528359235209c413790a105e24cda04cd0eb054a00f411b80e700f6107c08081090226044408580250806) (q (ReplayFast.packedGroup 6 0x61c0ce81ea88d71bec42a876d10960c7c42688110a461cdc92585d70ac2021c2658fee83d7007436986fb10aa1db4004818700ce01940f588e312160c8c74381171dfa1762223c8570efa21543b681e90bb6105607283d2866f03fc293856084af095c32041eb803a1b4c0f586b9030e1bec42a876d00ee21341858065082a0cdc4874415803a1b4c0f586fb10aa1db4426830b00ca0cdc20a86b9030e01dc21cc3af127d10560f58187003a000c36986b9082a01dc4b8441592da1bec42a876d109a0c2c0328337a51a0bec2eb41eb800607ac19b890513160f0449a433783d60cdc1dac92d076623fa19bc3b7075e259a0f5c0cb0de20aec2e78414830f007400186d3019602fc0348065040207ac0c38009076a10e437889730b9e0cda21cc3b5003a07ac0018187017e080437a80690736327421c86ed22d6079c4be8365235110e64b983b712210ed60018187017e080437a80cb00ce01942ab85cf076a0e6c88e8ecf20b10ed60f586ef030e000c05f82010da600740dc80090196155c2e7806900ca0cdc4be867713010cde0dc82e503ce457c8ba902b1eca136c1b286e0830f07ac0018883076e21f43778187112d0aee37889f483d7000c00e86d3131643fc45140038576000a0c3c1b90cee226a001c4390196000c2e78187066e00740338065003e004c09f90f3225641c40b288a3111222341da86ef03d510e606580030b9e061c1c9920a882b01a48dc922d06ca27b4377891107a301a403391b906b244aa1dac06900ce019400f8013027e46e48959071245a43cc0b28365112d07ae37a86f30c620f3c36986fb0a3e213442588551dea0c2c92b831f0eda1d7c9468f070abe175c2ec83ed039e136c07181eb264a11521bfc75510d5041608280ff0a850d9e004899525ca26c41b390ed0aa10d9e004899508520dfa0c3c367003a0cdc00186d30d720b141da89f500120b044a58325030e0b0c7438117023e165c4e5855308460efe21489b106ff19bc4f54187864a1b4c03380651d0e045c0fa818707820dfc48843b5876a156400e85ab066e000c16283670da61adc35c800924aa0b0442687b50616259c19283ef023a210c11181170b2e0f444ee928d0806186c3168a30876b0d9c00e833700061ae416283b50b5600241608751077e0e4c16143bfa4aa213418587b50f0a27742c983bf022e0f462a984230852271c3378a30877f04744b343b580060cdc1b383bf122227d4162801d0da61bec42687b51d820dfc161894b023a045c08f83b4877f27d41e0894a876b31a44e543878a3e157a1b3c01d0006239c06580670b9e23ec2d58367224a0e1c43b814323f60df446c438780d246cc033912523f60d641bf88d886cf007400188e711f616ac06585cf066e01a48dc806906ca23bc325867503710d9631d8e9286ab0d644409254866f000c15d880313e6275c00e80cb0b9e293c0a482e38a3e01a40338065237244ac91682e310c6219c185876d0ebe15042eb89ab05f7100c276847285c71b4c39083590c7624a43778a38858b007450585ab0b522782161c8a30b562232160c9950b5626b215dc6ab07ce1cac7784149949e16ac4f9406f922216ac4964003800601bc37480cb1ef61e2c70d89c30b9a43a421480738cde28a2037c0030dda032c004806f13421e2c70d89bd0b9a43a4214866f144101be35c800300de052403982178b3e1532039c00300de002403980cb017e146c4c88673115e077e39583170d39052603986e90d5605240118013001610ea0a4c00907ce10bc2cf899d0ce2216c45740738de2032c3c58e1b05c6173408b90e9085201cc191814913724b7474a41498b261aac1f3866f0ce6216c4624073921a19bc48c406f8196386c2e690e911c61e2c21488e50cde23aa001c01d00de01cc70d85a50aae0f3c369806700ca0524878800920ae000c88d41498de20e4c43e88a3078221fa039c01d00de386c2d286d300ce019400f801302c204fc37d924d1e1501be37886e900e5000e06d81cd03d61e349d4934300de000c0a340739252293c1e08960803b085c48b807313ca1bc41608a1903be284436b83e700d2019c009801d00423c8c2b78ee70d621b1c29989cd029227e41c1837711223d8c474421780d2019415d821705120b141618974858b0e24474822305823e6c50c42bb80d20194146821786262304004899900ca11e428586731369077e03989e50dda1fbc49940739266085c50880730aae032c034860922c2245c50e85cf06b201cc15d81df05890aee03491a50aba46aa10bc2c114320bec48b82bb066e23a4191800913320d54507821700da28521aac2c114321b6415d82fb122e0cdc474832300d201949cd822304520a2418988c0866f01cc17d8917028622440348065071a0a2c122823d141e19c446042bb80e60bec48b814311220b0450c806900ca194c50782bb11d209141c6828a85770bec48b82c11432195c4cc8653141e085c2ab86d906461bec426884b06160aec2fb8706842f147c29189cd042e27e217dc2c11432155c03480670012266492a884d06160bec3298a0f05761b1418ac6b706e50bee76082c114320e0c4489255109a0c2c3da837d06ee23a40048999017e0804039855700d2019c03282fb1f120cf4111832105120dcc18986b711820aec1148a0e85f705940b1902c85e7) (ReplayFast.packedGroup 6 0x312c34e828d05e2141496b410987a22d7c0848b5b0ca62d642148b51080605445a98485a51a11ae3a092548213026c57a846b07a22d7c0848b0908522d6430f8f9a821311ac20c842b116622dc377826b172a04245aa8b6102a22d4c1e88b5f2482212c92a4109883210ac45b88b3172a1bbc36787090a5a164c86e86c9077e0424634446b880611ac5a841ef80b207bc127446b82a22d4c1e88b5f05822d82226c1f5074e47da0a8c3d116be05443768b5b0ca62d6435b862b04461bc458486d30136415457a415182a2026c1e88b5f168a196401e8b5882a30f445af844d16b6194c5ac90eb013622cc45b815114ba11ac5a8852b085208842b78551020e1cfa0a8c07f08ee287c29b815088d7026c57a811f07a21a7c5af444d889a2d72229c51700fa11e2226c3d116be026c57a86091e521934111842784d63e6c5844407876e2d821e8c7d316c24b2c5848395076e2cc204dc09b16be1c8c04d8b5f069b0e3c93942b7871e091415b83490e2a113431542b78d8a18aa04dc34d16120f445ad86530cae2d645a2926721d6100c216841b08522d4415b8b5311664944426830b044a026c5aa42b7856e49421bdc5131e8905460a8856e869b0d345af86eb06f50d36196837707a20d345ad43d181ce2d721bdc37b25850d3645988b70dae194c32b8b59168a09141a4834d0c5618bc875871b022e287c214810916a20efc42f8b54877f1b0c2c4858d07fe45a21bfc70922f10dd667183c118dd0d561d18354809b0c6c3958f290d3a1a5c31784e30d164c7c178828705120e4c026846f01010d961ba92ce86ab0dd41ef42e3874a0c5c39583e4858b142c41d8e550f7202ac1d6842705a2084c01842c3a4fe15a2160c2b72579083616b86e083d73f547eb418780ba51b20abc4d307e2114a0a4c5930b79051e1d386cf255102e61ac91a880e739ec40a406f8db2094202dc0cb0b9e0074037805b00ce01940c680b90586482a02dc06f0196173c00e806900ce01cc02d86d5257a212c0a385ab1dc648b48dc912b21e60f44170855b06ca03fc0eb8165028a083440e414780b601cc36a806f0196173c4738147058a31a44e58149111a047c0f5414980ce01940c481f5091625ca0a3c00900d2019c032922d237244ac83890f303720d9426d845701fe075c0b287e52502051a02dc07300de032c2e7806700ca016c47389f31db60b1463489cb0732223408f90c51e1602fc034888d0402047c1c085f321ad016e00e806900ce019402d85ab0dbe3b6c771922d237244ac8798871006e156c0b280ff113e06240ee814913ae31a450185d9104a208c408820d24964f5c1f8881b090905262ad86df0b56176441288230616083494683ed1036055a039c06f00ce019447d8073031207740a48399149d052600489ad13ea00740329255109a2154185876d0bb20b1463482fb13b901ce4fa801d017e019c03288a31e1607741008395149e4954426885506161db43c289dd18d20b142ec406f8006045c03788fb00e64b04527407393ea1b64128896680df032c2e7801d00d2019c00f801300de04fc0b080730b563b8c8dc912b241606048bf80db039a129a039c01f002601bc09f801d022e000c47389cb00e61a7c698814880e73b6c34f89f280df01bc1628edb00e6061a0f5c251128501ce03782c50196173c03980cb0b9e3b8c76d80bf00ce482c099889f2256050c0b389290f9a45fa039c6df003a01a48dc8067225648b42ad83551dc604cc039816701b6073444786df05c211aa039c01d0dbe43c2037c0cb0b9e14b42c9858900de07ac771807300ce44ac03b81a505c621da039c52d21d20b0403942e382ce45fa039cedb1ef64b94214807313850b0677186df0a5a164c2c4807700ce44ac08b81a522fe059c20341eb9db6061e08b88e713e6250c192914480df00742d5852d21d2002416092e5077d000e1bf8003030e01bc06585570b9e3b6c527801d03d61ae405f82e313ae01dc44f82011dbd0dfe001818703d601bc76d89f30de224a41b3c3b7149d01be001818703d600742d283671e7e1bac374806f076e27d21b3c367030e00742ab814886cf00742d58003030e07ac03486e7147a0d9c1cc920d23f218e48d443678dd600742d5892d0aae02fc03382010586079c0a1910083d700744c38edb0dd207aa15dc5ab12e5067670d8972830f000c0ce81870b4a007470d81eb92e616ac4c5419d830e169400e86d30d6e1ae40f586fb109a1ed4185819d057612bc1bf85a709523a9c1b382231396089420186230c5a27aa1bfc19d030e00740f5800906fe12b425782bb0da61bec42a876d109a0c2c35c806700ca278448a899706463a1c08b8189003a01940ee807708720bee94682fb0bb912be2d28e1a895b223c2d488a286ff061c0ce82bb0da600740f586fb10ae1df437a800300d201940b081e707a60bd41cd8ed3022e49c478b42bb8de20b120cec597030e0dfc00e81e7033a0aec1d7887e857700740c381eb0da60dfc0f3819d06463a1c08b8efe833b00742d282bb0b5624b40ce88a285770aec254c0670ae224421bfc18706fe07aa15dc6f10576122e1d9894286ff1b4c00e86fb10ae1df41e988550eda1774072805b05b2076c26786b90b4a21343e0837f0b0e00240658023013a128c24d41eb830e23ec2d2801d00ce16ac2b888e6830f)))) (q (q (ReplayFast.packedGroup 6 0x4fc31081b524d504fe00a8025027e496c1d6826110e619b444e4261818a031c345809301220f744af8927075e2612041d2c50dc100fe04192cb007d036606c86370c6a466a01fc5c3007e031c062868b189503668e98639233d00fe0419065007d020e01f826101060c6c18083bc810700fc130834d018e031434580d901061cda1a6c27f05060c6c31586b725860ef2130c261069a0ef64958989075e25921a6c03f018e0314180868b0e461a5a06cc0c5018e1a2c013826f01b21cfa180c7230601020e0418a3701b318e406c43018c121b9c326913d1e510b761448f2904dd0ad61d983af1261098604680911cde0c02024c08d01220ef201fc03f0e821c8c3a18723069a1c8c9398015017a02040128283072a0ad402492c10b421ae4130854c856b005405e8081011a023c0df87dd084d098639e821988de1d5a103c093011e1ae42f6819b8b22163201fc03f03364b2c2e18e5d0ce223420cdd2cb145900fe01f819b20c1075e06280c70d15036606280c70d1603620e8c93912060edc4b540d9818a009c13780932072024406c903f0c6a28da0cdc19b0c72289431c8669146d066e062802704de40ea041c2b5018a009c13780c701221a2c04180d90c72248452083c112ad03668198665207d020e062802704de024c808903909d60d64490403fa0c2024c048808f007e16dc15a81d1088a020c804900b202a40442bb80d909221cf480b40d98aee0e7c3f6932b273d020e2db867b056a18c4048808f0106408c824839f01b21f849908a3e81b3024c83483f109a602ec22a408383ae1b9c318809300520054048808f09b2157406c901d208a0e7c16e808308b2115c1f6845b20b610f44ec89ff1e3a230a041c093012241140468fff09b2018c04187e126da4dfc9b9820701ae40bc13e904c81b318c4046808f0f2a1f84990819b01b23fec1cf8103033d066e3ca87e50e724a042ae84d903ae02440479019020615dc7558747078216fa06cc6310f2a4db426c81d700c6020c04782dd03364dcc06b80d92036407c13b826083a31b9c4ff8093018e00a49ac808f0432173c389832a8337074408185770f2a1f84990819a8e934c1c46b45b78dce0e143a4403f94a61d344b2803f0b6d1d36529874d0ea31bbc3a4474d92560edc37089888e9309ac32686c506d500fe1be803e8e8f02440479019201641243ca87eb033d1d06523866914591cfe8318637206d1cf606380c509f61a2a39bc0912086024c82f90630cca291c78c8a368e631c547da42cb84d60c4c143828907061a0c16882cb0e2a1a7434b80f3271e0064040472f847a074a183c59f085e3c544bf4111875a02ac0d08031022250b472a4111860e044424a858712a6130a380c3a9047a0b22356ce730d5a3f82077c0ef1c8d1bce04780ce8dc3397418046d38e221a72356c4651f991a86417869b9dee1a9431246518db64e6475346458c4a1a9419d464186261f8a31ec69b0e4118a625b843e8c4f0e0c7d346238e22138493e40d18706034230dc30d04ce0a3207dc0fb0d29184634480f68be71a2434b43738dde0dca2f0c3892461177e36783ad2551175600c880481f713a407d45c9850e0a2403f839a80bf017402f8063201d171e2958d4685db1b3c38482ec8b7b16a478340ad8b423e52023c0470159014602889ee8b772a542cc856b80ae15321efc37707bd02be28680ae8acf024417780f684bf0b8412f455b8c720b843d445598112021c8a145438dda099490180308a6f358464b83c11869034e06980708a6b073c07187668a4f0bbc153452586fa09ac14345118b3e1552277c39524e513ae27591af0c6a46da275c6390c6e48a2114ca2d11a208a447c44dda042119c8ac40058c720012265c4df228d12b600b802d0875122e53b8a750b562a02085c10b02b10126024813e884f03bc10043d187ee45a214ec4dd09a2175a030c05f00c20d72142c3a506220b22113c6830509063e0bb810702b5054608f8ebe8213054c0c7409b87a22d7c0a88b530db2026c57a8109168a196432b8b5916b61824794822320aa21a4584410987a22d7c0a88b53044e2cc492a88570efa04245ab829d05ea0f4c0ee859d161d0a7608487dd16ad0426084829d044e109c1e88b5f02a22d4c52e8b3124aa215c3be88550eda1dec426830b01362bd422d81e70f0a0f4c5a882d9091646f45aa85930aa6045c0b88039094f03743a6807089170a7408484270d864a3c30f8b58884f0f445af815116a6297404d8af50db23c5c08b811f16a208ae2d08554844f026c57a83d116be04240a88b53044e2d64317822324aa21343da84a6844f0c6c04d8af507a22d7c14e8a5d02a22d4c3298b5b24aa21343da822716120df413584ad050d089e1e88b5f0ca6026c57a84270456089c30c815116a6050c04d8af506460f445af86d9116a22c492a884b0f760d74170844f0f3242bc29285270e01109e04d8af507a23e6c5af429d82120f445af809b15ea22cc45b807f053a2cc418d8393051a0a3c111848b16b2194c2138b5a89170c6c03f8393051e0a347428c4b0916131617883da853b0a742038b08853b026c57a815116a60f445af810900fe495442687b5116622dc1c1829d16b2194c5ad826b051612b611184a787de2c6a14ec383251e135c87586c50d6e182c14e8030891701fc1c1831b0e56) (q (ReplayFast.packedGroup 6 0x1aec35986c10d8e1e82458c6c50d761b04363821d272522b629185b30abd22963348d8a913b374c71148838dbe424203ac0dd00e91e1e01588828e5f11649ca446d88da1e1a213c38d0e5d034e01a80d282f305e4213489b8dda480a2f4c6f50bd121062c988408b7714ac2dd42bf87564cb2109c213057d22667838cf69107005c9a248738e1e4c9a40dc59d26f11f0e36f92608ed71c2473f45e98daa17a2284c59b0a111c7e199910286031c8c801405580aa4aea0c1c183060116d602a80311a06093c21080ac896f014c1fb84b70875125e2c1927e88d314143438fe488cb11942349214870304e409585b486ff2b943388a62858b175c2bc84ed08fa12fa0b1c51f1091044697286b9258100f65d8803d10e62f1201ec03d17fa058c0888bed0b56302a088c1630b4a0e9c395803d17fa23cc47a8c0b0b522fd438485332632165c0c98589107e300c1bf8afd062e206c7e18be30cde2f7c0558e55092e044476682c5003201645e88527081e1c7a1bfc83f2019058e0b1888317d90cde37a800a82c70e9c39593ed007a2ff40ee816317620cdc0e68c08866f1f0c605416383ba00f45fe81cd02c630220e6ca4924a9058e0fa8a7d0aae0e9c01e838106fe2e840ae85cb028644aa091c2130a4d010e28f86d90df643c4426884b10aa0c2c18f876d102a4a342b083370bae010c0e681630246038c3b5942291031474757836c8f871f0c44042ed874e1cac1764891875a1102447c42b0aa12216212847a91071cac605803d17fa4a8c60492bd0372215433a876d254d05ce0ac817302bd22061e08ba090ff1094725487d87321a1201ecbb110e62f1401e8c09074e4622439c3b3181500f637a8873007a002c0fe8c0309de3eaa439c513007a1f5e39490c08be31b3c3eb44ef8e52166c2f8403d90e6144c2868bdf09de00f484c48738b3a1ca447988f510e521de2178e8489df1ca494f86eb09de3cbc5e2487381f617d2234c469245521c6376856e90df19a488541bd84823ca423f8fa481fb06f407e486b874a48c207dc0fb0d39218e07a82008e9715bc083928487f71c243a5435d8dd234c214dc14306b907063348b4c82ef14ac526854d00ae10ec01683fb07ee15bc0bb829b038201043ff4861864e210a42ece892579216e3628335066645c209fc723027d13c627885ad219520a6212862e89bf194c36b939a855b139426f4095812a0ab44f14821805600bc5c1895b08790d1e1a38d02903f0ebc1e08d0c855f11840abc2af02ad2076337866b1c71206e1d282ec9033305c616480f9ba638ba0e9c38d03a5145639485148faf1ca43eb48098cde19a46d944d7847e3d62080c10121d6213c50f84d684a710c412948059c321fc63348e208f4b0ea43d247ef875208f41ef44df87ee520225ac4df096a123a1b6c6b90d8e0db2234c46508d24182094c3a9066204a43d240fd8da203f23f6c4230a211fae35b89b28fd30eac40f47e78cde32ba3f2c66f19c51f868dd87d186b244b23e7c66919cd1f3620182c08f533cd400547a3883a15423a0c2411e5116de2db8741076e0f045474781874e0f921b2c3a306c9156e1fa8780833f067c26a931684bb520424d85950b1105360a6928302ad003e1ac863908ce15742ad800f04b91e8610e82a6830f11b40c3479d88da037c0c3c4cf030d1e5606f81868f1b073c16c877e8f0f00e43c0c0df00e1132e25884ca88cb1e0482e846524351e0622e846120dd1c0618987008eeb3b746ac475b9a4e0ecc66047478e8e1d6c33887648a6f14dc67c83af19011d9663e8d5b075e33ca3adc6710e9b1d346198757878232523a6c3b7076630723a4c537076e0ecc60f47478e862c1458c83c116851d0e5818b17075e2cb23a0c5b71baa2aca2dbc5b715191cfe61c8cfe8e6f494463e473198620f0464947258cde2d7a25fc5a3097d18a602986cd0d9e0fdc314465f856a0b3a2f6c5ed0c6e18e47e845ed9ec218d47a545cd8d5a118c2368e628b870fdc21e45b78fa22a12275c3b3076e306a1a6c5cd02f6033a180c0f3021d081e1db8c1081b3317466483af1a5d02f666a8c67075e34f2024d2350a8100fe05e803f0dea002c05e820701b2012418040d9817a081c1a640bd817a036426044c38b3a248a260c6690ce2233222cc13b08b1036601f80bd0cb2036433489a881b302f406c850b0cde19a44e040bd817a231c3368a26892309ac1464459875616848a944578262454a041c015004e093c15a808287e302340488e58840f142c10343dd8b3e10bc03d43bd811a024441042b5802a009c15a434d86260c06450877501350ad6189824e84c3024c04684c2840f024c0468425098105ee38480c702f507463898715014504fe189869681b30c4c3988e78807f00fc06c92cb06ee0cb408689f681b300fc45681d1007e22b415a80d8807f00fc05ec31301070eb473c403f807e020c05e88d0818b00d432f80d30eba1d3a05ec03f13d2020e04183990179020e9658083018a04fa06cc301131d031633d80c5259601ac0638091004e09bc146826106261a2c06c82070e9225aa130c26114810c061e0890884c30ecc4ab40bd810602f41ad8715259204fc1038931075e25aa103c3b3076e240a09fc9091cd624e205ec0830d96001c06380bd004a080450987250b3a0564964929f0d721b9c10385d10bd6) (ReplayFast.packedGroup 6 0x3ea2dac0030b691f6e00189fc8f8b000c42d47ad80062082379c0031d31183e001860e8c7b000c427434d80060d32311c0030c4502b600180ac8a87000c2a14611800618422b3c0030acd03de00180f68203000c08042bf80060afa310c003219d185e00192fc8be3000c908457f800637d227fc00309fd14060019308895f000c5ca44a98006485a24ac003143d1126001883a83f7000c0fd443980061ff21f3c00312a50c3e001830e876b000c93e40cf8006033a018c00300610d16001924e854b19bc152420d841a35a2194c6170c3a1aa218cc2231f1d0c269658c4085f70eb405581ff038e11f42bf42dd9262070633881c085ab02ac167420f841e35a4152c6691ad50a8e3348d9c841f19bc106c66b1b25060620e821680d3000c09b932880cb000c055839106120c642d181c70de6140497d849526f600ac9754009820e0562001c0031006000c18d800900ca06041da4065800601a403283890519032e111885c8013032c7bd806900ca0a24001800906fa242c1c488e3033b088c7cd40cb80d2019414640c9823e094205fc51f10c102e6194884280cf04ec3f486c70aa1016e09d85508047164c455402193fe1ae4310401d847a1fa2009c1e70bb5000e0098021017200240328003003a26b451e88a308ee11e40c082a30d22132c064401d8026002400e8181134200240ce83b7054a242a00ec0130042002405f806900ce0194100801d1ef6360c45a89a10c963ba48c09101205245cc33a81b9001f1364007401d803a004c01080cb00d2019c032802308f213b4285805b0c96126c33a86910192227c21c887122722232064c021017e080400e8013001206740f380651dd240a48b9917b22c6134c106405b833a008444b8a3903ce083c95e4003801213ec4d081810005004e05c800900261c8c94f86e9019226b40c0838f00b503260098723253e1bac05c8009033a000c0c083b71215004e009800913560604064414b8646409a064c021017e080400e819d00d2227c0f382d480074b041c7800280271b5c96c8013004200243da830b01920b746c1899d251e18bc17d92670d86088c47187c50682047c4c940c98026100c36b802100ca03246c1889308f2060421484ed003a22249468da5095e2232064c6d70042067405f80c9068a060400e820103ce052c774434580120f9c4ce8993085e264417d85f1075a19cc93c42fb8042002405f80691d7a080416ad15d029745cc31c91808193100c0ce80090a7a1bec0a58729030211241a2850d105617d42d281dd019226b20a5c021017e019c032820126ba151a009c01302960b7425440138cde3a5442a876d109a20bc2fc86530c2a0bec20186250ce2088c009806505aa11e2009c0090046004c21d88af0aef0c4c1c842fb80120b744c88671115e1ee4010800909da143400e8ebd00b612bc2ed42dd80ca11da0a5c6530bf23a54426882f0806189433786710cd2088c0048065029611e44d3414b85aa22bc0a583a91eb10b5617d850b116504d60e18e4d037d008605c838300410326425885724ae1df41e982f50c79008609a80c900ca008416a857704820c4c16e4577826a3632254c669134d04d605c838d026a09f43ee83b488731b0c35c80690c9904d6261813500ee1b1c3f483b485f70c4c3ed413585f604d421c819c87230eb43d642fb826a0bec36d86f50986007437d88550eda0e440ee85dd09da3baa1b3c6a30c490bee0ce82fb06ce04d21c8c06700ca062423c8477022e142c2018391138619ac52143b58006019c02d8ed50ae10e4672b854685f70e6405c4135826a0606032926c826b060403380650312045c09a8133121d04d609a80b9102a1d8c42a9255073224a209ac18100ce019448884a90b4a062476d8117125204d4487869f0262236209ac135116d060600e806703ba060448884a91e46169476d892921e21b5c789891c830302e40c081dd003a155c17d89290722016a17dc06524aa213442a830b0eda46f448a8c6905f6243a05cc06900ce0ed405c911a876b067476083b4857716642f5419d931624e400e82bb130e06742bb42bb803a41d415d8eda833b13b436a8da50b4a16ac0ce4939927225b249dc599161d24e6289857780ca15da49ac057230524ce2d58f849263364c3368b4a83c7078c7b280dd02e11e9e214929f0e261e9a496c7231061007e016801f12061ff41ef492b875a0b22491d3e9059124365f3890d17e12486395869685570aac8464919810a022c843414d8aba053248bd24f0aa50fb61f6806309b64dba29cc7090d92125e29d853900610b6e2d3920a85330fdc24b420b84160b6c14c491389ce126a08ac53b0229000616b80dd0002129a486cbff0b662fa2482d0f51c5115b691191cf0cca4862299c5330ad913462688f0e8b7316e411c8a1e92070ddc4d148ff8d8e14bc29892170fd11c963928dc30ce62e2a392c6710e4923ee8d691e691f319c4337809a821301fc08448f5840e32aa479c66b17b923c63a08d268b7316e494748ef8cd200f22dcc84f049618ba2bbc47912d91356043857709aa16e2475c233047e00c2474c52b0f89239e22d807091cb0edc1d98b9a91c32e8c5d948cd959619a456648c5870a3942461c6691b9d23063ad8de8917f356c3348d6491733c246a748b780063b9a45ac0091d791d363a687648f43))) (q (ReplayFast.packedGroup 6 0x146434e43738e521a4437943558d0e1ca401f855f0fb6502c1aa83698b7610ec4744355a13a1d42159c26b0c9600cc135867506d206e415985a506a90da634381a1006601bc135803f0abe42743a883690c664efc1b981550a7a150a319c68704d6226c01f84af277e14f601f90d921d21f6c5be436980660684037855f213a1d4429583558dde15a20fdc0550aa50686135803f1ea205bc3448453019d01be135838325f100ce03781a100660e040fd82cba3fe2f020fdc03303420e040ecc07907662e9c32c8bac83571464067403380de00cc39481ab0d0e141c34a41ab80de00cc2ce8729007e3d4433a868903f606ac0d088710342076412fc6590e59076692a884d0f6a38e467983ef04460b2c84941ab835606e20d0c26b02de01bc0198513025e00fc2ce81fb161d05be343864a80df09ac377803f06fa0c6c43585250922012c037825f06d203bc0e4824e80df012c1be826b0dde484c03f835506d2093a019c26b0dde01bc01981d9034205bc29e863283b3076403c4633979a19645fc416f979619645f5407997a61964602403380de00cc03c838102de2efa1c0c26b0dde0686196837706d505be29e8bba80f300cc03781d9179100ce03780790066076432d8bf8806700cc03c816f0c6614f403c416fa42601bc377826b007e0e0c0d0807f09220a2c18984a9204901e6037816f00f207645f7416f83b22ffa03cc06f00f200cc92a88550eda484c377803f03b22f9454086cf0e0a079c8de8bf70e1214b40b783810d9101e690986ef04d600fc1c181a100fe0a2c2548f21007901be03780790ebb34d40a6c6691a7101e603c806f0a7a22e203cc8bf00df00cc03c885f00de053432c875d1ae105363ae8dd680df14f40378659114901be0198ddf029a16842a7811700de338a29ed2bd1096495c29e48719c0219646c0485f80f200cc3a8875d829a00fc2d0854f070221a23a8cd790cb237a22afcae90cb22b0a03cc25f0abe01e232dc3b30f9d157e019855f0c660ecc666463384d64af44259257242600fc32d86330e0a19d41b981b90b7a042c1d985a50292332a32dc3b31975157e13586ef257a212c92b9213007e14f42af86330e0a19d41b992410372042c1d985a50292335a2afc3b3197d14f644186751ea1111e1d98cce80f3111c909825f04d600fc382863306e61a1c085935900f2168436786ef007e0acc36483810aa603a421183ad11f101e67148ae91c0233cc03c9255064a088c9ea444780663d7a1f6c86f10b500ce13586ef04be00cc1be831b10d61494248804b06d20764127436980560ccc9ab403380660da43a88377007a19a46028bf9179e2fac95e875f10a90da6019825f02b21b541b484470a7a0fb4438444795be032467143eda57a215484e875f157d05661f6909d15d100ce019825f02b20ddc1b488ee87db427442f8ad886d3427442f8ad90c3e2a4a0acc25f04d61bbc963815906d1097e1c1875080670764019909d17f22fac5e081e7039a16ac60240338c62116c0198adf15aa225455692550db2147c426884b06160c7c9468ae90b5621041dc83bb0abe111c1f640338c62116c32d875d0e9e20cc991803f00fe0e0c909845b04d61bbc318835304be4fdc81a8033095d223620c80308c3f187c42e48898a3e495442686198f6a0c941f786191085217e92a884d06161872428c03f04c600c420c84768c3b187494647058b421b1c257842b10a10ca6192851f065118ce2d0826b0dde00fc32486038d860e042a746018f6a187c1f744399ec6217c6008117120504b6096803086df30146f48ae9019233ca159c6c322c1068619a82b2822b068408a41d98dde0de41d5832d007e240c00f837707be09ac21c836f113605620b7c6cf0e1214b438f85510856108c20c87870061051636b81b91b4a43c416086810cfe0f14255923c8283147c36b86330c061804327855f0e0a07649408144800704ac0014079a4aa21543bd86d9242609ac01f81e71eca0bd4144806b00f205bc257814106e521c656a909d1bad216e8f78b3a86cb19fc04e4355865a0d941aa810706dd21062d581b886ab12a41aa45c38a1a0e4497d87b900b2170a40fc393103d1e060fb85708bc30e84151c2a31b29166e1d185e08ae31ca4286859b0be90e862b888410782081c42d857110821b6c1d0872b06361e021d0cca3257a21543b681dd03ea43c463585a50b5632841d08c9e8ae3216c1038c45188219c458382e303ba07d495e88550eda1b5461f90f118d616942d58c3d18760e862cb85710741216e103831b03f9208622c88208ae3430c2b848419b2e1cb63348d9e8bdf116409d85a1108115562aa80ab0bdd07f639681fd0f01207e39688a885f7168c17d4207840e207c61341ed807207b240fc207103e3222103c8f5075e081c622484f872621aa420c8210a9d183e295860e8803037c20045ef8b4231a42a785311ed515562d08c690a9e1554298852f25d617ba40dcea7254a088c25dc117097517be49a843a8b0343bc42044bb923e40141c842d5875a0b52115c13b12050536361886881ff076407f814c826b168440d8077026607dc11585f50bde014c25d8581026911ae23587849077088c2bb40038006245a29cc0030a71125e001849680ab000c02a4821800623fa3fec00311d516e600185b88703000c1c040fb8006) (q (ReplayFast.packedGroup 6 0x145c4f7929c81ff007c0f1803f0f8a0404016836503e2100c10683530f0e127c19480ff04ce11e4140827b062a18aa133c01f03c600fc3e28101005a0bdc1b281f108de1414276820d21d60db42f485190fb6099c1448223057503fe2e5845b2416446c90080ff23f10db6034890286cb007c0f1803f02021bc40aa8370865309b442692bd227d0be600f81e3007e040403f8383029e049c0c641f18c5e11dc14081f08527088c14941f1a51e18bc23b86b703e10bde832801e85270a4c6e08b6b10ba047c8c38a5685b710a46dd42bb9b82274c89f885d1b4a461c58f42938daa3c5c6e0426d8616151c5b542518dde1a24136864884574af4426878916d50836212850b08e1078e19b801e828319ac01e409d807e18bc31584350c7901be018863d0067107c947401f813a1ca401f801f041a027400f86cf00661ca4189835f075a1c2434e909b262100ce019856b013a05042af806f03c608ac32b83b3194908ae2b78b868283027400f87290ad600cc01f8141041b144c15d80fb1275050632986590be504d63948134803f007c0a0809d216e2d720c5c67315f50506037809c803f00cc301801f0bd2062c32b8d751afa05043f789308283147c32b899b133e0d4c5e7925510960c7c84e869f0242046c0a082f31949062e00f80330ad6180c0f1809d1c6a36446f28dfd24aa2134425830b24ae459c0f28dbe803f180c00f8657013a01bc106401f8de200cc301809d007e38d46f286d503161b441bb832d06f20eac00f80b315c612a421c8e130e123aa4058418b9802427434f8ae3022e0e0c0a981f70315079636a87291e92502c286867505ea1c849328f6483c7355432b8d06839b19ac6df41878cda38c20acc66f0cd2371a0a2c6710cd22e3a04ec56b0652032404e84d10dae0ca42b581451ab6056457481e70df6213442a87b50eda16841158c05030e38048de8e190a5a33cc95c811c830f16845268f7519e505661948145013a0e0c9578e01255a172c16d8e18828b05141948159030e111c2d592550766215487c8a98830f05640a2809d09a21b5c19485a1149a04ec17b83b30df6253c54c8855149a079c3bd876d022e05c40f18f1707720eec2ec85dd0072061a0acc145013a134436b83290ad632540ac8d35039a08ac5e041cd8b562ab436b8325257a2104426884b0c6a07343da831f052615920acc5a1149a045c09d82511781051604e92af07060ca495685cb1be2482a04ec3290ad6032404e8329028a07946f481591c024954602884d12060c2c8ef41e58652134404e814503ca1b5c22385ab0e6a209c8d0829f87662a620f2c6d70cae15ac01986f5155a25e44bb8d271a6a11ac2d58bc10fde2cec64a8735104e21942ec85d7113219cc1e283c303ca0d920a2c161065202742688353028a0be414f837918090be61a9832909a202740b08145053e0ca41bc82f787662eb214fc6d7053e33cc5198a2f1bd23804192869f0a3e4954090811b109a212c421831f02810a7e1d98cc1199e16ac28f829f1081051604e84d10cae0ca42b589791ab632544bb8d271a6a16ac0a2409d865215ac04e80c999c638a41d98d4a813b134436b8657065215ac1b680c915d233cc6ad8a33145e0dbc0f390f10fde1bec7b28b8d10aa19cc17c82f70eda177426783b10139032636b86570192176c30f81e707664af44a78cc1175a213442a90f112060c2c3bd876d0b5e16b408b854702e2177401d83b90f29187e53c87ef0c0329843368ae48bb70ecc660909d1531032636b856b155a325469380c917821fbc42d44d1865200cc6768329006615ac2688e348adf19cc6df44d187663552194c6530ad600cc1948ce51a9a0ecc71543298652180c32980330ea2134467c856f0bd21bec42686010c6515be32980330f161c12268c56f0daa00cc32983970cb208ac32d861f10a24af44a88a9b0946142c3c5842310aa079c66887b90eda3d942d58841164e176c17b83bb09a12146329861f0cde32ca2b7c6530ad600cc64b861f0add1d46194865300661d445758deb213a18ca3a8c65300661d4442883b319852146329803310a2196c3f783b30ce22c9a428c653213a187c54d47518daa194c2b58033155e325c69480c90add1c163378dca8c3319a470143298ca600cc1b683290bd2381467c8379180e222492a8deb109a01dc28e86188c67301c3f7861d8ce22e4a194c38306da00cc32983290e0a18741d98ce48c3b4af4425831f109a0c2c36a86530c3e33442d5861d0c66330a382c3290ca600cc1bc865b87662eba319c88100ed0ca636a856b0c060db43298033065234da2b7c67117861fbc59e4329992e01fc1c1837917860ca46948dbb00ee10ac35c86c70a6221441b5436d87061bc40a9836d0add180e01986530cb215ac2f9cd091b360ecc653429f8c6a0a7a2ddc5910e3915ae1be83a72461157e6cb86571c69153e4828e0a861f1cac01f830f0be6033a29ec1a1006114662828517019d0dce201928c827b20746e2412d827a04b20ecc5a10c0506862b5854e80df1ca401f837280671bbc01f826b0066226c037837d06360a1c248804b095e0daa037c1a100de0e040ec82ca86e7143441580fb0ae10d5636a85a91b4901be0378f5085670bd434b406f856600cc03781a104d6226c01f86750d0e1a241aa81b90b4a0dcc394803f019e) (ReplayFast.packedGroup 6 0xe241d186d1047a0c4408688b105910f166468d2e87870e94188881e861f10a472542f9876e2ab20bcc4290c5d056616b84a68137185c20c80ac80f3026c03c815902f2083628592fb0626395434c908f08fd05e60ac80790136142c05583ad06260be434c4159841a056404d801f062608f4052870102f213dc1438389003e1d343298292841b026c03c820d0a0a1a1c7c3420d813608340ac83ad00f200fc189823d025e0ca403e80ce84d337c42a7420d82b2026c1d680fd862608f416887010da24fa4458864b069e524434680fc82b3026c1d68079003e1bd40f8845302b107c618987410482392c7d283bb09ee077c237828882b3026c03c8313075a007c37a81f103be056404d831303e21a6401f812f0d0e033a0f8c09b00f242dc00f84ed0a0a09a415e830f22b611fc37d828505c6213442a822303ba1ed43b685dd03e20fbc106430f861e09a604d86f5003e01e41d6831304d205661dd8223078600f40ac88f28787007c0ac83c30ee2215c37d86db0dae31da1e1c3ef1d4e307205fc5ff017d0eee2e484f705910ee633480fe84d301e404d83130a0a00fc067868904d102961d680a509ad0e8649185c88653248c14442f986260b441668233271d0566329815885271d2429b420d97f2194c5fd41f199c6194c672409d8dae07c204dc0790652027404d820d227d05e601f8292813b00fc2d089b30852027409bc6c302f218f204dc13700f2026c28982f906f5026e1948079007e026c1b7c331069706c4149c245057d026e1a5820d0652026c149804c86631b141978331092a4a3a1a5c34b01370ca4106801f026e456c03c803f020200b43c386fb1096026c0c3925725fe0edc1d99434869704dc03c801f06950836194820d00f10ca609b836f026e0ca41d043b1899611da1d0c01f0e9a194c3a4436f86de194c8eb436f828a38d21a5c07f07260a32194c07924662d72146c31b051e0a341ed82f11241090e2d092af048504de03c8137225e0db2121c6ed0a561d2c52642359f362efa115c6cd1e0502ce68f83af197101a60598243046a01a209bc36f026e3a14794840304460914115913e826f0dbc5ae40b3875602cc1a881370be101a61d580690be20d2a134c03f0c961a641348518861f0ca4187426d822e09b21c6c7cf19c50dbe1b780791e6a007c3a3436fa46601e21b6c1cd16b90c5618a8b110cd22c5218ac66d0ce231e20e6c50b084611c203cc01f06ca073401f807904cf0914054c2bf0c561b140d8407980f20734054801f04430ea4380823d062613dc1688289050e0e3434141f18db21b6c63141cd86da0c5403c803f0cb2195c0e6814f1801073632b865900f21bd40f8800b1c62195c32c801f0dea002c63b86db0df621343da81cd0cae196400f8c7706263f3c1c84187830e099c3358d19075e32ca0f8c315015201e432b822121d600fc1a281f11efa0c52054c6570cb201e4054431586da0c5432b865900f20eb41d8836f074230021d8c3ad0cae19646f283a1862609041c882d1014a03521b7c6f500160eb432b865900f2007c63b8e310db61bec42687b50d3e3a9c3358117044601946df4315862a0db600f83658dea002c1d0431d988619b4583423b9aba19b459e418798fe19b458940a9830e2e1a03cc0790152007c3a083a083a708ec1a2407983a602a403c8877063a2d143358b4c863b19b43398d6a83a702a416e41ab848a074a054c31501521ca401f83130d2e1a743438689035502a618a8741015103b6367860e81530c7418a886b00f202a4139872b0bbe1ad435e864c81530af434381df050a3e3c076851b01524fa47c943158dea002c18a42b38cea0aca18ec659003e1d3218ac31d0cb20c54336836f1c710c561d88b8c8327064c02342cb8df6213418587b50c124a3c794840304461cea115c2cb0d4e08aa165d2bd27aa370212fc66d007901e619b807883cb0ea40f240ff862a31f203cc25f00f20d941d6823d06261c04168868301fd097e1b283ad00f20796368823d071a1c04458834881ef1b6c1918e8e80f30d9407b8079003e097c63e83131f36088c1c8813c81ef0db41b280f703ca0edc1b2831306da03dc0f282cb1aae3e6c111837187223eb20f2c3ad003e30cc5cf8c5718f24af4426884b0f6a495c335869f189a045c03281e50156088c6378f5b109103de1d680f686db196400f83a081ef00fc15e81df062e1cac34480f707c90d961b6836523ad0c7632c801f06390db600f83a10cb20db41b883b187822c921b8c01f07421964336836f878233ba1b6c01f0742196418e43658cb20702194c68718950c76588866d18f10c5660e83b31865065e3088118829f08840cb90eb0c2d049e1d68fa481372db404d866b167d04560a7812702290bde2fb8f32848f125c2c341e3848a0f7a023d0eb048e00c200fc01f008e078c3ee851306f600fc394907d05ee0be639480eb09d2430217bc31d08d2033a15dc3ab12a907ee27485ea813b005c21a81fb013907c60f882679b8e19cc5c741fb832e1b3401f928f0d861af435b81fa83e319ac336809a808f007c01f81e321d6040400b804708520d140bcc12b0aa1011e0f1801f21d6011c7258313075a090416480ff08de149c34c40ffa7d20a22023c01f03c615ac01f8101002e083417c836501fe042c08381f108f2011c0bc81be83e3))))) (q (q (q (ReplayFast.packedGroup 6 0x20545dd4045803a04ec0998149008a10bc18381d3044608d20a4c0790db61bdc42a876d109a20440998045085e0c1c4a281d30046088c28e8f9b177a2eec2d382c4808b1bd433581e512de01120a2c52d2682052209dc6690e9904b608b88ca81cf19a486f40a98cd229e204ec87f0015016e09c812b0c7901162d0800b02f216e421482390496000a00ec04527a60114116801d00b6091431586c51cca06c202dc04507710076022822d003a09541dc4045840a02a400e809d00f21b6c09686f7109a20bc02286f50756016c07382450c56499c362840300160d3c117826c81cf04b404e8205027619c43a1405b80f214ac073805b02770ebc677405b80b6100c22c813b01ce0eac5ae8f81083a140411186250bf20512102c0a9025a02744c2826707d902a604e80790db604b437b884d0f6a011401e92a5022e02a479583af153a476c66240a9807a4a9408b8ab1167e476c7f98d2b1aae317c5b6409d813a0c4c09686f5015208b411e8391075e081204ec12d1562011404e801d007a090c84e8d2a813b04b437a80a91aae0c4c1d68d5d013a08f41c88fb6813b1bd401e809d0646096e11184de83cb19b49b5412d825a0794928884d061608b41d5824524ce18ac20186c5237e0d3a0f2c12d0dea02a411680e7001608bc5b540a984821d0405483ad013904b6096866903ca0fb212cc3b7171904b6116823d0cd204b418983910cd607461db8dc4825b04b433481d1047a0c4c1b841d180f21b6c37b884d0f6a2ab48ed8bc0813b0e6c18983bb013904b60968f0d0cd20edc6f4412d845a074409682278cd207961d780fc83a30fb4096c669025a0ebc1db8cf2825b19a44bd823d04b61fa40968fac81fb19b4592409d8626089a022c6f5008a08b404e80fd00160914493833081fb08b404e804518f219bc62880fd0685027637a82590016011404e81d116ea0964116822f0ce636b204ec22d04b2091402281e5013a1214201862e813b0274695425584aa088212cc04503a20dfc03c82ad22190746116801d03a10816677866f1969074603c870109ee46ec0ae87d0813b0ebc662404583ca0744022822d003a09641028079013a1bdc426830b24ce100c917831d057e19b49468b0c857f31542258c5884b301e4116801d013a1bdc426804503ca074418a823d06160c4c15f82590cd231848b3839118990afe3348c4084b319a462b420d8a3e1b6c19040a98f2602a2022c6f503a2002c116801d041a0114928884b063e214c3b086db03a201e41b2866905920d2c254420d845a00740f281d100f20814917866d168e2d8c2258b68840b08b400e822103a301e40e8822d003a08141068315045f0914414420d83a208343358c48841b01e40e8822d003a0834102809d0dee213418583570629081619c82a9047a0c4c38084f7232e46ec8f9820505ae09643cc87330cd208ba106c22d003a07440f282bf041a2c2a15fc66b188d095e174826e83a308b436882fd07560dbc12a824524ce18ac21686bd057e095c45e81d111b90dbe17e80450cd212a217ec1e5045a007417e9251109a0c2c03c836f06ae147c928884d0db60dcc193886100da17ec57143738cd22a621b7c88b06de2332198c33103610d5e1b99266857719b452a4045808a0aec334833718650aee37a80790576007423842bb83ca01141ab8d210576088424b435783ca454403c86f7008a212c18f88530ec20bf45528aaf15460d2e28f83218bfe01b4225864306ae193a17ec079055b050c0ae912c808b454403c86f7109a0c2c0f2804518562a1461682ad003a1e145ce42ad80f2011461681e51856147c61a806d064224241168669069630ca0d8c1b1057d0116156804485772a9c07b8bba84af1b4415d4045a2a201e437b884d0616079437a920d07360114933840304aa0574896849702864a3455242558f2604a42dc404580f207948a886f7109a0c2c2348045080619a469a928d1a4d011637a8079243e48341cd91510dee214c3b0825707da0ce4154823d06261c048cb91f309ee011417e91bb0f5e09543c144a9875e333a02dc82100b5095e2ff867904ad079637a85ef03c9125e3368b3481cf091407342c9875e33b2113c2c905a213dc113447187364832237c66b1fb911ae3398b1488d319a46aa4065875a0192229c6df1159113e35988b087ab009c1ea40e781ce074e22c81d28873143493a438181860e02215c02d0f0d108e38688728067182c01943df810e24621edc70f26f50bd6031943c837b0eb40de400588ce0012157c03b055d025617a809487ab00643d643a981c21e321c0c0c70c450d6663c83438ce22c5217dcfdf1f350ab600e822d8dea07961cd812f80f24832073c4590afd007607381e5003904b636383430259007607383db01ce007407ec23d0aed0076073801d0dda09941d4870101fa04bc153401d803a039c11e82a9067218c403c870127d208b200ec0e70fde00743a082df02b61c049f482fa845b46ec8cb921f040a0b84022822d07aa113a00ec0e7075208f400e82ac85f701e489691bb06b21d3433493d2855b0c4c194868305a10076073823d07520fc400e40e781ce0e042cd874684b70eac980424d80820ab42b9412d8f460cbc09682530be1019e20182fa803b00740338e81065e10ac44641a5834a096a0e9c13b00ce154412681d287b7) (ReplayFast.packedGroup 6 0x8b40868701089e0882116c59b0fa6002c0e2422787e2074210bc457014507860f0821722da1ad496142178b36083600b873e840b19a470f41e183c20adc96186bb021a2d720fcc039080107c66758d53075e31d20f0c1e1021a08f419783130e024e3c27b828683c3166c00b8dcc817b078405e41e5803600bc0498539091d078640c83c1182e323a06cc0d91aa20ecc1db8c1483a70a3c12b828a83a3228451d41c991a20a544b241c5802e23ea098c5890b1e04c47f1825c837f1c242dd41b18cda2bb2078c0f105a106669c18e188277172c09d417f847a09145ae413ba416374c407889d0b4e3822099c389039206641d1817f027604cc1a841ab81ba0aba0d2d285005a0b0a09dc0ef0275066639581990ff2279a0ccc59d0b461cac0e4831b03f24c4a0c3c7e10f2105168fc88bb20ad04ee0bf8350826f015c21e413387161cac1d1827f07c104c62598fbe825304b42b68461025104b6835904b0cca41da094d237244e19948e840e78912078422e82fe81ab1c242cb883e817f18f425787fe81630f742178136815f20ac9b280ae80ef2a5447480b10332170426581a480cf1434249882a808714b40a283f70b19007636c863e802f1bd400e804300ee02fc021859d003a07dc00b806706b20eb4055850d09de10e40e2829925f502fe03380170086007437a80bf00ee31e205fc067002e4442021c01700ce31cc37a80bf01ce31440218c430016019c00b801d255e316c03c8c790252103c0988c85124a2134417830b0ce242e458a86a300ca088c312404380ce005c0738c51003a010c033801701ce31442858c73003a02fc9578c5b00f231e4094813107563214492884d105e035405587b900ca2124201822306cd04a600b8067003a4abc62d8079007a0d6434f8f6f022e4464353912900c9039e00b80670dea19bc63c800b002e019c00e866f18f2039c098812908d5039e00b80670cde31e437a813b08d502fe033801718ca1b6403c8c730dee215405f8c4301ce316c3af8c8481cf019c00b8c65017e310c639801d0266039c628812d162a19c487b8c78825b1b6403c891f190a077449940e78db201e437b88550eda43ec2d58c84817f005c033801d017e316c16d91c5222502fe36c801700ce01e437b884d061600749468403017e142c3dc80d5962a19c40218c78817f005c03386d900f21bdc426830b251a100c28f884b18a219bc63c928f0c5e17dc05f803d05e6308205fc01700ce31443378c79049211aa033c067002e0ee2033c067017e0072033c01d002e019c06a86f5025a11ba06ac6f508de04ec005406781ce005e00b8067075e0edc67e4067802e35941e08c98808b281c112811700cd005e37a801d008a035400b8227008a005c03c801d0db61be442b877d109a1ed440d8669084e0ebc5d64017830e074c00b418787da00742138016829314ac10b4017803a011400b80bf8dea035200bc3ed008a007437a80d500f2007400b8045255e1e0405f86691a9635047b88d26817f0eb403686db1d4211241c882230df221343da86691d4e2f02036c091011a197c1664045808a01b4335866d080d011600e8427003a005c02292af0dea04ec05f404580da0ebc022406d83ca345c00e86f500da04b60988129001501b603c801d002e4abc68b86f5025a19ac6878bb71a261484036412d8856165c49e85b9001501163348134802f011400e81ab002e19a409641358cd632c2096c3b70ec901de261800a808b011400e86f500ee0356021800a817f090406a4077808a04b403b86db00f21be4426866b17aa2f5c05f8327175104b6022807700f219441118f29025a1c6c2cb866d0cd6052409a80d5814a03520a4c2230dea18ac2fb90af03e2061a096c04500ee01e4328822319220cdc31585f7215e04b4336866b0292061e2878b5482931bd409dc3ad03e104b6215812c826b1b6c03c86f910960c7c42987610cda19ac5b58b45030e08345a9412d8c5618bc36180b7092901de022801d05b60cda022c12d008a1b6c03c86f9109a0c2c00e80770cd22fac7fe8be109862f3c8b38bdd0626170a096c669008a01e403b8bf917d62f8428f866b1ffa3dbc5ee40778cd21b6c00b80790df2215c3be884d0f6a19b412c866b10360742022c017003a011411383ad02661552022c01d02661bd43f68b5d00ee14c46dd8419026a0eb4189872f0ffa0e82021c50b1109005e00e80450356010c00e804500f2005c19b40bf8616147c94682f71085005e05f86db002e1be408b884d0f6a0c2c952813a817f06ac19b86db05b6005c0968bb8808b19a43ab8d5a802f16740fb8887137e070c0df87150a1217d4726801702bd010e02183370361010e0d880790db6011437b884d00863494699851f0cd6345479a8d4d0bfe21846494043836201e436d80450dee21543b6884d061600740218f3502920f14102866d04762cd405f8b18840b3da4422891e808706c403c86db008a1bdc426830b003a05247ed866b03ca34444b785b90a3e10ac0368129121a010a036c6db06460b2c03641d383560072094c793049204a43d286c5065e1254316406d80da34620d8c8b900f21b6c02286f7109a007468b81b103a60eac3348d271a6a147c82080ab1ed9074e03c86db0dee21343da866917823a9c820822300c906c61858149822e04c474f8bb90277)) (q (ReplayFast.packedGroup 6 0x219443381050f1e1db41c385d9099a038c27c87fb26861c0c1ce85fd017103ee53a8ff906164a342018e850c5e29ec23a803d09da19dc14b409394fe024c06bca7b00f2096c24c409394fe23bc53c8a750f9a3a1202cca7314ea122c53b8a6f0ebe215402c92bd14fd01663af8867110619d427d8a7b0f2e13b47f4401d8cde29e2007c01d14fd0016049800524ee002a002c00500b2003c2158100800b01642c8800f000a276405b8b0f1551024e02c8591000a1ca42fa86cd00b206fc1d3800f08561ca400285130a0e002c7e38a130126066c0b981af10621a1414081891e1616da049c52d1551016602c8729000a204a02cc72901260dec3ee84e905d61a2c794860904e23ac402c409381261ca402cc059018e1742049ca130015016686894bd0769003e2b8800581261ca400285e301f61a7401f827d241900163eb800f0e521c6c2f585130016035c28680590126179c394929f048a06dc27d8507252a1a1450985130bc61b3435a8daf07e61a5c23f86eb098a0a0437a86150ba63bb40ae81b50352111414985b7017a081c0b2844b000a0e7c8a740d78e523fa439e80fb0fad024e3948831059618bc7948313001609bc0758dcc801f1b340df87290a1a141c2f382c8800b0f7c04980052102003c85e4005800a0654838400580be075406b84d90aba442480980052229035e8f49123244a453c16c80d70206067a0eac19303aa47a4912831d229d075626e84672076419c82782e103a90c7616c81d581ae07520cac0bb0189003e80090b3001e425a049d15923e648ec85f91bb225a48bc92180d709a6024c0ca43078116134c17e4181830214f2142c285054107a60f484150bb90aee04c82da803b00f415d8079124a212c92b8017007a21ec3348a790e8209040bd80eb14f629bc33b90b1003a16941838a74808b148402241c7a13a37a2017c5a3075a02ac0e382d4803700bc00d824e860f313c037430386062d946f0886d0cd602646d143038cda3782069c7f701a50bf618183a90f550bde06f83f485d301e414c42e389921f6a148cec71d8a1c720e3c1c705221e6a168c3250dfa140c79282d110ad0b6e120817a82470e440918e5485af12bc3e5409d8b460eb4220809c85a3088c3be84ba85971f7400542c9a5221c7215fc05b00150ade39581f2855b0df440642999c7a19ac33686691b922e4404e8e32852f16ac7618882852b01a401e40cf89c2033a147c66f14e108b63da830b051d064e0c98d01128235f40058131045a2d22133c3110482099a0c9c1931b010a3e19e86a7218d08b63368d7e83270edc61d89411afa4b2c0054131872a21aa06ac2971ca9024e2ae912c808f3cf424f8f3d00b2011c4898698808f0354023828f082e3cf4049819281ab01643158e9b1e7a3fa430680470b0a0a3c20b800b0c5e10b499f4047826218ac79e809301aa1c5438d8295008d04c679e86c322d208b409840d585321a3c06a42999e7a0164049869509361c4c27280478b1214ec023429580b21a5474d83d1251d0a3e02c80930e521a7434a826989ce1f6a0ecc4d9000901667df84cb224d014e02c8052828f0954135814722c201a430a81d901060ef45ae414784aa21a40a381d9094a1cbc1d684c0828f0df43958fa9028d06660cc82691c010a168a5898284df1094005400581ba0b5c002419984d206620b2d0db208e059488740eb905203aa136d399068107260e48a4680b710a402d928e84cf0e440bd425d8e561f7a037d0eb046e01ba12dc6770079096620f8433095d026e04d82578272223a12ac107002d000e119823f00061ff2083c06900f2041a125c1810c2d08f6188823c8493077c2b382bc848f1cac92e42458d6a3c12083c2450e56168c1d38fed1fd61c72027c107009d08f61d383930479091612281df057a091c3349094848f18541d3806d0cd20b8c01e91130ace18441e08323050a096c67a41fd862e07f2122c61516b908ee18d852482ff18540bf410987060422021c593008506062978180845f1fac3d3421f875a15520eac1d509a908662de8ff506a907ee04780930b1507ce1d383fa82f73ca407541278c42091a075c33701d618bc1d682350626049c194821f04760bbc10c40eb866e05e431780eb066e10b420180790c56324436286b703e61b34215859702f608ba0f9c1f30df903ae2ce86f50016144c394869503f603aa121c383241908f60fa83e880b71b0c02d8550817f10d421080be84774fa49c8862a8473165c384822a846b013400b418d817a081c225829282bf057c0c641bf8e5206fa0f1c7d503c508be31e8538845b1c4c1df420b804e00a430941f1890e4e0410541e3842a0f2a029c05326f501a60f192cb00d1078e0f883ab00d21fbc0f188fa844f09d41b542218eea38ea00cc01904dd085e84590a92002425c4e8908083e3085c00f81f12419085e2cd801683e3166c1bb801680d3166c034838f041907860f884eb0e6105fe7ea8fae821b3f5471b4069875601a2057c0af07820edc64540af98260ecc6144069821a1b44394821702fe145425281bf008201a41fb80ae82ff05fc0f042178b36043400b87770e7d078608686d106921b044aa410d8b36043403482170b46089a086c10d047a0c4c38093e9050d0436086822f03c20884116422f8836499a116c59b038908861808b5c821b) (q (ReplayFast.packedGroup 6 0xd4c2ab82a900a60284264806d058e06b4060820f00ba156406a812905fa027c8f282af23d501b601892af0de2010c36785a101860eb4034835b00060ff40ff88e900d9035606d80e120a1028636785a10de2010c01892af01860eb4034835b00060ff40ff88e90a36028403640c3805a009401880bf00861bc429586cf0186078c385827d0d3a132c02040c3805a168401292af0062010c37883ad0a561b3c47485510e5e320c96881b3000609f406183fd07fe03540f240c383fe1f1c34581b4815b1194107402d806202fc29585a121aa1b3c3788043005a085401281e30ffe082c05640a3803e0a6402bc10d0caa35b202ac0f30d39014e8be902d22de45dc0d59164805b089c10140299f520a040ba4025806208fc01486cf0de200c42958215005a014c012824a80a700a41d6802d0b3e010c36780ed04c21a4c73c402d8a56010c367802913aa1bc401892af017e0eb41b4843b0b42154c09580551cba028a014c031255e14ac38690d500a600a40168057040609cc01892af1136014a02bc2750a85014e295805326b21c2435e86f10186391c101864d06c20932029c70d0d7a1bc4295855326b2030c087820304e61932018d2af017e010c378852b0d9e015c0188027011a082c1ed86c88063014c8ea84190a56095c795812b0062098c2958e8300a64754295825708320b5c074830507ce066a074c52b00a61e2c79591d50832095c09580310d9e1bc41e88041043a24aa040c78b0a561c24386854d2242010202bc0570d7a21a202bc0530a561b3c38f83bd0135014e02b852b00a6094c1d6808080a7015c2958551017e0eb42ea805301010306825903d025a07c202bc0570de23b9202bc3ad1ce202fc02186f10a561b3c0aa91d500ae03043ea843b0062087416a40c18e1201041fb82c2817f030412083ad1ce203a40aa80bf0c5d03a602180c11e461ffa060c6bd1c9101de2e386f100ee1c2c94f40778b420e1402186f10d9e03e43ea87ff149a14ac0d083ad00d204ac401877704b6028c10d82d680874abc03b804301820ccc19683ad06b604e4056408186260204194407780863092036c31301e1010e03b80e906660cd4036808d006210642e38683083a1b0405f86f10a5606040d6854b008615a40bb92630289060619a806d01d20ccc3108de301820eb46fd85a1038501de36086cf06bd01b6060806d00ee20f2036c333075a4dec1208333075a4dec1968335030201b43fe8313083203c20a2c145041d06061d6852b0b3e06041ee937b056a39e2074c333075a014a060c6c10bbe14ac06085e51d05030639585c7075a03a40d980c081d31c4c2e383ad01d2069c060c20110c6030412240f184260b32040c68301e2020212dd155006103e607c8713118909163d082cc83f7007c37e41d59d6a3adc38e413b874e09ec918412f825e04ea0dfc40b1ddd06f63378da6836f404c838855d20c106d613e8698835f1c8c7da41a98fba144c342819b850611e202cc05903362a620cfcfbb022e019411186448337066c04c8a570cda2a720cdca9f152205ec339824114ad032e0cd87b50cda19a40cf80690dea003c0d48a6114ae09bc065862e8353003c04c80ab15320ecc1f783191559067e335866900f22b14548806902f6003c111929883371b5496c4195958206543348140832b19b43358a5b01322ad20c4c6d90dee21543b68b71226216ac0e786810cfe48f42eb40eb9e5203aa0bcc0990b85049e0fd812682e700140a04165803e24920a0cca502820c241e08d96828317840a08d0701ae0b720a0c3b31b2d04160ef82bd09c606f2022c30b10220112081c3b300b50406120892c81f703ec01e86690cd62fe404c8bda81f7097c57c409b8a56026a02dc38d00b601a45d592a101f6041467481010205041607d810501d609040a0410580b6041460d40d786fa21aa02dc0d700d22eac00f817319c619c40bc8b23109a20bc3da805b04460cec352816482e7062407d8f3502e506260a0801f19ca1b5c37c884d0f6a20bc0348bab00b6088c19d86a502ca338c04c8173995e19ac673405b80d22eac02d830301f605cc285830b0f6a01943dc811708063eea0b9ccaf02f61f9202dc06917564b2c674805b02e6338c0bc884d0aea19c4591831304460e443f34179803e2494675417381f64b2c674801f00d22eac897817919ca088c36b826c80b703ec4a6817300b6338a0b9c11701f61fb43f3416581f618943378403213e32ba07dc0fb00160e320a0cb230cda339a082c06905f62eaa07dc723065603ec081ceed152d040611790750606409c66640fba59601a45d580fb072a078207dc16103c21c9c54b8c1b199a052c18181430d9616841d3815d07c20f8c76c83d681af4b2c67440b99ce63f342308fb8815325fc0bd409387822a6202cc66915390126338801d8cd2298a007ca81001e23bc53c8005009201644778a79000a02e2007ca81015229c4049800f003a29fc4778a79000a44bc24580d6803b29c4117801c815300f487b80a88127128c540828f14f2002c53583b30782024c53640b9950241d40244093a58a29a202cc8ef14f22a04005800fa0ea003c4778a7904ba0504538404994e629dc53a848b0a3e0164049872301f629e4024872308b6147c36f887910ea1024209841114e20c047fc86750616220c14b8483102a) (ReplayFast.packedGroup 6 0x128c0fd884d06161ed4417807901560eb40608d770d3e03847b640c19b3e269412a8079004a051c0c980c11b31038629f819e8113050404487810329031e00582a2818b3eb46ab404996ce42740248600817713fc3798e8b09ce049445340118462004203bc9e300ee0aac852406d983a2eb466c8cc115321b6c7b1405f80be1c8c0029075018e46d46f683b480bf017c391883104fa49ca02fc7230d3a13ec94f86b7251e49cc418828120ea3bb4965869702ba017c002931f1006080426581010f6209cc37a8615042e061c036845b018a413c8149067060e4182036d0751dda4b2c391869709f60574002931f1006080493988310d3a0a0494f86b7251e132c03486b904464c4c25c8f7d0b0e081c06c81e1017a16dc05d8be726ba01b2063c0c70b9d035606a80c38c3237f404c80c316e503566d5866b1c05030e3368e02812b03942678094813b420c04e89fb0482349a04ec0d5060634bc06185a91a461c240708d2d13f6349c04e817a818703841898d2d018634a469786dd01aa0c0c0dc8da50cea13b434c40e193f6349c6958101171103560028d84818734ac5c4866911e1011e02388468183011c0c440bf808e0bf2058c04705e902b602387948153011c3ce40a3808e14d2050c0471069027e02387668137011c2404097808e1dfa04ac0470f7d004602380108117011c97a408980d21cb4044837d009502263348ca90766342a042c66d1c29020612080ea8057022471180851b1200ac1178e1902220202015c0891c4602146c48ddd00d22fdc0458c6d012a2b741ae8df7100e045c08d8121012e3a9c111802a812f011c28f808b18da1b9404287f100d22fdc1918a090f661edc3b1928d1c421c1c30286070cd61bfa04ac0891c4637740348bf7011631b4191902720ea37da045c0892596388a044c089170219b471040898fe2386404c87f105b63862042c08501123bb471140898dea116c0058804810b02546a48089010a388c04b8223011638643388b8106220e440404097810a388c0348bf71f3631b400f86fd109a1ed41f78ce0812b02140448a0d012a0afc70c4095810a388c32c808100d22fdc3388b810cd20b4467e408b82f642ac05880a881130214711806915ba2fdc84e8ddc810b02240428d48811301a456e8087872a012a042d2cb25d9020e08f822c810319bc6db407793c60254158918c80e701e432e406d80e60d02015c39900fe0d7433d815f0056074a02bc06d15da19a4335805715cd01b60d88a6480af02645634051822e00ba023c0470cd2292c02b8050808f01440238a4b00af0ecc4ae404780ae01e4023883710021bf2023c06d072e01dc041805700a20f3c00b86091e52094402b80790116022498e804723b101de02b806d072e1bd43d48a3300a20ecc4a7406d811602243338a330cda19ac46a80991391014602b807700a201e403680811eaa246a036c05700ee01b4083866902ca292a040c05700ee0594519805180ae01e403692e300ae0aec0438c4b010a022404080510ed2428a040c06d18964b8c27190eb00ae1cac15d8081011602240199481050a4762043c0570116021403c817b0c5e12c43d890ba810301dc03680570102059404382391465021e338837d10d62352040c07700da015c083823912361b6c03c86f900ad01de036808100ed020e33589ba80ef213403487c1010619a403b40838ede23b2040c84d0ad61b3440887c1010e022c04089690e56001402d857d03e6251a040c0690eaa236c1e088fc80ef00f43aa895c80db01dc42687c100d201b203bc05700f21bf2036c8df0eaa24da02bc057148a015c0368077119d01b602b806c80ef19a451580990cd6271202bc05700ed01f608f830280ef01f49658077126e0f04483407780ee01f6965898d12d20ebc497407787660edc965890080af200c52280570cd228aa02bc00500ad01b63368a4480af015c0368803140a021c045806911ee29442be88170ee61d544b1406d90061c242cb8a450cd208ac51540579006286a02ac443012d014e29082c480970584435805300aa015c0258027002a1b84127823a80af4b8c24e8e8480970c6c395869700a60c6c0c2805510d6198c39581610d0e1a7424e80f31d0a015c143926f0096006c9198513049e3f2c01582650a861ae42e78587025d015e09d805580a60c6c39584910dc2312c0cb869c80a70c6c395869700a60a3418d861b0e564b9a029c05302c20c6c395869d00aa01f42898ecb2461015618d811880a70c6c395816100a601547234053863604ec143403180a600c401280430419014e95780250a561c2435a81a5008100c695785a1149a009429586e90e9500b60168081008500b683a802d23aa10a401280171ab231ec1db8e3a805b41d43c5817f002e009605f8031004a01a41198083013500969578031004a00b4021c72b0bbd00b6385837d055a03bc1014025804a00c405f80430de214ac36780c3005a078c21184b7008100b6016803100ee02fc012827d00a61c2c014801f05321a5c091805680a716843788043017e00c4957802d01860eb4034835b00060a0436783fd03fe02b436785a10de2010c03b80bf00624abc01280c3075a01a41ad800307fa07fc05186cf0b421bc402180bf00624abc01680c3075a01a41ad800307fa07fc2ef868d0a561544139827d0502)))) (q (q (ReplayFast.packedGroup 6 0x16946e2808915d206fc6f480310b02066202ec001009a07f408386d50e5611340f9802b0df6212c92b831f006e31bc56f8f630f860c0c0188df8809b04cc0838c05173e0f045d6403780020e9c395831704320fec015c04d0056509c4018036805701d401580850cd20172042c02b0766336203ac05f006d013696580378056013403a8017010a19b4042808f012e021c66c8099006d021e04b808f00ea07ec42687b501520fbc08e8223022e01940bd80868153025c034808f010a2fcc04c8bd8812f19a4042408f964201341d98b36810b01346a2805d87663372026c02b00d2013402e8bf319b20214043c07500f238544928f432532213408b82230f8200bc6d84085809a01745bd804d010a017603a867100ba1134083837d00d2012c52f405d81c201d4083801f0056017411192990cd2337202ec31107222022026c075005601e4133805d009a002c111825d25320fe202ec07504ce01a402e407580ea36d43358e1e80eb081470b80991ecd01c6207808880bb2bdc01e405781062092027c069010d00de3358cac806b20744618dc4803701a46024009801205c2000c0eb1f42000413d8f571fd61abc35586cb1f8a1934027400981061de2000c00100ea002438b87110d621a7400d83b10b19006e00480750fba1c4434b93bf00b9000600d805d0002160c25a8001003618a4239807480370174000858309ca084420b40018002023c03a805d00121c4434e86970a2e0bbc06740018d5e1aac04b864d0d9600047318e53015a39ca000c71900ea025c02e808f08b6002438b86cd0e221b3c368803500ae145c28580cf05a60a240f782a9059a06b403884a7006e3ab4148801b000100d600486d30d5e1aac04b864d006a002436580a91f063e440568f40815301d4289805d1bda155c04b80dd01523d2c7a382af1e9d00d601b803b006a3ae40d68e8c815301d4285845b0d9a05641548b5c812f01d402b85130a2e017427080090e2e1c441a682f10d2d01d603a8e6c80bb39b402e807581123f142338fea80e300247c5405d80ae142c22d8fa11cda017400486cd0d9e1b447f38f8b1f8a037416c81db09b2025c3a284771fd60b7c03a81d900e202c405f81611eae00dc2ae8f1f27121284751405780121b4a027c6390531006e75d86391d59002600d804f0d22002473180571f81002600d800901521a44027808908c6037c73440a9809e031a00dc04f003609e413b8e5a8037191c00d800901121b3436580a90bda0c4c14c8659170d02a606080a9009e01e473940a98c8e013c36580e90531013e7f580090112119c7e2401b8012022436686cf0da20aa4027801b04fe42d405c404f8552013c05480d30012022407687b1017302e4077840d1cc503be22f84671cbd03b674e8e9108ce3912069c27905061aac357864d0d963e9c34885ed05d102a605480d301bf0a0c7ce40d3815200240448e691f82119c7f040a9801202242e6805785063e5c14180090112118c7d3404f809e0aa47e28009011202a4233846100ae3ee2054c0a9018f39cc060c2831f4d02a6004808908be3ecc02bc2e700121b3c1ea82a0809f3dcc1588f368013013c004803f1f4d013e00480910e3200fc046845b0d9a1b2c13b828304fa3d747398f791d3a3cec73881c90562034c463835304a9002600482831cda037c78f80f101be002402b80a90e2e1c640b38169009e070c0858ea2809f03c406f800900ae059c0548ee10e2e1c6436786d10216013a02bcfeb0d96015c00f831b0fe9002636580f11f4e037c05480c101da002413c80c681db03c436580ec8183037c36580f11f4e02a4060800901db01e402b40c18d5e1aac13c864c80133c4438b87190e22396c06081690012075206fc6af0d56037c7d387db01da18c47cb864d0c8e09c413c84e309ce3cb472d8f9d03f23e62076c0f501be03c43658fa700f21f6c26480cd08b60a6407691a904e209e47968e5b063614641008f9d0ba60bdc23640ed8c723e5a06fc0f107b2218c13b86af0d56193436580eb053209dc2e9828304fa116c076851301f203bc06f8e530c72398a06fc0df08da1d3c3a980f281f33d4c31c8fc081e70b8c27e40ed88b603b473980390fb60c3428c84c91fc2037c2ad40f1863603c400b80790c4d03c636586cd062623ea075c0791fd503060608ed681530c6c36686cb01520c4c0e240a981521c5c35987190d9e1b44135816f0fb24a1c3ed40c19cb6059c78840a98152030436582831f4e031e7cb91a9015b18e417440a981821b2c06380eb053203c40548f5d1ce600e473987db09920e047f88fcd0c763fdc34882e103b61ab40568fe08153030436580c701d60a6407880a91ca600e42ab8f4b0bda119c3488f5301be055c1348f4e8153030436580c701d60a6407886390c6e1f6c1c08e6300723f447e4869105c2076c0548fc081e303b47d0827d01df3c9c31c8f30818f031c03c80ed9e7609f47d340c78182031c18d822305161fd400f8fea818f0c6c06383130d961b340e240eb86261b3436586d1007e0ad41148f3a81d3394c731863b1ced031e06086b30fb1030613b8fa080cf02ac3848066811303040638131011103863348294818f081c96580888183022402f82dc8113031c06081730c2a0954044820e8183030400581408183031c15281c10cd2362c12a8069007a) (q (ReplayFast.packedGroup 6 0x3c090811b001a0aa40118405081614fc4db82f304120042024c1fb109a0c2c3da800f00460cec1f786a70a82102c6584047802e0e0c0068fa30151005e22680168067003415d80231bd21d6c019804d0706003418883a507860c0c023802f23ed011e011804d003e02246f484f103f621543b689cf1bae2dc405f91e080670034427800d216e003404080231a4e37a436a89cf08b60c0c01981fb008a21546eb8de70cd61db442085ab16e219f46d281cf008d00ce011800d010201746f4400d801a003c0248353033a08d2006c079001e02cc0fd884d0f6a0c2c062800d0446014c01984030e75014e0fd884d0f6a003411180c5001e0fbc37a909d00b100ce05981fb109a1ed4007800d04460fbc02486f500160fe4285847a801b012431780c5006607ec426830b001e100c77782c1001a090c0658ad6801b01240bd80c5080601b4015859503f6213418585410a3a02dc12c8433012e003431e403380ea03140fd88550eda21344088049001e1bd489f909d046e00cc067866d170a235c533869f00de12bc08b8115001609bc068802b16ee014a067c00f018a42741218aee818b03148428b6e818b0314336856b013a0ecc66240c58ad602741d98b1c816702cc58b866d190902ce0078049046a088c37a92990016005c91983f880eb0014024c023001e01248eb8043089a00de1d983ec80371a7c007c0690046003c002801b062642dc0bc8fbc8037003c00280692049003e03480b30e56113418d800f00960df403087e300360aec6e0401b8e560c6c2268069001e012c1be80610fc603ec011801b00ea2f744259257006e062a059c069004602cc5d68069057600f43368af0816701a401180b300360aec83640b380d2008c1d98bc10576097c579409f80461d6a04dc72f057d02560e6806080ab212c92b884d102201542d992490cc244d2045cb711b51019609e83b3018900d603c80231f7a00d494c8063826a33ba021c0fd19dd00960208042804709543378023004a19a465a8d1b0766373a012c0d700c5008e032808901c209540fd884d0f821ed400f8063004619a40288cd3006220ec662840f0d41008e12a81fb109a0c2c03280891da2009407087c10f6a007c031808b022e19a40288cc51076008c20186a0811709540fd884d01c2022c031402581c209540fd884d0f6a00943e0805100c50096031825503f60254012802b00ca0224251866919a6015467e409584aa07ec426830b00ca022401591cb019d0196070825503f62134417801f00c6025403282230a161ee4201869a812b018c070825503f6213408b808b907615d2023c04701c643c2031c063020e19a4338806906fa012c2268a6280c719c44378669172e0ecc594405590960c7c92b884d102244d42d982e50a46114c96980552491016e1a980af01650116084802f83ea005c017837903ee03ec02d81fb109a1f043da81f5008a19c4337806300a234541d98dbc808b07dc01781f5019100be0ee81f7255e07d41bc808b03f6215c3be88550eda213418587c10f6a007c1a985570bba3bec2678045012a30145178d5b0d3e0f4c08b80e505b2076c04f809b0eb21f242df83cd044a0fbc2558223057237140178b8c812b07740fd88550eda007c77d85a502a61bc404a404583f621543b681dd003e3bec2d281530de2011404acc6b0a6600aa022c1f5003e0de40fd884d03ba3bec33888550eda177426788570efa0c2c3da83530aae011458088d316860f4c0f482d903b6026c3e48739079a16fc92983ee808b007c0ee8efb0b4a054c378853303f62134337802b008a230a045c09d0606022c460801f1df607ec42a876d0bba215c3be835307a60b640ed80d317ca276c04a81a3079a0b440de40d38766033e3348cc4811741fc4604063970a040c59c404180820c441c887090e164cf2020c70b047a1c2c1d3804104fe0a041f0404184061c241d383cf0482010418880630112022c25a84b701cd022e3858311074e0f9412482cc80c70bfc0318709055205f416c8839019e123c8d384c90b62022a067c70d0e1207340558e551eee0d1c7b540c7818e35646788e3b078215ac63d40c7879e0882060c4bd011102ee2a4813681731d7402f80b9029a002c69a40b981721d72028c3ef023a088c02840b99a76020459a866d1a7102d637a82be8163496406a4001800202ea056c00103e502a6000835e8147000492f409780021daa049c0010439023e0008692810f1b9414d406d935e0892030c337009b013400b405d876e315a026c133009a01742268061020e01b4042cc7d15d203dc6f4406d820e180436a808500563d8c0838c57078201b2042c001056d0186083805d00c22e34083809680c30184176802b020e113402e804d257a212c18f83151d3e045c54a80850f86024a042c3c1199d018602e83150112041c026805d05da00ac042807510aa1db442587bb24ae213440886db06460184047808723ad025e3368e38810f0f04043408f9c520f0402d40878b5216f41aa8c6b21f60f241e3829d09ea028c04d80b52656072c2be857b0cc214a42464085820e01d442687b5023a3a7c0838c1c80eb4af439b405d809a07f4188805d0722088c03a885d00b64af44259257006d01d60838f9b18f90176044804d03fa041c02e8c7d1c52371436d84f30df63694426830b089a) (ReplayFast.packedGroup 6 0x3c30a8314801f0094017801f00d219a43378075001e19d42768a8b007a314402e804318e60a5c42c8c65104a000c041802c8057009c051400580560012027c5f9004e016402980550a3e210c7fc4029805223840274011802201ec62940118022016a03fc011031901f600880bc80f7004405740059122001203cc22f000901de195800480eb04fc002407380221d32037c01101b101b6180800480cf4b040024065a53e0012031c6eb00090186373800480bf00446a6405d802230da02cc01101710156008809c80a70044555405180222aca027c011179101260088aae808f004461a40418022296201fc0111ac100d60088c968067001450980b0806313ec002402f87320012016c00500be315c3348c5a80530044472928a804f1c8c00240258fa60012011ceed000900860d48004803f0e14002401ba0ea001200bd2cb000900560388e7c802701f407d401190060012004c11f0011003e0d78004801b017c002400b8a3e1b7c38340058016003c00f800b001a001400d400d801600340028022801b002c1d980050051002e013800b04de091c947400b801a002c1d980990069003604c80410049002e04c8041002d000e83a800b0062000a005c00d20ea002a006d075039a00b400740058cd60042000c00509f60002002c03f029e009a000c00d000a00042148015039a00ba000c00d00160002006c013001a1c8c01040139006004c02f8046801b017c00983531dda1274019800d008f0d4c3a6400d801a0d4c1494013a596200c0094033872a0a32009c05f01fe004c391800d0043142c96086b50bbe23e2009c005259631c46408723065603542d584ed1dda2a240278c350026208c41692570efa220c1599132800b144c019887d00661a140108183142627fc375818f022e1ad440180690b3200fc002850d095a175444885b50f62011c0248051001a035402983b715d5014617c8ae880932a1c0068a88808f00142e9805100aa0124149800d008e2e7c6198b11216641848c981ed0225015606a800d18c1014602880b901aa00342544053955e30d4028c1430093448c024901280670014000c033001a0002026c45b08a9012e22d80728093119c044404788960222015c59700550116384802a8087019c05440418cda004201bc5c50111007e0088105003d009e00f8010802b004400a801f8cd2000200ac105075a026a008c01f002a00441d98026800300040634035800241ea019c001053100be00087248053000468e40278002358a012c0011681008e0008dd0803f000467d401b800232da00bc001165500560008e4280230004008872b020a010405181ea8023000447d80010e56002c3ef8dcc801f00046e6400d8caa0222001c8fb0003006c008800f075a02ac0008e55059e09fc13e80c08003006c00780110002005c2bb4001801e000400d800d0006107421880250022005404980bb043d00560488616801f00940078023008600dc8eb40018036004403086ef0d6a005433a931f03ae007c394850d076a41f4000401f8022018437880250112003c0118027003e112c69a84471c01007e030801f245d009e00880610dde1bc4012801b0046030c71a88411c4900560078023004a004403086ef002a355471a83b319d9005600880610de20054012801f0112008c01391fd0896380433b8dfe804f018404483631c390056030801f2489000e006801b0292006c00a8003097e11f40174003800600344a2852f0a5a006c2d080270052131a017c00d00222514296802b0a3a0094011806103f6213440881990af100a600d800d03761442013c01b001a168403d8011128a1afc0308027014e0d14131808f05120a1c1c18682804f00344a285a1003614bc29684c6802b00346dd801b0022022428684390d061192001c01b001a168403d8015000614bc4a2401584460094011801100c207ec42687b500d20052012c01b001a1bd41ee82be8037009400d842b001a14b438480110b4201a401380310626029405489450baa049c2e780cd054e24ac1118034804f2d74012c01b001a276405a401b80221bd4005802b001a0044007802316ba00c409e801b0cd6355c1d98cee803701840fd8089004601546d4401780c2007c0144011801e008c0068011061e07340328062802300441b6800c802300340e681d1002d003e007801106fa01a4011804b089a006a007c00f002f02d4006401580860fbc812400f80220df4007800d00d2008c0138091002a02340e883dd049e231c18d80768023003400886e101690046007800d012a2d72007c025001b003c15d800c801f004400b8023001e2ab414f8ae8801f00bc0078023038d00be00b800f213a027a00dcae901962b9200bc0230022005c006800f0e5602b4015886b03be0df4276808506aa0dd200bc1fd0019004600682bb006600340078023075a005c0fd884d0f6a1f04023801b022e0044055891f00a207d401780c902c6333a008c033002e07ec426830b0f6a0e0c006800f002201142a086a700920cea022c017002201fc019801b022e0e0c022819080930c4c111879e808b005c0088045008e07ec42a876d03ba01240fd88550eda008c33584ab0bba389a024c0231b8a022c6dc40118066005c0448049003607ec42583830046013420580110daa3712026c43723e90046011840b1962))) (q (ReplayFast.packedGroup 4 0x144c00080111902052c575400180d200140118297006a2b846388001100d00760348002802701a400680310026000c008800b002b005c1db801c8027005c0058003002600541db8c76802b004c007800b076e004e0118005000638d4640801515d500060008012806b0004181402d800207ba014c00105bd009e000843e803f000402a401d80023162008c0011bd5002e0188003006a005c01f83c1008d000e017801f001600440028015003e002c00880710ce217e43718023003a001419186a90a42000a00ac11f06460052005c001003e004401180050052002c02a83b7159d002e000802d004e01dc2fc86e30646008c01b8051009e002c85b87b31fe6010201bc02d0bf21b8c1db851f0646009c01187f30d52299c2088641159100b60138077004600b456c4029804e01dc0088017000a00bc014807c805f005c000806e805b0edc02c4029823e1b8c191851f028605443bc87bd101605b40b580870ac2158c06d845101424ea447380390076151419f401f801a005c0394011802e003403980170cd2003c6424005802e00a2001c0450009000600b8001039a0042000c027000200dc00f869c8003009c03280610b421ae42a68003000201fc917401180f2004433780728013079c004402583ce015c2ec401f85060092007c025003e) (q (ReplayFast.packedGroup 3 0x1a4000803115d5000e00c800f00050006000800b000a00240174003802e001c0068069000600c463b4007876e0062000c06b0062009c00e8001000e006c06a8015003e0096006805f001e389200fc5ab00d20014012800a802b005400f4007801a007400080230092003c5714001803a00a400080070c3a00ac3824029801a38d2013d26d0025003e1db800e803301a400540018026003400d8031003a0354033806320e6012c419931b2646008c03480010cea0dec036807520c211dc26d802d00520134818815b07d623240db802720764b3400c4001802600740338063006211e40098069000a008c00d80d509da) (ReplayFast.packedGroup 1 0x18801d0026008400080250002004c0088e2b00d2001400b803319020c8c81384c315d5000600e80030046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37888 : (runProg 6 (evenMask 217) (s37888,get4 s37888 0) p37888).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h44 h46 h54 h64 h78 h79 h84 h93 h99 h108 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s37888 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3708,(R (R Z6727 u44 44) u108 108),(R u1 Z3 1)⟩,⟨(R Z809 u79 79),(R Z4636 u117 117),(R (R (R Z7755 u28 28) u44 44) u108 108),(R Z809 u79 79)⟩,⟨(R Z1706 u99 99),Z5403,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u57 Z2521 57),(R Z5806 u127 127),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z189,(R Z3996 u93 93),(R (R Z6913 u44 44) u108 108),Z189⟩,⟨(R u84 Z1010 84),(R Z4798 u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1874,(R Z5502 u127 127),Z1874,Z1874⟩,⟨Z2843,Z6044,Z2843,Z2843⟩⟩,⟨⟨(R u1 Z392 1),(R Z4315 u93 93),(R (R Z7198 u44 44) u108 108),(R u1 Z392 1)⟩,⟨(R Z1206 u56 56),(R Z5207 u127 127),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u120 Z2059 120),Z5589,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R Z3119 u116 116),(R (R Z6280 u44 44) u108 108),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z584,(R Z4454 u117 117),(R (R (R Z7484 u44 44) u108 108) u116 116),Z584⟩,⟨Z1427,(R Z5291 u127 127),Z1427,Z1427⟩,⟨Z2334,(R Z5679 u127 127),Z2334,Z2334⟩,⟨Z3445,Z6504,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3757,(R (R Z6775 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z859,Z4674,(R (R Z7814 u44 44) u108 108),Z859⟩,⟨Z1746,(R (R Z5427 u93 93) u117 117),Z1746,Z1746⟩,⟨Z2576,(R (R Z5834 u117 117) u127 127),Z2576,Z2576⟩⟩,⟨⟨(R u78 Z287 78),Z4044,(R (R Z6978 u44 44) u108 108),(R u78 Z287 78)⟩,⟨(R Z1072 u117 117),(R (R Z4825 u93 93) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1923 u117 117),(R Z5524 u93 93),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2941 57),Z6100,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z460,Z4352,(R Z7272 u99 99),Z460⟩,⟨Z1235,(R Z5227 u93 93),Z1235,Z1235⟩,⟨(R u57 Z2089 57),Z5608,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6340,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z632 78),Z4494,Z7582,(R u78 Z632 78)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5323 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z5707 u127 127),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3517,(R (R (R Z6554 u28 28) u44 44) u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3833,Z6818,(R u1 Z43 1)⟩,⟨(R u84 Z903 84),(R Z4708 u127 127),(R (R (R Z7844 u44 44) u108 108) u116 116),(R u84 Z903 84)⟩,⟨Z1764,Z5448,Z1764,Z1764⟩,⟨Z2635,(R Z5868 u127 127),Z2635,Z2635⟩⟩,⟨⟨(R u71 Z321 71),Z4226,(R Z7043 u28 28),(R u71 Z321 71)⟩,⟨Z1104,(R Z4845 u117 117),Z1104,Z1104⟩,⟨(R Z1973 u118 118),(R Z5545 u93 93),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2960 121),Z6152,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z493,(R Z4384 u93 93),(R (R Z7339 u44 44) u108 108),Z493⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5245,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5626,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3337,Z6406,Z3337,Z3337⟩⟩,⟨⟨(R u78 Z700 78),(R Z4540 u117 117),(R Z7633 u28 28),(R u78 Z700 78)⟩,⟨(R u31 Z1566 31),Z5346,(R u31 Z1566 31),(R u31 Z1566 31)⟩,⟨Z2428,(R Z5739 u117 117),Z2428,Z2428⟩,⟨Z3591,(R Z6634 u99 99),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3881,(R (R (R Z6865 u44 44) u99 99) u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨Z943,Z4778,Z943,Z943⟩,⟨Z1822,Z5475,Z1822,Z1822⟩,⟨(R u54 Z2722 54),Z6000,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u7 Z342 7),Z4264,(R (R (R Z7133 u28 28) u44 44) u108 108),(R u7 Z342 7)⟩,⟨(R u31 (R u7 Z1146 7) 31),Z4884,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R u71 Z2012 71),(R (R Z5565 u93 93) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3032 57),(R (R Z6218 u44 44) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z546,(R Z4414 u93 93),Z7428,Z546⟩,⟨Z1375,(R Z5267 u127 127),Z1375,Z1375⟩,⟨(R Z2212 u44 44),(R Z5646 u127 127),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3385,Z6446,Z3385,Z3385⟩⟩,⟨⟨Z765,Z4590,(R (R (R Z7693 u28 28) u44 44) u108 108),Z765⟩,⟨(R Z1654 u95 95),Z5376,(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨Z2488,(R Z5770 u117 117),Z2488,Z2488⟩,⟨Z3644,(R Z6682 u116 116),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3716,Z6748,(R u1 Z13 1)⟩,⟨(R u1 Z821 1),(R Z4645 u127 127),(R Z7762 u28 28),(R u1 Z821 1)⟩,⟨Z1720,(R Z5413 u117 117),Z1720,Z1720⟩,⟨(R u121 Z2535 121),(R Z5816 u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4010,(R (R Z6928 u44 44) u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4808,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1888,(R Z5509 u93 93),Z1888,Z1888⟩,⟨(R u120 Z2858 120),Z6060,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u65 Z418 65),Z4320,(R (R Z7223 u44 44) u108 108),(R u65 Z418 65)⟩,⟨(R u120 Z1212 120),Z5211,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2067,Z5593,Z2067,Z2067⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6296,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z594 u108 108),Z4464,Z7506,(R Z594 u108 108)⟩,⟨(R u84 Z1431 84),(R Z5299 u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2344,(R Z5686 u127 127),Z2344,Z2344⟩,⟨Z3469,Z6516,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3762,(R (R Z6789 u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z882,Z4686,(R Z7822 u99 99),Z882⟩,⟨Z1752,Z5432,Z1752,Z1752⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z5842 u127 127),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨Z292,Z4196,(R (R Z6988 u44 44) u108 108),Z292⟩,⟨Z1076,Z4830,Z1076,Z1076⟩,⟨(R u54 Z1934 54),(R (R Z5528 u93 93) u117 117),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6112,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u78 Z472 78),Z4362,(R Z7281 u116 116),(R u78 Z472 78)⟩,⟨(R u57 Z1250 57),(R (R Z5231 u93 93) u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2100 57),Z5612,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6356,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4500 u117 117),(R (R (R Z7593 u28 28) u44 44) u108 108),(R u78 Z681 78)⟩,⟨(R u126 Z1544 126),(R Z5329 u93 93),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2404,Z5719,Z2404,Z2404⟩,⟨Z3524,(R (R Z6564 u28 28) u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,Z6826,(R u65 Z63 65)⟩,⟨Z908,(R (R Z4718 u117 117) u127 127),Z908,Z908⟩,⟨Z1771,Z5455,Z1771,Z1771⟩,⟨(R Z2661 u116 116),Z5960,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4234,(R (R Z7064 u44 44) u108 108),(R u71 Z328 71)⟩,⟨(R Z1124 u118 118),(R Z4858 u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1977,(R (R Z5550 u93 93) u127 127),Z1977,Z1977⟩,⟨(R u121 Z2964 121),Z6168,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z517,(R Z4392 u93 93),(R (R (R Z7358 u28 28) u44 44) u108 108),Z517⟩,⟨Z1336,Z5249,Z1336,Z1336⟩,⟨Z2171,(R Z5631 u127 127),Z2171,Z2171⟩,⟨Z3353,Z6420,Z3353,Z3353⟩⟩,⟨⟨(R u78 Z704 78),(R Z4551 u127 127),(R Z7641 u116 116),(R u78 Z704 78)⟩,⟨(R u31 Z1572 31),(R Z5351 u127 127),(R u31 Z1572 31),(R u31 Z1572 31)⟩,⟨(R Z2449 u79 79),Z5745,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3610,(R Z6642 u99 99),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3895,Z6871,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z950 84),Z4784,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1831,Z5483,Z1831,Z1831⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6010,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u71 Z362 71),Z4286,Z7158,(R u71 Z362 71)⟩,⟨(R u71 Z1161 71),(R Z4893 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2023 71),(R Z5570 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3047 121),Z6232,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z557,(R (R Z4419 u93 93) u127 127),(R Z7447 u28 28),Z557⟩,⟨(R Z1388 u95 95),Z5272,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R (R Z2236 u99 99) u108 108),Z5657,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3413,Z6464,Z3413,Z3413⟩⟩,⟨⟨Z778,Z4596,(R (R (R Z7714 u44 44) u99 99) u108 108),Z778⟩,⟨Z1658,Z5383,Z1658,Z1658⟩,⟨Z2500,(R Z5778 u127 127),Z2500,Z2500⟩,⟨Z3651,(R (R Z6692 u44 44) u108 108),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,Z6758,(R u1 Z18 1)⟩,⟨(R u65 Z840 65),Z4654,(R (R Z7766 u28 28) u116 116),(R u65 Z840 65)⟩,⟨Z1729,(R Z5419 u93 93),Z1729,Z1729⟩,⟨(R u121 Z2548 121),(R Z5822 u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4022,Z6959,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,(R Z4815 u93 93),Z1023,Z1023⟩,⟨Z1897,(R Z5513 u93 93),Z1897,Z1897⟩,⟨(R u120 Z2914 120),(R Z6074 u99 99),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u65 Z430 65),Z4334,Z7235,(R u65 Z430 65)⟩,⟨(R u84 Z1219 84),Z5216,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u120 Z2072 120),Z5599,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u126 Z3200 126),(R Z6310 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z598 u108 108),Z4470,(R (R (R Z7527 u28 28) u44 44) u108 108),(R Z598 u108 108)⟩,⟨Z1436,Z5305,Z1436,Z1436⟩,⟨(R u126 Z2377 126),Z5693,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3489,(R Z6526 u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3789,(R (R Z6802 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R Z887 u20 20),(R Z4690 u127 127),(R (R (R Z7829 u44 44) u99 99) u108 108),(R Z887 u20 20)⟩,⟨Z1756,Z5436,Z1756,Z1756⟩,⟨Z2613,(R Z5853 u117 117),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z304 7),Z4209,(R Z7016 u99 99),(R u7 Z304 7)⟩,⟨Z1082,(R Z4834 u117 117),Z1082,Z1082⟩,⟨Z1951,(R Z5536 u93 93),Z1951,Z1951⟩,⟨(R u121 Z2952 121),Z6124,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4368 u127 127),Z7301,(R u78 Z478 78)⟩,⟨(R u121 Z1271 121),Z5236,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2119 121),Z5617,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3318,(R Z6374 u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u78 Z686 78),Z4518,(R (R (R Z7614 u44 44) u99 99) u108 108),(R u78 Z686 78)⟩,⟨(R u31 Z1556 31),(R (R Z5336 u93 93) u117 117),(R u31 Z1556 31),(R u31 Z1556 31)⟩,⟨Z2412,Z5726,Z2412,Z2412⟩,⟨Z3550,Z6612,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R Z6837 u116 116),(R u65 Z67 65)⟩,⟨Z917,(R Z4731 u127 127),Z917,Z917⟩,⟨Z1782,(R Z5460 u117 117),Z1782,Z1782⟩,⟨(R Z2665 u99 99),Z5976,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨Z334,Z4248,Z7089,Z334⟩,⟨(R Z1128 u118 118),Z4868,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1987 7),(R Z5554 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6184,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z523,(R Z4401 u93 93),Z7383,Z523⟩,⟨Z1340,Z5258,Z1340,Z1340⟩,⟨(R Z2186 u108 108),Z5636,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3372,Z6428,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z716 7),Z4566,(R (R Z7671 u99 99) u116 116),(R u7 Z716 7)⟩,⟨(R u31 Z1614 31),(R Z5359 u117 117),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z5752 u127 127),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3616,(R Z6650 u99 99),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3967,(R (R Z6878 u44 44) u108 108),(R Z164 u20 20)⟩,⟨(R u84 Z997 84),Z4788,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R (R Z1865 u99 99) u108 108) u116 116),Z5489,(R (R (R Z1865 u99 99) u108 108) u116 116),(R (R (R Z1865 u99 99) u108 108) u116 116)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6020,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u71 Z366 71),Z4295,(R (R Z7163 u44 44) u108 108),(R u71 Z366 71)⟩,⟨(R u71 Z1174 71),(R Z5194 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2035,(R Z5575 u93 93),Z2035,Z2035⟩,⟨(R u121 Z3060 121),Z6248,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4430,(R Z7468 u99 99),(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1392 u95 95),Z5277,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R (R Z2240 u99 99) u108 108),Z5663,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3425,Z6476,Z3425,Z3425⟩⟩,⟨⟨Z783,(R Z4608 u117 117),(R (R Z7727 u44 44) u108 108),Z783⟩,⟨(R u1 Z1672 1),Z5390,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2504,Z5790,Z2504,Z2504⟩,⟨Z3670,(R Z6702 u116 116),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3750,Z6767,(R u65 Z22 65)⟩,⟨(R u65 Z849 65),Z4666,(R Z7806 u116 116),(R u65 Z849 65)⟩,⟨Z1740,(R Z5423 u93 93),Z1740,Z1740⟩,⟨Z2564,(R Z5827 u127 127),Z2564,Z2564⟩⟩,⟨⟨(R Z269 u14 14),Z4031,Z6971,(R Z269 u14 14)⟩,⟨Z1046,(R Z4820 u93 93),Z1046,Z1046⟩,⟨Z1919,(R (R Z5517 u93 93) u117 117),Z1919,Z1919⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),(R (R Z6088 u44 44) u108 108),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨Z443,Z4346,(R Z7251 u28 28),Z443⟩,⟨(R u120 Z1224 120),(R Z5222 u93 93),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u120 Z2076 120),Z5603,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u126 Z3206 126),Z6326,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z620 u14 14),Z4486,Z7567,(R Z620 u14 14)⟩,⟨(R u84 Z1440 84),(R Z5312 u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u126 Z2386 126),(R Z5698 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3500,(R Z6546 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3821,Z6812,(R u1 Z38 1)⟩,⟨Z897,Z4702,(R (R Z7837 u44 44) u108 108),Z897⟩,⟨Z1760,Z5441,Z1760,Z1760⟩,⟨Z2623,(R (R Z5859 u117 117) u127 127),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z316 7),Z4216,(R (R Z7023 u44 44) u108 108),(R u7 Z316 7)⟩,⟨(R u54 Z1089 54),Z4840,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1961,(R (R Z5541 u93 93) u127 127),Z1961,Z1961⟩,⟨(R u121 Z2956 121),Z6138,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u78 Z484 78),(R Z4372 u93 93),Z7326,(R u78 Z484 78)⟩,⟨Z1288,Z5240,Z1288,Z1288⟩,⟨(R u121 Z2126 121),(R Z5621 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3323,Z6392,Z3323,Z3323⟩⟩,⟨⟨(R u78 Z693 78),Z4530,(R (R Z7627 u44 44) u108 108),(R u78 Z693 78)⟩,⟨(R u31 Z1562 31),Z5342,(R u31 Z1562 31),(R u31 Z1562 31)⟩,⟨Z2423,Z5732,Z2423,Z2423⟩,⟨Z3570,(R Z6622 u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R Z6845 u28 28),(R u65 Z71 65)⟩,⟨(R Z938 u20 20),Z4771,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1791,Z5468,Z1791,Z1791⟩,⟨Z2680,Z5988,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z338 7),Z4254,Z7112,(R u7 Z338 7)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R Z4875 u127 127),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R u7 Z1995 7),(R Z5560 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3021 57),(R Z6196 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4405 u93 93) u117 117),(R (R (R Z7393 u44 44) u108 108) u116 116),(R Z541 u79 79)⟩,⟨(R u31 Z1358 31),Z5262,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2202,Z5641,Z2202,Z2202⟩,⟨Z3378,(R (R Z6436 u44 44) u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z723 7),Z4584,(R Z7676 u116 116),(R u7 Z723 7)⟩,⟨Z1649,Z5365,Z1649,Z1649⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z5760 u127 127),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3632,Z6664,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3987,Z6895,(R u84 Z183 84)⟩,⟨(R u84 Z1002 84),Z4793,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R Z1869 u99 99) u108 108) u116 116),(R Z5495 u117 117),(R (R (R Z1869 u99 99) u108 108) u116 116),(R (R (R Z1869 u99 99) u108 108) u116 116)⟩,⟨Z2838,Z6028,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z370 71),Z4308,Z7176,(R u71 Z370 71)⟩,⟨Z1196,Z5201,Z1196,Z1196⟩,⟨(R Z2053 u56 56),(R (R Z5580 u93 93) u127 127),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6268 u99 99),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z577,Z4447,Z7474,Z577⟩,⟨Z1423,Z5285,Z1423,Z1423⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5671 u127 127),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3433,(R Z6486 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u78 Z798 78),Z4622,(R (R (R (R Z7750 u28 28) u44 44) u99 99) u108 108),(R u78 Z798 78)⟩,⟨(R u65 Z1694 65),Z5397,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2509 57),Z5796,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3690,(R Z6712 u116 116),Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3710,(R Z6738 u28 28),(R u1 Z5 1)⟩,⟨Z811,Z4642,(R (R Z7757 u28 28) u116 116),Z811⟩,⟨Z1712,(R Z5404 u117 117),Z1712,Z1712⟩,⟨(R u57 Z2522 57),(R Z5807 u117 117),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z194,Z3998,Z6920,Z194⟩,⟨(R u84 Z1013 84),(R Z4799 u93 93),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1876,(R Z5504 u117 117),Z1876,Z1876⟩,⟨(R Z2848 u56 56),Z6048,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4316 u93 93),Z7209,(R u1 Z398 1)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5208 u93 93),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2061,Z5590,Z2061,Z2061⟩,⟨(R Z3120 u108 108),Z6284,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z586,(R Z4455 u117 117),Z7495,Z586⟩,⟨(R u84 Z1428 84),(R Z5294 u117 117),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2336,Z5680,Z2336,Z2336⟩,⟨Z3446,(R Z6506 u99 99),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3758,Z6776,(R u65 Z27 65)⟩,⟨Z864,Z4675,(R Z7817 u116 116),Z864⟩,⟨Z1749,(R Z5429 u93 93),Z1749,Z1749⟩,⟨(R u54 Z2579 54),(R Z5837 u127 127),(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4046 u127 127),(R Z6980 u116 116),(R u78 Z288 78)⟩,⟨(R (R Z1073 u93 93) u117 117),Z4826,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1924,(R Z5525 u93 93),Z1924,Z1924⟩,⟨(R u57 Z2945 57),Z6102,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4354 u117 117),(R (R (R Z7274 u44 44) u99 99) u108 108),(R Z461 u14 14)⟩,⟨(R u57 Z1239 57),(R Z5228 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2095 57),Z5609,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6344 u116 116),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4495,(R (R Z7584 u44 44) u108 108),(R (R Z651 u79 79) u93 93)⟩,⟨(R u126 Z1539 126),(R Z5326 u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z5710,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3519,(R (R (R Z6556 u28 28) u44 44) u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3835,(R Z6822 u99 99),(R u1 Z44 1)⟩,⟨(R u84 Z904 84),(R Z4714 u117 117),(R (R (R Z7849 u44 44) u108 108) u116 116),(R u84 Z904 84)⟩,⟨Z1767,(R Z5450 u117 117),Z1767,Z1767⟩,⟨Z2637,(R (R Z5871 u117 117) u127 127),Z2637,Z2637⟩⟩,⟨⟨(R u71 Z322 71),Z4228,Z7047,(R u71 Z322 71)⟩,⟨Z1105,(R Z4848 u127 127),Z1105,Z1105⟩,⟨(R Z1974 u118 118),(R Z5546 u93 93),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2961 121),Z6160,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z503,(R Z4386 u93 93),(R Z7341 u116 116),Z503⟩,⟨Z1317,(R Z5246 u127 127),Z1317,Z1317⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5627,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3341,Z6408,Z3341,Z3341⟩⟩,⟨⟨(R u78 Z701 78),Z4546,(R Z7636 u99 99),(R u78 Z701 78)⟩,⟨(R u31 Z1568 31),Z5347,(R u31 Z1568 31),(R u31 Z1568 31)⟩,⟨Z2429,Z5741,Z2429,Z2429⟩,⟨Z3596,(R Z6636 u99 99),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3882,(R Z6868 u99 99),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z945 84),(R Z4780 u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1824,Z5476,Z1824,Z1824⟩,⟨(R u54 Z2729 54),(R Z6002 u99 99),(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u7 Z343 7),Z4266,(R Z7134 u28 28),(R u7 Z343 7)⟩,⟨(R u7 Z1148 7),Z4889,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2013 71),(R Z5566 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3033 57),(R (R Z6220 u44 44) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z547,(R Z4415 u93 93),(R (R Z7440 u44 44) u108 108),Z547⟩,⟨Z1376,Z5268,Z1376,Z1376⟩,⟨(R Z2213 u44 44),(R Z5648 u117 117),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3386,Z6448,Z3386,Z3386⟩⟩,⟨⟨Z775,Z4592,(R (R Z7708 u44 44) u108 108),Z775⟩,⟨(R Z1655 u95 95),(R Z5378 u117 117),(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨Z2489,(R Z5773 u127 127),Z2489,Z2489⟩,⟨Z3645,(R Z6684 u116 116),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3718,Z6752,(R u1 Z15 1)⟩,⟨(R u1 Z823 1),(R Z4646 u127 127),(R (R (R Z7763 u28 28) u44 44) u108 108),(R u1 Z823 1)⟩,⟨Z1723,(R (R Z5414 u117 117) u127 127),Z1723,Z1723⟩,⟨(R u121 Z2541 121),Z5817,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4012,(R (R Z6942 u44 44) u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4809 u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1893,(R Z5510 u93 93),Z1893,Z1893⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6064 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z424 65),Z4322,Z7227,(R u65 Z424 65)⟩,⟨(R u84 Z1213 84),Z5212,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u120 Z2068 120),(R Z5594 u117 117),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u126 Z3195 126),Z6300,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z595 u108 108),(R Z4466 u127 127),(R (R Z7508 u44 44) u108 108),(R Z595 u108 108)⟩,⟨Z1432,Z5301,Z1432,Z1432⟩,⟨Z2345,(R Z5689 u117 117),Z2345,Z2345⟩,⟨Z3470,(R (R Z6518 u44 44) u108 108),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,Z6790,(R u65 Z31 65)⟩,⟨Z884,Z4687,(R (R (R Z7823 u44 44) u99 99) u108 108),Z884⟩,⟨Z1753,Z5433,Z1753,Z1753⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z5846 u127 127),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4197 u93 93),(R Z6995 u28 28),(R u78 Z293 78)⟩,⟨Z1077,Z4831,Z1077,Z1077⟩,⟨(R u54 Z1936 54),(R (R Z5531 u93 93) u127 127),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u121 Z2949 121),Z6116,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u78 Z473 78),Z4364,(R (R Z7287 u44 44) u108 108),(R u78 Z473 78)⟩,⟨(R u57 Z1253 57),(R Z5233 u93 93),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2112 121),(R Z5613 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6360,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u78 Z682 78),Z4506,(R Z7594 u28 28),(R u78 Z682 78)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z5333 u93 93),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2407,Z5720,Z2407,Z2407⟩,⟨Z3545,(R Z6568 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3858,(R Z6827 u116 116),(R u65 Z64 65)⟩,⟨Z909,(R (R Z4719 u117 117) u127 127),Z909,Z909⟩,⟨Z1773,Z5456,Z1773,Z1773⟩,⟨(R (R Z2662 u99 99) u116 116),Z5964,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4235,(R Z7072 u28 28),(R u71 Z329 71)⟩,⟨(R Z1125 u118 118),Z4862,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1981 7),(R Z5551 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6172,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z518,(R Z4394 u93 93),(R Z7359 u28 28),Z518⟩,⟨Z1337,Z5252,Z1337,Z1337⟩,⟨Z2180,Z5632,Z2180,Z2180⟩,⟨Z3355,(R Z6422 u99 99),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z707 7),Z4554,(R Z7646 u28 28),(R u7 Z707 7)⟩,⟨(R u31 Z1574 31),Z5354,(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z5746 u127 127),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3611,(R Z6644 u99 99),Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z141,(R Z3919 u93 93),(R Z6872 u116 116),Z141⟩,⟨(R u84 Z952 84),(R Z4785 u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1834,(R Z5484 u117 117),Z1834,Z1834⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6012,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u71 Z363 71),Z4290,(R (R Z7159 u44 44) u108 108),(R u71 Z363 71)⟩,⟨(R u71 Z1165 71),(R Z4897 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2024 u99 99),(R (R Z5571 u93 93) u127 127),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u121 Z3048 121),Z6236,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4420 u93 93) u127 127),(R (R (R Z7449 u28 28) u44 44) u108 108),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1389 u95 95),(R Z5273 u117 117),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z5659 u117 117),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3415,(R Z6468 u99 99),Z3415,Z3415⟩⟩,⟨⟨(R Z779 u14 14),Z4598,(R (R Z7716 u99 99) u116 116),(R Z779 u14 14)⟩,⟨Z1659,Z5384,Z1659,Z1659⟩,⟨(R Z2501 u108 108),(R Z5782 u127 127),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3663,(R (R (R Z6694 u44 44) u108 108) u116 116),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3737,(R (R Z6760 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R u65 Z843 65),Z4655,(R Z7797 u99 99),(R u65 Z843 65)⟩,⟨Z1732,(R Z5420 u93 93),Z1732,Z1732⟩,⟨(R Z2556 u117 117),Z5823,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4026,(R Z6964 u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1025,(R Z4817 u93 93),Z1025,Z1025⟩,⟨Z1898,(R Z5514 u93 93),Z1898,Z1898⟩,⟨(R u120 Z2924 120),(R Z6076 u99 99),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u65 Z431 65),Z4336,Z7242,(R u65 Z431 65)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5217,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u120 Z2073 120),Z5600,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u126 Z3202 126),(R Z6312 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z599,Z4474,(R (R (R Z7548 u44 44) u99 99) u108 108),Z599⟩,⟨(R u84 Z1437 84),(R Z5306 u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u126 Z2380 126),(R Z5694 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3491,(R Z6528 u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z35,Z3793,Z6806,Z35⟩,⟨(R u84 Z891 84),(R Z4691 u127 127),(R (R Z7830 u99 99) u116 116),(R u84 Z891 84)⟩,⟨Z1757,Z5437,Z1757,Z1757⟩,⟨Z2616,Z5855,Z2616,Z2616⟩⟩,⟨⟨(R u7 Z305 7),Z4210,(R (R (R Z7018 u44 44) u99 99) u108 108),(R u7 Z305 7)⟩,⟨(R u54 Z1083 54),(R Z4837 u127 127),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1952,(R Z5537 u93 93),Z1952,Z1952⟩,⟨(R u121 Z2953 121),Z6128,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u78 Z479 78),(R Z4369 u93 93),Z7308,(R u78 Z479 78)⟩,⟨(R u121 Z1276 121),Z5237,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2121 121),Z5618,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3319,(R Z6376 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z689 78),Z4524,(R Z7615 u99 99),(R u78 Z689 78)⟩,⟨(R u31 Z1557 31),(R (R Z5339 u93 93) u127 127),(R u31 Z1557 31),(R u31 Z1557 31)⟩,⟨Z2413,(R Z5728 u117 117),Z2413,Z2413⟩,⟨Z3563,(R (R Z6614 u44 44) u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3862,(R (R Z6841 u28 28) u99 99),(R u65 Z68 65)⟩,⟨Z928,(R Z4732 u127 127),Z928,Z928⟩,⟨Z1787,(R Z5463 u127 127),Z1787,Z1787⟩,⟨Z2668,Z5978,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z335 7),(R Z4249 u127 127),(R (R Z7091 u44 44) u108 108),(R u7 Z335 7)⟩,⟨Z1129,Z4869,Z1129,Z1129⟩,⟨(R u7 Z1990 7),(R (R Z5555 u93 93) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3018,Z6188,Z3018,Z3018⟩⟩,⟨⟨Z529,(R Z4402 u93 93),(R (R Z7384 u44 44) u108 108),Z529⟩,⟨Z1341,Z5259,Z1341,Z1341⟩,⟨Z2187,(R Z5637 u127 127),Z2187,Z2187⟩,⟨Z3373,Z6430,Z3373,Z3373⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z4570,(R Z7672 u99 99),(R u31 (R u7 Z719 7) 31)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5362 u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2454,Z5753,Z2454,Z2454⟩,⟨Z3619,(R Z6652 u99 99),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3984,(R (R (R Z6879 u44 44) u108 108) u116 116),(R Z165 u20 20)⟩,⟨(R u84 Z998 84),Z4789,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z5490 u117 117),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z6022 u116 116),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4298 u117 117),(R (R Z7167 u44 44) u108 108),(R u71 Z367 71)⟩,⟨(R Z1177 u95 95),Z5195,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2041,(R (R Z5576 u93 93) u127 127),Z2041,Z2041⟩,⟨(R Z3069 u127 127),Z6252,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z573,Z4434,(R (R (R Z7470 u44 44) u99 99) u108 108),Z573⟩,⟨(R Z1393 u95 95),Z5280,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2241 u99 99),Z5665,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3427,(R (R Z6478 u44 44) u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u78 Z795 78),Z4614,(R (R (R Z7728 u44 44) u108 108) u116 116),(R u78 Z795 78)⟩,⟨(R u1 Z1678 1),Z5391,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2505 u108 108),Z5791,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3672,(R Z6704 u116 116),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3752,Z6768,(R u65 Z23 65)⟩,⟨(R u65 Z853 65),Z4667,(R (R Z7808 u44 44) u108 108),(R u65 Z853 65)⟩,⟨Z1741,(R Z5424 u93 93),Z1741,Z1741⟩,⟨Z2570,(R Z5828 u117 117),Z2570,Z2570⟩⟩,⟨⟨Z270,(R Z4034 u117 117),(R Z6972 u28 28),Z270⟩,⟨Z1047,(R Z4821 u93 93),Z1047,Z1047⟩,⟨(R Z1920 u117 117),(R Z5519 u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u120 (R Z2928 u118 118) 120),Z6092,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨Z450,Z4347,(R (R (R Z7253 u28 28) u44 44) u108 108),Z450⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z5224 u93 93),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z2078,(R Z5604 u117 117),Z2078,Z2078⟩,⟨(R u126 Z3209 126),Z6328,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z621 u14 14),Z4489,(R Z7571 u99 99),(R Z621 u14 14)⟩,⟨Z1443,(R Z5313 u93 93),Z1443,Z1443⟩,⟨(R u126 Z2388 126),(R Z5701 u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3501,(R Z6548 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R (R Z6814 u44 44) u108 108),(R u1 Z39 1)⟩,⟨Z899,Z4703,(R (R (R Z7838 u44 44) u108 108) u116 116),Z899⟩,⟨Z1761,Z5445,Z1761,Z1761⟩,⟨Z2632,(R Z5862 u127 127),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z317 7),Z4218,(R Z7025 u116 116),(R u7 Z317 7)⟩,⟨(R u54 Z1092 54),Z4841,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1963,(R Z5542 u93 93),Z1963,Z1963⟩,⟨(R u121 Z2957 121),(R Z6142 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u78 Z485 78),(R Z4374 u93 93),(R (R Z7328 u44 44) u108 108),(R u78 Z485 78)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5241,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2128 121),Z5623,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3325,(R Z6394 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u78 Z695 78),Z4531,(R (R (R Z7628 u44 44) u108 108) u116 116),(R u78 Z695 78)⟩,⟨(R u31 Z1563 31),Z5343,(R u31 Z1563 31),(R u31 Z1563 31)⟩,⟨Z2425,(R Z5734 u117 117),Z2425,Z2425⟩,⟨Z3572,(R Z6624 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z88,Z3868,Z6857,Z88⟩,⟨(R Z940 u20 20),Z4772,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1818,(R Z5469 u117 117),Z1818,Z1818⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z5990 u28 28),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z339 7),Z4255,(R (R Z7114 u44 44) u108 108),(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),Z4876,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1996 7),(R Z5561 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3022 57),(R Z6208 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z543,(R (R Z4406 u93 93) u117 117),Z7417,Z543⟩,⟨(R u31 Z1359 31),Z5263,(R u31 Z1359 31),(R u31 Z1359 31)⟩,⟨Z2204,(R Z5642 u127 127),Z2204,Z2204⟩,⟨Z3380,Z6440,Z3380,Z3380⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R Z4585 u127 127),Z7677,(R u31 (R u7 Z725 7) 31)⟩,⟨Z1651,Z5366,Z1651,Z1651⟩,⟨(R (R Z2479 u44 44) u64 64),Z5761,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3635,(R Z6668 u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3988,Z6905,(R u84 Z184 84)⟩,⟨(R u84 Z1004 84),Z4794,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1870 u108 108) u116 116),Z5497,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2839,Z6032,Z2839,Z2839⟩⟩,⟨⟨Z386,(R Z4310 u127 127),Z7182,Z386⟩,⟨(R Z1203 u20 20),Z5202,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2054 u56 56),(R (R Z5582 u93 93) u117 117),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6270,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z578,Z4448,(R (R Z7475 u44 44) u108 108),Z578⟩,⟨Z1424,Z5286,Z1424,Z1424⟩,⟨(R (R Z2318 u46 46) u61 61),Z5673,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3437,(R Z6488 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u78 Z799 78),Z4624,(R (R Z7751 u28 28) u99 99),(R u78 Z799 78)⟩,⟨(R u65 Z1695 65),Z5398,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2512 57),Z5800,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3691,Z6715,Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3713,Z6742,(R u1 Z6 1)⟩,⟨(R u1 Z814 1),Z4643,(R (R (R Z7759 u28 28) u44 44) u108 108),(R u1 Z814 1)⟩,⟨Z1714,(R Z5407 u127 127),Z1714,Z1714⟩,⟨(R u57 Z2524 57),(R Z5810 u127 127),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4002,Z6921,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1017 84),Z4800,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1879,(R (R Z5505 u117 117) u127 127),Z1879,Z1879⟩,⟨(R Z2850 u56 56),Z6052,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u1 Z402 1),Z4318,(R (R Z7211 u44 44) u108 108),(R u1 Z402 1)⟩,⟨(R u84 Z1209 84),Z5209,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u120 Z2062 120),Z5591,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6288 u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z589,(R Z4456 u117 117),(R (R Z7497 u44 44) u108 108),Z589⟩,⟨(R u84 Z1429 84),(R Z5297 u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2339,Z5682,Z2339,Z2339⟩,⟨Z3447,(R Z6508 u99 99),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3759,(R Z6783 u28 28),(R u65 Z28 65)⟩,⟨Z869,Z4676,(R (R (R Z7819 u44 44) u99 99) u108 108),Z869⟩,⟨Z1750,(R (R Z5430 u93 93) u127 127),Z1750,Z1750⟩,⟨(R Z2584 u58 58),Z5838,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4048 u127 127),(R Z6982 u28 28),(R u78 Z290 78)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4828,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1925,(R Z5526 u93 93),Z1925,Z1925⟩,⟨(R u57 Z2946 57),Z6104,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4355 u117 117),(R Z7275 u99 99),(R Z462 u14 14)⟩,⟨(R u57 Z1242 57),(R Z5229 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2097 57),Z5610,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3302 126),Z6348,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4497 u117 117),(R (R Z7590 u28 28) u99 99),(R u78 Z679 78)⟩,⟨(R u126 Z1541 126),(R Z5327 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2401,(R Z5713 u117 117),Z2401,Z2401⟩,⟨Z3521,(R Z6560 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3839,Z6823,(R u1 Z45 1)⟩,⟨(R u84 Z905 84),(R Z4715 u117 117),(R (R (R Z7851 u44 44) u108 108) u116 116),(R u84 Z905 84)⟩,⟨Z1768,(R Z5453 u127 127),Z1768,Z1768⟩,⟨Z2657,Z5954,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z325 71),Z4230,(R (R Z7049 u44 44) u108 108),(R u71 Z325 71)⟩,⟨Z1107,Z4853,Z1107,Z1107⟩,⟨(R Z1975 u118 118),(R (R Z5547 u93 93) u117 117),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2962 121),(R Z6162 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z514,(R Z4390 u93 93),Z7347,Z514⟩,⟨Z1326,Z5247,Z1326,Z1326⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5628 u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3351,(R Z6412 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z702 78),Z4547,Z7637,(R u78 Z702 78)⟩,⟨(R u31 Z1569 31),(R Z5348 u117 117),(R u31 Z1569 31),(R u31 Z1569 31)⟩,⟨Z2432,(R Z5742 u127 127),Z2432,Z2432⟩,⟨Z3608,(R (R (R Z6638 u44 44) u99 99) u108 108),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3883,Z6869,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z947 84),Z4782,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1825,(R Z5477 u117 117),Z1825,Z1825⟩,⟨Z2735,(R Z6004 u99 99),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z344 7),Z4270,(R Z7152 u99 99),(R u7 Z344 7)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z4890 u117 117),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R u71 Z2018 71),(R Z5567 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3034 57),Z6224,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z548,(R Z4416 u93 93),(R Z7442 u116 116),Z548⟩,⟨Z1377,Z5270,Z1377,Z1377⟩,⟨(R Z2214 u44 44),(R (R Z5649 u117 117) u127 127),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3388,Z6452,Z3388,Z3388⟩⟩,⟨⟨Z776,Z4594,(R Z7710 u116 116),Z776⟩,⟨(R Z1656 u95 95),(R Z5381 u127 127),(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨Z2490,Z5774,Z2490,Z2490⟩,⟨Z3647,Z6688,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3719,(R Z6754 u28 28),(R u1 Z16 1)⟩,⟨(R u1 Z825 1),(R Z4648 u127 127),(R (R (R (R Z7764 u28 28) u44 44) u108 108) u116 116),(R u1 Z825 1)⟩,⟨Z1724,(R Z5417 u127 127),Z1724,Z1724⟩,⟨(R u121 Z2542 121),Z5818,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4014,(R Z6949 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4812 u127 127),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1894,(R Z5511 u93 93),Z1894,Z1894⟩,⟨(R u120 Z2912 120),Z6070,(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u65 Z427 65),Z4326,Z7232,(R u65 Z427 65)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5213,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u120 Z2070 120),(R Z5597 u127 127),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u126 Z3198 126),Z6304,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z596 u108 108),(R Z4467 u127 127),(R Z7512 u28 28),(R Z596 u108 108)⟩,⟨(R u84 Z1434 84),(R Z5302 u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2346,Z5691,Z2346,Z2346⟩,⟨Z3471,(R (R Z6520 u44 44) u108 108),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3764,(R Z6791 u116 116),(R u65 Z32 65)⟩,⟨(R Z885 u20 20),Z4688,(R (R (R Z7827 u44 44) u99 99) u108 108),(R Z885 u20 20)⟩,⟨Z1754,Z5434,Z1754,Z1754⟩,⟨(R Z2611 u118 118),(R (R Z5849 u117 117) u127 127),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨Z296,(R Z4200 u93 93),(R (R (R Z6997 u28 28) u44 44) u108 108),Z296⟩,⟨Z1079,Z4832,Z1079,Z1079⟩,⟨Z1937,(R Z5534 u93 93),Z1937,Z1937⟩,⟨(R u121 Z2950 121),Z6118,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z476,(R Z4366 u127 127),(R (R (R Z7288 u44 44) u108 108) u116 116),Z476⟩,⟨(R u121 Z1265 121),(R (R Z5234 u93 93) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2115 121),Z5615,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3306 126),(R Z6362 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4510 u127 127),Z7606,(R u78 Z683 78)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5334 u93 93),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2409,(R Z5721 u117 117),Z2409,Z2409⟩,⟨Z3546,(R Z6602 u99 99),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3859,Z6833,(R u65 Z65 65)⟩,⟨Z910,(R (R Z4720 u117 117) u127 127),Z910,Z910⟩,⟨Z1777,Z5458,Z1777,Z1777⟩,⟨(R (R Z2663 u99 99) u116 116),Z5968,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4240 u117 117),Z7076,(R u71 Z332 71)⟩,⟨(R Z1126 u118 118),(R Z4864 u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1984 7),(R Z5552 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6176,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z519,(R Z4396 u93 93),(R Z7377 u99 99),Z519⟩,⟨Z1338,(R Z5254 u117 117),Z1338,Z1338⟩,⟨(R Z2183 u108 108),Z5633,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3357,(R Z6424 u99 99),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z710 7),Z4562,(R (R (R Z7648 u28 28) u44 44) u108 108),(R u7 Z710 7)⟩,⟨(R u31 Z1579 31),Z5356,(R u31 Z1579 31),(R u31 Z1579 31)⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z5748 u117 117),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3613,(R (R Z6646 u99 99) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3939,Z6873,(R Z162 u20 20)⟩,⟨Z961,Z4786,Z961,Z961⟩,⟨Z1837,(R Z5487 u127 127),Z1837,Z1837⟩,⟨(R u62 (R u54 Z2781 54) 62),(R (R Z6014 u44 44) u108 108),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u71 Z364 71),Z4291,Z7160,(R u71 Z364 71)⟩,⟨(R u71 Z1167 71),(R Z4899 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2030,(R Z5572 u93 93),Z2030,Z2030⟩,⟨(R u121 Z3058 121),Z6240,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4422,(R Z7450 u28 28),(R (R Z570 u28 28) u44 44)⟩,⟨(R Z1390 u95 95),Z5275,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2238 u108 108),Z5661,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3422,Z6470,Z3422,Z3422⟩⟩,⟨⟨(R Z780 u14 14),Z4602,(R (R Z7719 u44 44) u108 108),(R Z780 u14 14)⟩,⟨(R u1 Z1663 1),(R Z5386 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2502 u108 108),(R (R Z5785 u117 117) u127 127),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3666,(R (R (R Z6696 u44 44) u108 108) u116 116),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3738,Z6761,(R u65 Z20 65)⟩,⟨(R u65 Z845 65),(R Z4658 u117 117),(R (R (R Z7799 u44 44) u99 99) u108 108),(R u65 Z845 65)⟩,⟨Z1735,(R Z5421 u93 93),Z1735,Z1735⟩,⟨Z2560,(R Z5824 u117 117),Z2560,Z2560⟩⟩,⟨⟨Z247,Z4027,Z6965,Z247⟩,⟨Z1032,(R Z4818 u93 93),Z1032,Z1032⟩,⟨Z1899,(R Z5515 u93 93),Z1899,Z1899⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),Z6080,(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩⟩,⟨⟨Z436,Z4338,(R (R Z7244 u44 44) u108 108),Z436⟩,⟨Z1222,(R Z5218 u117 117),Z1222,Z1222⟩,⟨Z2074,Z5601,Z2074,Z2074⟩,⟨(R u126 Z3203 126),Z6320,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z615,Z4478,(R (R Z7561 u44 44) u108 108),Z615⟩,⟨(R u84 Z1438 84),(R Z5308 u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 Z2382 126),Z5696,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3495,Z6532,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3800,(R Z6808 u28 28),(R u1 Z36 1)⟩,⟨(R u84 Z892 84),(R Z4695 u117 117),(R Z7831 u99 99),(R u84 Z892 84)⟩,⟨Z1758,Z5438,Z1758,Z1758⟩,⟨Z2619,(R Z5856 u127 127),Z2619,Z2619⟩⟩,⟨⟨(R u7 Z306 7),Z4211,(R (R Z7020 u99 99) u116 116),(R u7 Z306 7)⟩,⟨(R u54 Z1086 54),Z4838,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z1954,(R (R Z5538 u93 93) u117 117),Z1954,Z1954⟩,⟨(R u121 Z2954 121),(R Z6130 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z482,(R Z4370 u93 93),Z7314,Z482⟩,⟨(R u121 Z1277 121),Z5238,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2123 121),Z5619,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3321,Z6380,Z3321,Z3321⟩⟩,⟨⟨(R u78 Z690 78),Z4526,(R (R Z7619 u44 44) u108 108),(R u78 Z690 78)⟩,⟨(R u31 Z1558 31),Z5340,(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨Z2415,Z5730,Z2415,Z2415⟩,⟨Z3564,(R (R Z6616 u44 44) u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3863,(R Z6842 u28 28),(R u65 Z69 65)⟩,⟨Z932,Z4768,Z932,Z932⟩,⟨Z1788,Z5464,Z1788,Z1788⟩,⟨Z2669,Z5980,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z336 7),(R Z4251 u127 127),Z7101,(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),Z4870,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1992 7),(R (R Z5558 u93 93) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3019 57),Z6192,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z535,(R Z4403 u93 93),(R Z7386 u116 116),Z535⟩,⟨(R u31 Z1352 31),Z5260,(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨(R Z2188 u108 108),Z5638,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3375,Z6432,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z720 7),Z4571,Z7673,(R u7 Z720 7)⟩,⟨Z1644,Z5363,Z1644,Z1644⟩,⟨Z2463,Z5754,Z2463,Z2463⟩,⟨Z3620,Z6656,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3985,(R (R Z6880 u44 44) u108 108),(R Z166 u20 20)⟩,⟨(R u84 Z999 84),Z4790,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1867 u99 99) u116 116),(R Z5493 u127 127),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨Z2825,(R Z6024 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z368 71),(R Z4300 u117 117),(R (R (R Z7168 u44 44) u108 108) u116 116),(R u71 Z368 71)⟩,⟨Z1182,Z5197,Z1182,Z1182⟩,⟨Z2048,(R (R Z5577 u93 93) u117 117),Z2048,Z2048⟩,⟨Z3071,(R Z6256 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z574,Z4442,(R Z7471 u99 99),Z574⟩,⟨Z1421,(R Z5281 u117 117),Z1421,Z1421⟩,⟨Z2295,Z5666,Z2295,Z2295⟩,⟨Z3428,(R (R Z6480 u44 44) u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u78 Z796 78),(R Z4618 u127 127),(R (R (R Z7744 u28 28) u44 44) u108 108),(R u78 Z796 78)⟩,⟨Z1680,(R Z5393 u117 117),Z1680,Z1680⟩,⟨(R Z2506 u108 108),Z5794,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3675,Z6708,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3754,Z6773,(R u65 Z24 65)⟩,⟨(R u65 Z854 65),(R Z4670 u127 127),(R (R Z7812 u44 44) u108 108),(R u65 Z854 65)⟩,⟨Z1743,(R Z5425 u93 93),Z1743,Z1743⟩,⟨(R u54 Z2572 54),(R Z5831 u127 127),(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R Z271 u14 14),(R Z4036 u117 117),(R Z6975 u99 99),(R Z271 u14 14)⟩,⟨Z1049,(R (R Z4822 u93 93) u117 117),Z1049,Z1049⟩,⟨(R Z1921 u117 117),(R (R Z5520 u93 93) u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),(R Z6094 u116 116),(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩⟩,⟨⟨Z454,Z4350,(R Z7254 u28 28),Z454⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z5225 u93 93),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨Z2083,Z5606,Z2083,Z2083⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6332,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R Z623 u14 14),Z4490,Z7572,(R Z623 u14 14)⟩,⟨(R u31 Z1458 31),Z5314,(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z5703 u117 117),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3503,(R Z6550 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3824,(R Z6816 u116 116),(R u1 Z40 1)⟩,⟨(R u84 Z901 84),(R Z4706 u127 127),Z7841,(R u84 Z901 84)⟩,⟨Z1762,Z5446,Z1762,Z1762⟩,⟨Z2633,(R Z5864 u117 117),Z2633,Z2633⟩⟩,⟨⟨(R u71 Z318 71),Z4220,(R (R Z7031 u44 44) u108 108),(R u71 Z318 71)⟩,⟨(R u54 Z1095 54),Z4842,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1965,(R Z5543 u93 93),Z1965,Z1965⟩,⟨(R u121 Z2958 121),(R Z6144 u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z486,(R Z4380 u93 93),Z7332,Z486⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5242,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2136,(R Z5624 u127 127),Z2136,Z2136⟩,⟨Z3326,Z6400,Z3326,Z3326⟩⟩,⟨⟨(R u78 Z696 78),Z4534,(R Z7630 u116 116),(R u78 Z696 78)⟩,⟨(R u31 Z1564 31),Z5344,(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨Z2426,(R Z5737 u127 127),Z2426,Z2426⟩,⟨Z3574,Z6628,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3875,(R (R Z6859 u44 44) u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z941 u20 20),Z4773,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1819,(R Z5472 u127 127),Z1819,Z1819⟩,⟨(R (R Z2691 u20 20) u56 56),(R Z5992 u28 28),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4260 u93 93),Z7122,(R u7 Z340 7)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R Z4882 u127 127),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R u7 Z1997 7),(R (R Z5562 u93 93) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3029 57),Z6212,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4407 u93 93) u117 117),(R (R Z7419 u44 44) u108 108),(R Z544 u79 79)⟩,⟨(R Z1365 u28 28),(R Z5264 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2207,(R Z5643 u117 117),Z2207,Z2207⟩,⟨Z3382,(R Z6442 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z758,(R Z4586 u127 127),(R (R Z7682 u44 44) u108 108),Z758⟩,⟨Z1652,Z5367,Z1652,Z1652⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z5767 u127 127),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3641,Z6672,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3990,(R Z6910 u99 99),(R u84 Z186 84)⟩,⟨(R u84 Z1007 84),(R Z4795 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1871,(R Z5498 u127 127),Z1871,Z1871⟩,⟨Z2840,Z6036,Z2840,Z2840⟩⟩,⟨⟨Z387,(R Z4311 u127 127),Z7185,Z387⟩,⟨(R (R Z1204 u20 20) u56 56),(R Z5204 u117 117),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R Z2055 u56 56),(R (R (R Z5583 u93 93) u117 117) u127 127),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6272,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z580,Z4450,(R Z7477 u116 116),Z580⟩,⟨(R u84 Z1425 84),(R Z5288 u117 117),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5674,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3441,Z6492,Z3441,Z3441⟩⟩,⟨⟨(R u78 Z800 78),Z4630,(R (R (R Z7752 u28 28) u99 99) u116 116),(R u78 Z800 78)⟩,⟨(R u65 Z1703 65),(R Z5399 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2516 57),Z5802,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3694,Z6719,Z3694,Z3694⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3715,(R (R Z6744 u44 44) u108 108),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),Z4644,(R Z7760 u28 28),(R u1 Z817 1)⟩,⟨Z1717,(R Z5411 u127 127),Z1717,Z1717⟩,⟨(R u57 Z2525 57),(R (R Z5813 u117 117) u127 127),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4006,Z6926,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4807,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1885,(R Z5508 u127 127),Z1885,Z1885⟩,⟨(R u120 Z2857 120),Z6056,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u65 Z415 65),Z4319,Z7221,(R u65 Z415 65)⟩,⟨Z1210,Z5210,Z1210,Z1210⟩,⟨(R u120 Z2064 120),Z5592,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R (R Z3123 u108 108) u116 116),Z6292,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z593,Z4462,(R Z7502 u28 28),Z593⟩,⟨Z1430,Z5298,Z1430,Z1430⟩,⟨Z2342,Z5685,Z2342,Z2342⟩,⟨Z3449,Z6512,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3760,Z6787,(R u65 Z29 65)⟩,⟨Z873,(R Z4680 u117 117),(R (R Z7821 u99 99) u116 116),Z873⟩,⟨Z1751,Z5431,Z1751,Z1751⟩,⟨Z2596,(R Z5839 u117 117),Z2596,Z2596⟩⟩,⟨⟨(R u78 Z291 78),Z4192,(R Z6985 u99 99),(R u78 Z291 78)⟩,⟨(R (R Z1075 u93 93) u117 117),Z4829,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1928,(R Z5527 u93 93),Z1928,Z1928⟩,⟨(R u57 Z2947 57),Z6108,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4356 u117 117),(R (R Z7279 u44 44) u108 108),(R u78 Z467 78)⟩,⟨(R u57 Z1248 57),(R Z5230 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2099 57),Z5611,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3303 126),Z6350,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4498 u117 117),(R Z7591 u28 28),(R u78 Z680 78)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5328 u93 93),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2402,(R Z5716 u127 127),Z2402,Z2402⟩,⟨Z3522,(R (R Z6562 u28 28) u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3840,(R (R Z6825 u44 44) u108 108),(R u65 Z62 65)⟩,⟨(R u84 Z906 84),(R Z4716 u117 117),(R Z7852 u116 116),(R u84 Z906 84)⟩,⟨Z1770,Z5454,Z1770,Z1770⟩,⟨(R (R Z2660 u99 99) u116 116),Z5956,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4232,Z7062,(R u71 Z326 71)⟩,⟨Z1108,Z4857,Z1108,Z1108⟩,⟨(R Z1976 u118 118),(R Z5549 u93 93),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2963 121),(R Z6164 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z515,(R Z4391 u93 93),(R Z7356 u28 28),Z515⟩,⟨Z1328,Z5248,Z1328,Z1328⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5630,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3352,Z6418,Z3352,Z3352⟩⟩,⟨⟨(R u78 Z703 78),(R Z4550 u127 127),(R (R Z7639 u44 44) u108 108),(R u78 Z703 78)⟩,⟨(R u31 Z1571 31),Z5350,(R u31 Z1571 31),(R u31 Z1571 31)⟩,⟨Z2438,(R Z5743 u117 117),Z2438,Z2438⟩,⟨Z3609,(R (R (R Z6640 u44 44) u99 99) u108 108),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3885,(R (R Z6870 u44 44) u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z948 84),(R Z4783 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1828,(R Z5480 u127 127),Z1828,Z1828⟩,⟨(R Z2745 u61 61),Z6008,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z361 71),Z4278,(R (R (R Z7154 u44 44) u99 99) u108 108),(R u71 Z361 71)⟩,⟨(R u71 Z1158 71),Z4892,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2019 71),(R (R Z5568 u93 93) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3046 121),(R Z6228 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z551,(R (R Z4418 u93 93) u127 127),(R (R Z7446 u28 28) u99 99),Z551⟩,⟨Z1387,Z5271,Z1387,Z1387⟩,⟨Z2234,(R Z5652 u127 127),Z2234,Z2234⟩,⟨Z3390,(R Z6456 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z777,Z4595,(R Z7712 u99 99),Z777⟩,⟨(R Z1657 u95 95),Z5382,(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨Z2495,(R Z5775 u117 117),Z2495,Z2495⟩,⟨Z3649,(R (R Z6690 u44 44) u108 108),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3722,(R Z6757 u99 99),(R u1 Z17 1)⟩,⟨(R u1 Z827 1),Z4650,(R (R (R Z7765 u28 28) u44 44) u108 108),(R u1 Z827 1)⟩,⟨Z1726,(R Z5418 u93 93),Z1726,Z1726⟩,⟨(R u121 Z2547 121),Z5821,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4018,(R (R Z6955 u44 44) u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z4813 u93 93),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1895,(R Z5512 u93 93),Z1895,Z1895⟩,⟨(R u120 Z2913 120),Z6072,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u65 Z428 65),Z4330,(R (R Z7234 u44 44) u108 108),(R u65 Z428 65)⟩,⟨(R u120 Z1217 120),Z5214,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2071,Z5598,Z2071,Z2071⟩,⟨(R u126 Z3199 126),Z6308,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z597 u108 108),(R Z4468 u127 127),(R (R Z7518 u44 44) u108 108),(R Z597 u108 108)⟩,⟨(R u84 Z1435 84),(R Z5303 u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2347,(R Z5692 u127 127),Z2347,Z2347⟩,⟨Z3472,Z6524,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3776,Z6800,(R u65 Z33 65)⟩,⟨(R Z886 u20 20),(R Z4689 u127 127),(R (R (R (R Z7828 u44 44) u99 99) u108 108) u116 116),(R Z886 u20 20)⟩,⟨Z1755,Z5435,Z1755,Z1755⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z5852 u127 127),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z302 7),Z4206,(R Z7009 u99 99),(R u7 Z302 7)⟩,⟨(R u54 Z1080 54),Z4833,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R Z1946 u46 46),(R Z5535 u93 93),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z2951 121),Z6120,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u78 Z477 78),(R Z4367 u127 127),(R (R Z7289 u44 44) u108 108),(R u78 Z477 78)⟩,⟨(R u121 Z1270 121),Z5235,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2117 121),(R Z5616 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3317,(R Z6364 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z684 78),Z4514,(R Z7612 u99 99),(R u78 Z684 78)⟩,⟨(R u31 Z1554 31),(R Z5335 u93 93),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨Z2411,Z5725,Z2411,Z2411⟩,⟨Z3547,(R Z6604 u99 99),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3860,(R (R Z6835 u44 44) u108 108),(R u65 Z66 65)⟩,⟨Z915,(R Z4730 u127 127),Z915,Z915⟩,⟨Z1779,Z5459,Z1779,Z1779⟩,⟨(R (R Z2664 u99 99) u116 116),Z5972,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4247,(R (R Z7078 u44 44) u108 108),(R (R u71 Z333 71) u79 79)⟩,⟨(R Z1127 u118 118),(R Z4867 u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1986 7),(R Z5553 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6180,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z522,(R Z4399 u93 93),(R (R (R Z7379 u44 44) u99 99) u108 108),Z522⟩,⟨Z1339,(R Z5257 u127 127),Z1339,Z1339⟩,⟨(R Z2185 u108 108),(R Z5634 u117 117),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3359,Z6426,Z3359,Z3359⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z4565,(R Z7665 u116 116),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1606,Z5357,Z1606,Z1606⟩,⟨(R (R Z2452 u79 79) u127 127),(R (R Z5749 u117 117) u127 127),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3615,(R (R Z6648 u99 99) u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z163,Z3947,(R (R Z6874 u44 44) u108 108),Z163⟩,⟨Z969,Z4787,Z969,Z969⟩,⟨Z1857,Z5488,Z1857,Z1857⟩,⟨(R u62 (R u54 Z2789 54) 62),(R (R Z6016 u44 44) u108 108),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u71 Z365 71),Z4294,Z7162,(R u71 Z365 71)⟩,⟨(R u71 Z1171 71),(R (R Z4900 u117 117) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2032,(R (R Z5573 u93 93) u117 117),Z2032,Z2032⟩,⟨(R u121 Z3059 121),Z6244,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4428,(R Z7466 u116 116),(R (R Z571 u28 28) u44 44)⟩,⟨Z1391,(R Z5276 u127 127),Z1391,Z1391⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z5662 u127 127),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3424,Z6472,Z3424,Z3424⟩⟩,⟨⟨(R Z782 u14 14),Z4603,(R Z7721 u116 116),(R Z782 u14 14)⟩,⟨(R u1 Z1666 1),(R Z5389 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2503 u108 108),(R Z5788 u127 127),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3668,(R (R Z6700 u44 44) u108 108),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3741,Z6763,(R u65 Z21 65)⟩,⟨(R u65 Z847 65),(R Z4660 u117 117),(R Z7802 u99 99),(R u65 Z847 65)⟩,⟨Z1739,(R Z5422 u93 93),Z1739,Z1739⟩,⟨(R u54 Z2561 54),Z5826,(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨(R Z268 u14 14),Z4030,(R (R Z6967 u44 44) u108 108),(R Z268 u14 14)⟩,⟨Z1044,(R Z4819 u93 93),Z1044,Z1044⟩,⟨Z1902,(R Z5516 u93 93),Z1902,Z1902⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6084,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨Z440,Z4342,(R (R Z7250 u28 28) u99 99),Z440⟩,⟨(R u120 Z1223 120),(R Z5221 u127 127),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u120 Z2075 120),Z5602,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u126 Z3205 126),(R Z6324 u99 99),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z618,Z4482,(R (R (R Z7562 u44 44) u108 108) u116 116),Z618⟩,⟨Z1439,(R (R Z5309 u117 117) u127 127),Z1439,Z1439⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z5697 u127 127),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3498,(R (R Z6542 u28 28) u99 99),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3805,(R Z6811 u99 99),(R u1 Z37 1)⟩,⟨(R u84 Z894 84),(R Z4696 u117 117),(R (R Z7832 u99 99) u116 116),(R u84 Z894 84)⟩,⟨Z1759,(R Z5439 u117 117),Z1759,Z1759⟩,⟨Z2620,(R Z5858 u117 117),Z2620,Z2620⟩⟩,⟨⟨(R u7 Z315 7),Z4212,(R Z7021 u99 99),(R u7 Z315 7)⟩,⟨Z1088,Z4839,Z1088,Z1088⟩,⟨Z1957,(R Z5540 u93 93),Z1957,Z1957⟩,⟨(R u121 Z2955 121),(R Z6132 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u78 Z483 78),(R Z4371 u93 93),Z7320,(R u78 Z483 78)⟩,⟨(R Z1282 u93 93),Z5239,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u121 Z2125 121),Z5620,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3322,(R (R Z6386 u44 44) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u78 Z692 78),Z4529,Z7622,(R u78 Z692 78)⟩,⟨(R u31 Z1560 31),Z5341,(R u31 Z1560 31),(R u31 Z1560 31)⟩,⟨Z2417,(R Z5731 u127 127),Z2417,Z2417⟩,⟨Z3569,Z6620,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3864,(R (R (R Z6844 u28 28) u44 44) u108 108),(R u65 Z70 65)⟩,⟨Z935,(R Z4770 u93 93),Z935,Z935⟩,⟨Z1790,Z5467,Z1790,Z1790⟩,⟨Z2674,Z5984,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z337 7),(R Z4252 u127 127),(R (R Z7103 u44 44) u108 108),(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),(R Z4872 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1993 7),(R Z5559 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3020 57),(R Z6194 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4404 u93 93),(R (R Z7392 u44 44) u108 108),(R Z540 u79 79)⟩,⟨Z1355,Z5261,Z1355,Z1355⟩,⟨Z2189,(R Z5639 u117 117),Z2189,Z2189⟩,⟨Z3376,(R (R Z6434 u44 44) u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z4582,(R (R Z7674 u44 44) u108 108),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1646,Z5364,Z1646,Z1646⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5755,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3627,(R (R Z6660 u44 44) u108 108),Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3986,(R Z6883 u116 116),(R u84 Z181 84)⟩,⟨(R u84 Z1001 84),Z4792,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R Z1868 u99 99) u108 108) u116 116),Z5494,(R (R (R Z1868 u99 99) u108 108) u116 116),(R (R (R Z1868 u99 99) u108 108) u116 116)⟩,⟨Z2836,Z6026,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z369 71),Z4307,(R (R Z7169 u44 44) u108 108),(R u71 Z369 71)⟩,⟨Z1184,Z5200,Z1184,Z1184⟩,⟨Z2052,(R Z5579 u93 93),Z2052,Z2052⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6264,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z575,Z4445,(R (R Z7472 u99 99) u116 116),Z575⟩,⟨(R u84 Z1422 84),(R Z5284 u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2310,(R Z5668 u117 117),Z2310,Z2310⟩,⟨Z3430,Z6484,Z3430,Z3430⟩⟩,⟨⟨(R u78 Z797 78),(R Z4620 u127 127),(R (R Z7748 u28 28) u99 99),(R u78 Z797 78)⟩,⟨(R u65 Z1692 65),(R Z5396 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,(R Z5795 u127 127),Z2507,Z2507⟩,⟨Z3689,(R Z6710 u116 116),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,Z6774,(R u65 Z25 65)⟩,⟨(R u65 Z856 65),(R Z4672 u127 127),(R (R (R Z7813 u44 44) u108 108) u116 116),(R u65 Z856 65)⟩,⟨Z1744,(R Z5426 u93 93),Z1744,Z1744⟩,⟨(R u54 Z2573 54),(R Z5833 u117 117),(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R Z272 u14 14),Z4042,Z6976,(R Z272 u14 14)⟩,⟨(R Z1070 u93 93),(R Z4824 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z1922 u117 117),(R Z5523 u93 93),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2940 57),(R Z6096 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z456,Z4351,(R (R Z7255 u28 28) u116 116),Z456⟩,⟨(R u120 Z1228 120),(R Z5226 u93 93),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u57 Z2086 57),(R Z5607 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u31 Z3231 31),(R (R Z6334 u44 44) u108 108),(R u31 Z3231 31),(R u31 Z3231 31)⟩⟩,⟨⟨Z625,Z4491,Z7577,Z625⟩,⟨(R u31 Z1461 31),Z5321,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R u126 Z2391 126),(R (R Z5704 u117 117) u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3505,(R Z6552 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,Z6817,(R u1 Z41 1)⟩,⟨(R u84 Z902 84),(R Z4707 u127 127),(R (R Z7843 u44 44) u108 108),(R u84 Z902 84)⟩,⟨Z1763,Z5447,Z1763,Z1763⟩,⟨Z2634,(R (R Z5865 u117 117) u127 127),Z2634,Z2634⟩⟩,⟨⟨(R u71 Z319 71),Z4224,(R (R (R Z7032 u44 44) u108 108) u116 116),(R u71 Z319 71)⟩,⟨Z1103,Z4843,Z1103,Z1103⟩,⟨(R Z1971 u118 118),(R Z5544 u93 93),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2959 121),Z6148,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z490,(R Z4382 u93 93),Z7337,Z490⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5243 u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2145,Z5625,Z2145,Z2145⟩,⟨Z3328,Z6404,Z3328,Z3328⟩⟩,⟨⟨(R u78 Z699 78),Z4535,Z7631,(R u78 Z699 78)⟩,⟨(R u31 Z1565 31),Z5345,(R u31 Z1565 31),(R u31 Z1565 31)⟩,⟨Z2427,Z5738,Z2427,Z2427⟩,⟨Z3589,(R Z6632 u99 99),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3880,(R Z6863 u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z942 u20 20),Z4776,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1821,Z5473,Z1821,Z1821⟩,⟨(R (R Z2692 u20 20) u56 56),Z5998,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z341 7),Z4263,(R Z7131 u28 28),(R u7 Z341 7)⟩,⟨(R u7 Z1145 7),Z4883,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2007 71),(R Z5564 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3030 57),Z6216,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4408 u93 93) u117 117),Z7420,(R Z545 u79 79)⟩,⟨Z1370,Z5266,Z1370,Z1370⟩,⟨(R Z2210 u44 44),Z5645,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3384,(R Z6444 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z764,(R Z4588 u127 127),(R Z7691 u28 28),Z764⟩,⟨(R Z1653 u95 95),(R Z5369 u117 117),(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨Z2482,Z5768,Z2482,Z2482⟩,⟨Z3642,Z6680,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z3994 u93 93),Z6911,(R u84 Z187 84)⟩,⟨(R u84 Z1008 84),Z4797,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1873,(R Z5499 u117 117),Z1873,Z1873⟩,⟨Z2842,Z6040,Z2842,Z2842⟩⟩,⟨⟨(R u1 Z389 1),(R Z4314 u93 93),(R Z7192 u28 28),(R u1 Z389 1)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5206,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2058,(R (R Z5586 u93 93) u127 127),Z2058,Z2058⟩,⟨(R (R Z3118 u108 108) u116 116),Z6276,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z583,Z4451,(R (R Z7483 u44 44) u108 108),Z583⟩,⟨Z1426,Z5290,Z1426,Z1426⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5676 u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3443,(R Z6496 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z803,Z4631,(R Z7754 u28 28),Z803⟩,⟨(R u65 Z1704 65),(R Z5402 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2518 57),(R Z5803 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3696,Z6725,Z3696,Z3696⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37888 ok37888)
