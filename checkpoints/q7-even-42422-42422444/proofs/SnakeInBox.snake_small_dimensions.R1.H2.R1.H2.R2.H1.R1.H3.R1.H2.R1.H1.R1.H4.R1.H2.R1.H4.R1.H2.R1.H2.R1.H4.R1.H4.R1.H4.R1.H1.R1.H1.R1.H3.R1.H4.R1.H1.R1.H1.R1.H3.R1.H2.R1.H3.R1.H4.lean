import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s16311 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109958679560250) (lf 57349) (lf 57349)) (node (lf 95668988559498) (lf 8191102048734865047574) (lf 95668988559498) (lf 95668988559498)) (lf 6778560549) (lf 3892674571)) (node (node (lf 7379382255801213173892) (lf 1117002667207360584) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 2040001) (lf 118760007204934) (lf 2040001) (lf 2040001)) (lf 8121147495) (lf 9060614244)) (node (node (lf 14161240211) (lf 8191020976244990836744) (lf 14161240211) (lf 14161240211)) (lf 118761216090248) (lf 3227943) (lf 123155503677464)) (node (node (lf 2214846487) (lf 7453151215494289850380) (lf 2214846487) (lf 2214846487)) (lf 999917878962176150) (lf 3441003) (lf 15033204780))) (node (node (node (lf 1335429) (lf 8456634426) (lf 1335429) (lf 1335429)) (node (lf 7449468971) (lf 1071939182068809750) (lf 7449468971) (lf 7449468971)) (lf 8121016421) (lf 15033524282)) (node (node (lf 253969) (lf 14630764656) (lf 253969) (lf 253969)) (lf 12953575601) (lf 16712122584) (lf 136347495825419)) (node (node (lf 2080579607) (lf 6493992579054663139336) (lf 2080579607) (lf 2080579607)) (lf 5302214727) (lf 3473717) (lf 136349911810092)) (node (node (lf 1008911880453062808) (lf 972881982512627724) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 136904298930391) (lf 3219847) (lf 7896071253637961613364))) (node (node (node (lf 2483101701) (lf 1035933474257403968) (lf 2483101701) (lf 2483101701)) (node (lf 62126769446929) (lf 855780697229885476) (lf 62126769446929) (lf 62126769446929)) (lf 62129856929895) (lf 105562176995392)) (node (node (lf 1187857) (lf 126452293746788) (lf 1187857) (lf 1187857)) (lf 56630687899719) (lf 3211529) (lf 83570400264216)) (node (node (lf 18143619751945) (lf 7231916385199915925512) (lf 18143619751945) (lf 18143619751945)) (lf 15101206735) (lf 3522881) (lf 126454307012708)) (node (node (lf 1351717) (lf 7969714097152671875092) (lf 1351717) (lf 1351717)) (lf 120410617757850) (lf 83571943882776) (lf 8486466143189543338036))) (node (node (node (lf 1105927) (lf 1117012567778066504) (lf 1105927) (lf 1105927)) (node (lf 169328347742228) (lf 8781559997477323096102) (lf 169328347742228) (lf 169328347742228)) (lf 974947) (lf 117657073336406)) (node (node (lf 11879587985) (lf 6051162634893771505672) (lf 11879587985) (lf 11879587985)) (lf 48933166964745) (lf 3227927) (lf 864774698050256920)) (node (node (lf 119307817394313) (lf 936823494653034504) (lf 119307817394313) (lf 119307817394313)) (lf 680005) (lf 3359063) (lf 900825483422728236)) (node (node (lf 15503581351) (lf 999880487445512212) (lf 15503581351) (lf 15503581351)) (lf 123709622460577) (lf 98966516588596) (lf 1116991671688265780)))) (node (node (node (node (lf 548869) (lf 136354072559674) (lf 548869) (lf 548869)) (node (lf 26941055131685) (lf 855780696290361366) (lf 26941055131685) (lf 26941055131685)) (lf 7449927719) (lf 136348770959404)) (node (node (lf 352267) (lf 117654858530902) (lf 352267) (lf 352267)) (node (lf 172627285393434) (lf 1071975471321563224) (lf 172627285393434) (lf 172627285393434)) (lf 8523800663) (lf 9060728932)) (node (node (lf 3556941843) (lf 855766401699463176) (lf 3556941843) (lf 3556941843)) (lf 1712331) (lf 3195179) (lf 83570400722968)) (node (node (lf 6375596055) (lf 8781316788803793485836) (lf 6375596055) (lf 6375596055)) (lf 1108007568553951382) (lf 3359091) (lf 7517012012))) (node (node (node (lf 1335431) (lf 900825485704495168) (lf 1335431) (lf 1335431)) (node (lf 12819243183) (lf 747685503771656224) (lf 12819243183) (lf 12819243183)) (lf 8121016393) (lf 136348770959418)) (node (node (lf 647215) (lf 15033303140) (lf 647215) (lf 647215)) (lf 5033746499) (lf 210015244632158) (lf 136348771008632)) (node (node (lf 118207768879251) (lf 7231871349203642138632) (lf 118207768879251) (lf 118207768879251)) (lf 7449731143) (lf 3408183) (lf 1116991674104348724)) (node (node (lf 2885984291) (lf 6272568606372032331796) (lf 2885984291) (lf 2885984291)) (lf 123709622395033) (lf 3408255) (lf 864790091615698996))) (node (node (node (lf 4630618117) (lf 1035933474928508992) (lf 4630618117) (lf 4630618117)) (node (lf 105564995960976) (lf 936838887815823396) (lf 105564995960976) (lf 105564995960976)) (lf 69826438324327) (lf 1035937874518523976)) (node (node (lf 2214731785) (lf 136347495825508) (lf 2214731785) (lf 2214731785)) (lf 98531217785703672605851654) (lf 3178765) (lf 810731502521712664)) (node (node (lf 10330573011789929414664) (lf 104462732017672) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 15101206673) (lf 3227975) (lf 136349911810154)) (node (node (lf 10773132750418740527108) (lf 8191102047635353419796) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 69825364418591) (lf 119856969113624) (lf 119858847842356))) (node (node (node (lf 581639) (lf 1117015866312949832) (lf 581639) (lf 581639)) (node (lf 99517749035156) (lf 104465013719082) (lf 99517749035156) (lf 99517749035156)) (lf 811059) (lf 14630871152)) (node (node (lf 1204243) (lf 7231754255613330292744) (lf 1204243) (lf 1204243)) (lf 5973286981) (lf 3490073) (lf 7896107267041817853976)) (node (node (lf 1269787) (lf 8191327221019652587528) (lf 1269787) (lf 1269787)) (lf 1531272257321074708) (lf 3162463) (lf 1116998268757737516)) (node (node (lf 11208532105) (lf 855771900197208086) (lf 11208532105) (lf 11208532105)) (lf 123709957996704) (lf 117658214260822) (lf 9150620987438333214772)))) (node (node (node (node (lf 548875) (lf 136354475212858) (lf 548875) (lf 548875)) (node (lf 1351106279510458404) (lf 972881983183716374) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 131407143526567) (lf 123157383012404)) (node (node (lf 1400971) (lf 1117010363386036310) (lf 1400971) (lf 1400971)) (node (lf 1573055) (lf 8191291225207982391364) (lf 1573055) (lf 1573055)) (lf 974935) (lf 1117019160485757030)) (node (node (lf 99516339626131) (lf 7969669054559328321544) (lf 99516339626131) (lf 99516339626131)) (lf 14027366541) (lf 3178801) (lf 83570400772120)) (node (node (lf 10625612834976808763408) (lf 675616914617319436) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 5973401625) (lf 3252619) (lf 136347495825452))) (node (node (node (lf 1597579) (lf 963875880085143616) (lf 1597579) (lf 1597579)) (node (lf 16040452267) (lf 936853186835775520) (lf 16040452267) (lf 16040452267)) (lf 8121098313) (lf 105562445217856)) (node (node (lf 1433745) (lf 15033303146) (lf 1433745) (lf 1433745)) (lf 15235326147) (lf 3227907) (lf 85772108431384)) (node (node (lf 117657878806662) (lf 7969741112153366380552) (lf 117657878806662) (lf 117657878806662)) (lf 16040730831) (lf 3391803) (lf 109961632677960)) (node (node (lf 11208532131) (lf 7453160227091591118868) (lf 11208532131) (lf 11208532131)) (lf 1117015867454570648) (lf 3539327) (lf 7896107282434980642868))) (node (node (node (lf 10000343173) (lf 963880278131654728) (lf 10000343173) (lf 10000343173)) (node (lf 483379) (lf 855780697364103206) (lf 483379) (lf 483379)) (lf 131407076245678) (lf 123159664713814)) (node (node (lf 5436088337) (lf 1117019159479009382) (lf 5436088337) (lf 5436088337)) (lf 1646665) (lf 3211535) (lf 9150395792063801491480)) (node (node (lf 88520954929289) (lf 999903580008464392) (lf 88520954929289) (lf 88520954929289)) (lf 712787) (lf 3195211) (lf 900818886352863276)) (node (node (lf 12148056197) (lf 855780696156143636) (lf 12148056197) (lf 12148056197)) (lf 123710025162959) (lf 1035911486239457304) (lf 123157382725684))) (node (node (node (lf 1122313) (lf 1117002666804543560) (lf 1122313) (lf 1122313)) (node (lf 170432221560870) (lf 1071950177185087530) (lf 170432221560870) (lf 170432221560870)) (lf 2023635) (lf 15033524324)) (node (node (lf 1812127763) (lf 5903624711100845686792) (lf 1812127763) (lf 1812127763)) (lf 5436416009) (lf 3178785) (lf 9150485864056349065240)) (node (node (lf 119857170497674) (lf 5903624713299868942348) (lf 119857170497674) (lf 119857170497674)) (lf 48934106488855) (lf 3514795) (lf 109958276907052)) (node (node (lf 1450149) (lf 6272631657866327261206) (lf 1450149) (lf 1450149)) (lf 7181475939) (lf 10470121572) (lf 98964503085108)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126451354222650) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288719403) (lf 8191237156723686408214) (lf 3288719403) (lf 3288719403)) (lf 130857387704486) (lf 1116991672963498036)) (node (node (lf 1206973497100812292) (lf 14630764644) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1581121) (lf 999913472794427462) (lf 1581121) (lf 1581121)) (lf 2039929) (lf 136347495776267)) (node (node (lf 810733705035423890) (lf 720650711867850760) (lf 810733705035423890) (lf 810733705035423890)) (lf 1695823) (lf 3326257) (lf 83571340345368)) (node (node (lf 106113677893777) (lf 8191102043237306908684) (lf 106113677893777) (lf 106113677893777)) (lf 8120901705) (lf 3449251) (lf 98963563167796))) (node (node (node (lf 7158066364012550996100) (lf 123159933616192) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1450033) (lf 8191237162221244547104) (lf 1450033) (lf 1450033)) (lf 1630363545429098570) (lf 105562445316160)) (node (node (lf 1433735) (lf 15033417840) (lf 1433735) (lf 1433735)) (lf 13490495683) (lf 3514795) (lf 963853888912719896)) (node (node (lf 48929945346069) (lf 855777396815904776) (lf 48929945346069) (lf 48929945346069)) (lf 1513254010252492816) (lf 3350935) (lf 136354072854648)) (node (node (lf 11476983971) (lf 6125039689778361270292) (lf 11476983971) (lf 11476983971)) (lf 122610245001371) (lf 85772108652568) (lf 900818889037381684))) (node (node (node (lf 13221601413) (lf 9150548940839411433544) (lf 13221601413) (lf 13221601413)) (node (lf 1482805) (lf 909818389160575014) (lf 1482805) (lf 1482805)) (lf 7584211025) (lf 117655261069319)) (node (node (lf 11879456909) (lf 136347495825514) (lf 11879456909) (lf 11879456909)) (lf 48933703852103) (lf 3326223) (lf 1116976278525132824)) (node (node (lf 119307280507017) (lf 7674728314962298044424) (lf 119307280507017) (lf 119307280507017)) (lf 14430134419) (lf 3391829) (lf 1116991671687872556)) (node (node (lf 6912532515) (lf 1071961174851829780) (lf 6912532515) (lf 6912532515)) (lf 122610177982670) (lf 1116976278524854283) (lf 1117015864970772532))) (node (node (node (lf 9740205143286557491204) (lf 109958679838792) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1581237) (lf 107764890779716) (lf 1581237) (lf 1581237)) (lf 1728691) (lf 15033524336)) (node (node (lf 14161191059) (lf 7231790284410349322248) (lf 14161191059) (lf 14161191059)) (lf 119311039013001) (lf 3195173) (lf 9150548914451132366872)) (node (node (lf 87971467575436) (lf 6493920523659648335884) (lf 87971467575436) (lf 87971467575436)) (lf 103367511405016791359471638) (lf 3309929) (lf 1117010363385823276)) (node (node (lf 96768164659336) (lf 855775198732140566) (lf 96768164659336) (lf 96768164659336)) (lf 7181459491) (lf 136349911933048) (lf 123158187737146))))) (node (node (node (node (node (lf 90117) (lf 1117002666804314170) (lf 90117) (lf 90117)) (node (lf 95668988559498) (lf 6494019608349008805910) (lf 95668988559498) (lf 95668988559498)) (lf 1603336999258325028) (lf 14630092807)) (node (node (lf 1138699) (lf 119861129543766) (lf 1138699) (lf 1138699)) (node (lf 2039961) (lf 122058542137414) (lf 2039961) (lf 2039961)) (lf 8121147479) (lf 7517011979)) (node (node (lf 7748434236364146507923) (lf 5903633718300100444168) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1663051) (lf 3260711) (lf 123155503775768)) (node (node (lf 6375612447) (lf 7674512144379207122956) (lf 6375612447) (lf 6375612447)) (lf 9076798002144061571222) (lf 3457387) (lf 15033253932))) (node (node (node (lf 1597573) (lf 136347898544186) (lf 1597573) (lf 1597573)) (node (lf 7449468967) (lf 7969903249436533407766) (lf 7449468967) (lf 7449468967)) (lf 6913040457) (lf 6711361547)) (node (node (lf 385041) (lf 136354072608888) (lf 385041) (lf 385041)) (lf 12953575585) (lf 1720444884563640414) (lf 136348770959472)) (node (node (lf 5838675991) (lf 855774098280972296) (lf 5838675991) (lf 5838675991)) (lf 6375989323) (lf 3506485) (lf 98966516301876)) (node (node (lf 1008911880453030032) (lf 972854491232124940) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 123709622509721) (lf 3416479) (lf 981890283963154484))) (node (node (node (lf 4630585349) (lf 105560230625344) (lf 4630585349) (lf 4630585349)) (node (lf 11215908654132681342992) (lf 972881984123240484) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 69826572574827) (lf 105562445430848)) (node (node (lf 1140957193) (lf 7517061220) (lf 1140957193) (lf 1140957193)) (lf 56630687883331) (lf 3227913) (lf 1116976278525018136)) (node (node (lf 48929945329673) (lf 792708305905909768) (lf 48929945329673) (lf 48929945329673)) (lf 123709085573321) (lf 3547567) (lf 10469900388)) (node (node (lf 55528894275619) (lf 6272631656766815633428) (lf 55528894275619) (lf 55528894275619)) (lf 999919527894007962) (lf 83566776221707) (lf 963869283418030132))) (node (node (node (lf 73735) (lf 119860190232648) (lf 73735) (lf 73735)) (node (lf 12148170917) (lf 8191291208715307974694) (lf 12148170917) (lf 12148170917)) (lf 974931) (lf 14630871140)) (node (node (lf 14027071633) (lf 6272523563778688778248) (lf 14027071633) (lf 14027071633)) (lf 4899528713) (lf 3277079) (lf 8486367048604578218008)) (node (node (lf 14563942553) (lf 972852292208869384) (lf 14563942553) (lf 14563942553)) (lf 679957) (lf 3424599) (lf 963875879145439276)) (node (node (lf 1035923583015338118) (lf 7969903248337021779988) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 123709958062288) (lf 98966516621364) (lf 98964503035956)))) (node (node (node (node (lf 286727) (lf 15033204794) (lf 286727) (lf 286727)) (node (lf 26941055131661) (lf 882809990636142614) (lf 26941055131661) (lf 26941055131661)) (lf 6912794663) (lf 98959939239947)) (node (node (lf 614411) (lf 117656200708182) (lf 614411) (lf 614411)) (node (lf 172627285327898) (lf 936856480001867844) (lf 172627285327898) (lf 172627285327898)) (lf 1040503) (lf 126453166194790)) (node (node (lf 1677893637) (lf 7231799291609604079624) (lf 1677893637) (lf 1677893637)) (lf 14027415693) (lf 3375405) (lf 1116976278525476888)) (node (node (lf 1318945) (lf 6051207673089068548108) (lf 1318945) (lf 1318945)) (lf 1777753) (lf 3391859) (lf 136347495727148))) (node (node (node (lf 1597575) (lf 900825486107148352) (lf 1597575) (lf 1597575)) (node (lf 16040468655) (lf 7674593220167616217120) (lf 16040468655) (lf 16040468655)) (lf 8121098341) (lf 9329164346)) (node (node (lf 81605370723245044590002182) (lf 136354475212900) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 5570650179) (lf 3162371) (lf 85772107874328)) (node (node (lf 83573018345606) (lf 747672309632122888) (lf 83573018345606) (lf 83573018345606)) (lf 7449862223) (lf 3424567) (lf 10469900346)) (node (node (lf 2886000675) (lf 6493929535256949604372) (lf 2886000675) (lf 2886000675)) (lf 136904298930329) (lf 3441023) (lf 864790092018352180))) (node (node (node (lf 2483200005) (lf 1116998268758081600) (lf 2483200005) (lf 2483200005)) (node (lf 1466419) (lf 999889283538534436) (lf 1466419) (lf 1466419)) (lf 69826438324271) (lf 109960223391816)) (node (node (lf 3288473609) (lf 8456634468) (lf 3288473609) (lf 3288473609)) (lf 98531217821732469624815622) (lf 3195149) (lf 8486313005409049673752)) (node (node (lf 10330573015638421454856) (lf 909831587460890632) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 123709085524113) (lf 3260743) (lf 136349911810160)) (node (node (lf 10773348923200854310916) (lf 6494019607249497178132) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1576312102153994270) (lf 123155503964184) (lf 1035947773143072820))) (node (node (node (lf 1122439) (lf 1035937872303915080) (lf 1122439) (lf 1122439)) (node (lf 3422871575) (lf 909831589742592042) (lf 3422871575) (lf 3422871575)) (lf 679987) (lf 15033204743)) (node (node (lf 1543675923) (lf 630578719320277000) (lf 1543675923) (lf 1543675923)) (lf 4899512329) (lf 3522841) (lf 900803495069286424)) (node (node (lf 1270031589404983306) (lf 8781623031379431981064) (lf 1270031589404983306) (lf 1270031589404983306)) (lf 1761367) (lf 3211615) (lf 105561572507692)) (node (node (lf 1450151) (lf 720658408449245206) (lf 1450151) (lf 1450151)) (lf 123709555343520) (lf 117658214293590) (lf 1035926878798266420)))) (node (node (node (node (lf 286739) (lf 7517012026) (lf 286739) (lf 286739)) (node (lf 1351106279510458380) (lf 1071961174986047510) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 135805726941351) (lf 98965107114036)) (node (node (lf 1663115) (lf 117656200806486) (lf 1663115) (lf 1663115)) (node (lf 12886466734) (lf 972888576092618822) (lf 12886466734) (lf 12886466734)) (lf 16712130791) (lf 1117019160754192486)) (node (node (lf 99516339626117) (lf 855768600722751496) (lf 99516339626117) (lf 99516339626117)) (lf 1712269) (lf 3211569) (lf 1116976278525526040)) (node (node (lf 1297054836638023696) (lf 720652910891106316) (lf 1297054836638023696) (lf 1297054836638023696)) (lf 66526426882121) (lf 3375481) (lf 136347898544172))) (node (node (node (lf 1335443) (lf 8486466149786613104704) (lf 1335443) (lf 1335443)) (node (lf 12819226791) (lf 972881983854805024) (lf 12819226791) (lf 12819226791)) (lf 1621361844068073572) (lf 1035933476472012864)) (node (node (lf 1695889) (lf 136354475212906) (lf 1695889) (lf 1695889)) (lf 1017928978064244931) (lf 3252619) (lf 1116978479696379928)) (node (node (lf 1253401) (lf 8191102041038283653128) (lf 1253401) (lf 1253401)) (lf 14966972619) (lf 3440955) (lf 1117002669220626504)) (node (node (lf 11476967587) (lf 7674521155976508391444) (lf 11476967587) (lf 11476967587)) (lf 1117012018962432152) (lf 10470088715) (lf 900818888232075316))) (node (node (node (lf 11074084997) (lf 8486466154184659615816) (lf 11074084997) (lf 11074084997)) (node (lf 417827) (lf 104464745283622) (lf 417827) (lf 417827)) (lf 16040706222) (lf 117656804687958)) (node (node (lf 5436219409) (lf 1117019159479058534) (lf 5436219409) (lf 5436219409)) (lf 44535120453701) (lf 3244303) (lf 83569595072536)) (node (node (lf 10805780631) (lf 1071961174046523400) (lf 10805780631) (lf 10805780631)) (lf 5839151171) (lf 3244369) (lf 123157382332460)) (node (node (lf 98967120789636) (lf 936853186030469140) (lf 98967120789636) (lf 98967120789636)) (lf 1008928926708973774) (lf 83571944275992) (lf 1035951071677956148))) (node (node (node (lf 9739988966106397196292) (lf 109959619313736) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 170432221560854) (lf 972881984928546864) (lf 170432221560854) (lf 170432221560854)) (lf 2023603) (lf 126458870685798)) (node (node (lf 5570224147) (lf 6272559592575707807752) (lf 5570224147) (lf 5570224147)) (lf 5973286921) (lf 3244321) (lf 963853889852588056)) (node (node (lf 88521223348365) (lf 6051198665889813790732) (lf 88521223348365) (lf 88521223348365)) (lf 52232641372183) (lf 3375461) (lf 109959619084332)) (node (node (lf 11879620745) (lf 6493992586751244533782) (lf 11879620745) (lf 11879620745)) (lf 7181492323) (lf 126454307283046) (lf 1116991671688364084)))) (node (node (node (node (lf 1106053) (lf 1117019159478976570) (lf 1106053) (lf 1106053)) (node (lf 3288719399) (lf 936831191234428950) (lf 3288719399) (lf 3288719399)) (lf 135255434215590) (lf 109960223064122)) (node (node (lf 9887652990688889487364) (lf 126458467958886) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 21475369008) (lf 1071975465952673862) (lf 21475369008) (lf 21475369008)) (lf 8121147481) (lf 136348770959466)) (node (node (lf 810731505810817156) (lf 7453205256490795139080) (lf 810731505810817156) (lf 810731505810817156)) (lf 5436465227) (lf 3375413) (lf 1116976278928293912)) (node (node (lf 123708011454621) (lf 855777397084340236) (lf 123708011454621) (lf 123708011454621)) (lf 5973286937) (lf 3506553) (lf 1116991671687921716))) (node (node (node (lf 1089541) (lf 123158188081216) (lf 1089541) (lf 1089541)) (node (lf 35737416622125) (lf 936836688792567840) (lf 35737416622125) (lf 35737416622125)) (lf 1630363545429098538) (lf 1116998269764829248)) (node (node (lf 1695879) (lf 126450951569508) (lf 1695879) (lf 1695879)) (lf 13490495621) (lf 3547567) (lf 119856968335384)) (node (node (lf 18143619768329) (lf 765686708141637640) (lf 18143619768329) (lf 18143619768329)) (lf 12396716465226540187664) (lf 3375425) (lf 15033663588)) (node (node (lf 12013887651) (lf 6272613642368306118676) (lf 12013887651) (lf 12013887651)) (lf 122060489244874) (lf 83565836697611) (lf 9150485879449511854132))) (node (node (node (lf 11074183301) (lf 963880279876485192) (lf 11074183301) (lf 11074183301)) (node (lf 169328347856932) (lf 936839987327451174) (lf 169328347856932) (lf 169328347856932)) (lf 7584210993) (lf 117656804786262)) (node (node (lf 10805715081) (lf 136347898544234) (lf 10805715081) (lf 10805715081)) (lf 5436416071) (lf 3195157) (lf 7379562404179991855128)) (node (node (lf 14563877015) (lf 7969876220142187741192) (lf 14563877015) (lf 14563877015)) (lf 14698569923) (lf 3473749) (lf 98964502642732)) (node (node (lf 6912598055) (lf 882786895523250196) (lf 6912598055) (lf 6912598055)) (lf 123710025179345) (lf 1116976279800709144) (lf 1035926877187637300))) (node (node (node (lf 9740205143287027277830) (lf 1117002666804592712) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1482905) (lf 936856487383924804) (lf 1482905) (lf 1482905)) (lf 135255098540210) (lf 136354475335800)) (node (node (lf 10403111059) (lf 666607516339306504) (lf 10403111059) (lf 10403111059)) (lf 118761216090308) (lf 3227941) (lf 119856968794136)) (node (node (lf 86321998758028) (lf 855765302456254476) (lf 86321998758028) (lf 86321998758028)) (lf 119311441748119) (lf 3342697) (lf 117656200593452)) (node (node (lf 58827831877675) (lf 747680006213517334) (lf 58827831877675) (lf 58827831877675)) (lf 15504007363) (lf 136349911965816) (lf 105560632983610))))) (node (node (node (node (node (lf 155653) (lf 123159664312378) (lf 155653) (lf 155653)) (node (lf 11678343306) (lf 855777397755428886) (lf 11678343306) (lf 11678343306)) (lf 1892455) (lf 136347495268359)) (node (node (lf 106507) (lf 123159664427094) (lf 106507) (lf 106507)) (node (lf 136352328220824) (lf 130854635290694) (lf 136352328220824) (lf 136352328220824)) (lf 991351) (lf 136348502524004)) (node (node (lf 1220629) (lf 6124994647185017716744) (lf 1220629) (lf 1220629)) (lf 1486230763019452426) (lf 3309863) (lf 1035911484024848408)) (node (node (lf 2080595991) (lf 7969660049559096819724) (lf 2080595991) (lf 2080595991)) (lf 1108004270019068054) (lf 3285391) (lf 15033303084))) (node (node (node (lf 1138823) (lf 981894682815037504) (lf 1138823) (lf 1138823)) (node (lf 11879702699) (lf 8781623039076013375510) (lf 11879702699) (lf 11879702699)) (lf 8121098343) (lf 136348502523962)) (node (node (lf 647185) (lf 126458870415460) (lf 647185) (lf 647185)) (lf 12953460897) (lf 210015244697710) (lf 9060728944)) (node (node (lf 5838725143) (lf 738665110377365512) (lf 5838725143) (lf 5838725143)) (lf 7449731147) (lf 3522869) (lf 98966516351028)) (node (node (lf 1335331) (lf 5903633724897170210836) (lf 1335331) (lf 1335331)) (lf 119311441666201) (lf 3359103) (lf 864790091213045812))) (node (node (node (lf 1409392645) (lf 105560633278528) (lf 1409392645) (lf 1409392645)) (node (lf 11216124826914795126800) (lf 882795691616272420) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 69826572574823) (lf 123158725189704)) (node (node (lf 2214731789) (lf 136347495776356) (lf 2214731789) (lf 2214731789)) (lf 56630687948871) (lf 3260681) (lf 83571339788312)) (node (node (lf 48930482233353) (lf 7453277314084833198088) (lf 48930482233353) (lf 48930482233353)) (lf 15101206729) (lf 3162439) (lf 126454307094630)) (node (node (lf 55528894341157) (lf 6493992585651732906004) (lf 55528894341157) (lf 55528894341157)) (lf 1826911) (lf 900803497418096664) (lf 963869283820683316))) (node (node (node (lf 188423) (lf 123158724902984) (lf 188423) (lf 188423)) (node (lf 12148170901) (lf 8781623047872106397734) (lf 12148170901) (lf 12148170901)) (lf 974899) (lf 126458468065382)) (node (node (lf 14027202705) (lf 6493884492663606050824) (lf 14027202705) (lf 14027202705)) (lf 5436416069) (lf 3293463) (lf 864774698855563288)) (node (node (lf 14563877001) (lf 999873890375745544) (lf 14563877001) (lf 14563877001)) (lf 729109) (lf 3490135) (lf 105560230330412)) (node (node (lf 11879637157) (lf 8781623037976501747732) (lf 11879637157) (lf 11879637157)) (lf 1013431976446263456) (lf 10470121530) (lf 1035926877456089140)))) (node (node (node (node (lf 155659) (lf 15033253946) (lf 155659) (lf 155659)) (node (lf 24741897609229) (lf 104463671541782) (lf 24741897609229) (lf 24741897609229)) (lf 56631493189671) (lf 864790088797028363)) (node (node (lf 1155211) (lf 1035945570495938646) (lf 1155211) (lf 1155211)) (node (lf 1414162721943142426) (lf 972885277557702724) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 7986798679) (lf 126451354222599)) (node (node (lf 3556974613) (lf 675614715594063880) (lf 3556974613) (lf 3556974613)) (lf 1663173) (lf 3440941) (lf 83571340247064)) (node (node (lf 35736342749209) (lf 6272568601973985820684) (lf 35736342749209) (lf 35736342749209)) (lf 5973401673) (lf 3424627) (lf 1117019159478976556))) (node (node (node (lf 1204363) (lf 900825487046672448) (lf 1204363) (lf 1204363)) (node (lf 11745452199) (lf 8191102054232423186464) (lf 11745452199) (lf 11745452199)) (lf 7584129097) (lf 900825487650652224)) (node (node (lf 1187979) (lf 15033417828) (lf 1187979) (lf 1187979)) (lf 13624713411) (lf 3187075) (lf 900805697582202904)) (node (node (lf 963853893275631750) (lf 7453232278088559411208) (lf 963853893275631750) (lf 963853893275631750)) (lf 14027448523) (lf 3522871) (lf 136349911810106)) (node (node (lf 3422871587) (lf 855766402504769556) (lf 3422871587) (lf 3422871587)) (lf 1117015867454570696) (lf 3473791) (lf 9150449850652492824628))) (node (node (node (lf 4630683653) (lf 1116998268758130752) (lf 4630683653) (lf 4630683653)) (node (lf 434227) (lf 765703200816054310) (lf 434227) (lf 434227)) (lf 69826438291535) (lf 1117002667811340360)) (node (node (lf 5435957257) (lf 136347898544228) (lf 5435957257) (lf 5435957257)) (lf 98531217821735768226848774) (lf 3244301) (lf 810731502924365848)) (node (node (lf 84122774184073) (lf 936853185225162760) (lf 84122774184073) (lf 84122774184073)) (lf 1008921229322158224) (lf 3293511) (lf 136349911859320)) (node (node (lf 10773348927598900822020) (lf 855777397621211156) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 1576329145188204574) (lf 83571944226840) (lf 119858847940660))) (node (node (node (lf 1237127) (lf 109958277136456) (lf 1237127) (lf 1237127)) (node (lf 7986274327) (lf 972881984525893674) (lf 7986274327) (lf 7986274327)) (lf 1666396739890462770) (lf 15033491556)) (node (node (lf 1812111379) (lf 7674476113383164837896) (lf 1812111379) (lf 1812111379)) (lf 5973352521) (lf 3195163) (lf 8486403077401597247512)) (node (node (lf 120407060603027) (lf 5534689831825006821388) (lf 120407060603027) (lf 120407060603027)) (lf 52232775721031) (lf 3277151) (lf 109957874253868)) (node (node (lf 11879637129) (lf 7969714098252183502870) (lf 11879637129) (lf 11879637129)) (lf 1859683) (lf 14631010443) (lf 98963563561012)))) (node (node (node (node (lf 548883) (lf 136347495727162) (lf 548883) (lf 548883)) (node (lf 1351104630041640972) (lf 882787995034877974) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 135255904018658) (lf 98963563118603)) (node (node (lf 1155085) (lf 15034171498) (lf 1155085) (lf 1155085)) (node (lf 12886466734) (lf 1071967769371164742) (lf 12886466734) (lf 12886466734)) (lf 16712130775) (lf 126452897923174)) (node (node (lf 6641530511650192507012) (lf 6125039683181291503624) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1613965) (lf 3244337) (lf 83571340296216)) (node (node (lf 106113677893785) (lf 855774098549407756) (lf 106113677893785) (lf 106113677893785)) (lf 48934106505241) (lf 3408249) (lf 123157382381620))) (node (node (node (lf 1597587) (lf 963875880890449984) (lf 1597587) (lf 1597587)) (node (lf 16040452263) (lf 882793492593016864) (lf 16040452263) (lf 16040452263)) (lf 1621357445350457416) (lf 105562445267008)) (node (node (lf 1433739) (lf 15033417834) (lf 1433739) (lf 1433739)) (lf 1613893) (lf 3318163) (lf 864774695634173976)) (node (node (lf 18143619768341) (lf 8781397851398063046664) (lf 18143619768341) (lf 18143619768341)) (lf 16040714443) (lf 3473723) (lf 117658214072406)) (node (node (lf 12013838499) (lf 7969669061156398088212) (lf 12013838499) (lf 12013838499)) (lf 9150593986187843141784) (lf 136348502523915) (lf 8486403092794760036404))) (node (node (node (lf 13221568645) (lf 963880278534307912) (lf 13221568645) (lf 13221568645)) (node (lf 12148170915) (lf 972881984257458214) (lf 12148170915) (lf 12148170915)) (lf 131407076245678) (lf 1035945568885194759)) (node (node (lf 9731940489) (lf 126452293828710) (lf 9731940489) (lf 9731940489)) (lf 4899528773) (lf 3260687) (lf 1035911484024504344)) (node (node (lf 119307817394327) (lf 882780298453483528) (lf 119307817394327) (lf 119307817394327)) (lf 14698602707) (lf 3342673) (lf 98962757812268)) (node (node (lf 1368103) (lf 972881983049498644) (lf 1368103) (lf 1368103)) (lf 123160269373646) (lf 83571944325144) (lf 123157382774836))) (node (node (node (lf 79791760533807327459983364) (lf 1035937872975020104) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1396180759026647062) (lf 1071961176730878000) (lf 1396180759026647062) (lf 1396180759026647062)) (lf 1859795) (lf 126458870718566)) (node (node (lf 10134659219) (lf 6493920521460625080328) (lf 10134659219) (lf 10134659219)) (lf 114912455598217) (lf 3277089) (lf 8486466127796380549144)) (node (node (lf 720662262378037388) (lf 6124985642184786214924) (lf 720662262378037388) (lf 720662262378037388)) (lf 103367511432038939215151174) (lf 3391845) (lf 119861129429036)) (node (node (lf 1351817) (lf 738672806958759958) (lf 1351817) (lf 1351817)) (lf 6913024035) (lf 10470121578) (lf 98964503134260)))) (node (node (node (node (lf 1138821) (lf 136347495776314) (lf 1138821) (lf 1138821)) (node (lf 7449485359) (lf 972859988790263830) (lf 7449485359) (lf 7449485359)) (lf 135255904018598) (lf 117656804573242)) (node (node (lf 702640716170477700) (lf 136354072559722) (lf 702640716170477700) (lf 702640716170477700)) (lf 21475368992) (lf 206716307161176) (lf 9329164394)) (node (node (lf 810733705035423876) (lf 7969714090555602108424) (lf 810733705035423876) (lf 810733705035423876)) (lf 5436465223) (lf 3391797) (lf 98966515908652)) (node (node (lf 123708011454617) (lf 855780695619272716) (lf 123708011454617) (lf 123708011454617)) (lf 8120901657) (lf 3539321) (lf 98964502691892))) (node (node (node (lf 872488965) (lf 123158188130368) (lf 872488965) (lf 872488965)) (node (lf 62126769446959) (lf 999887084515278880) (lf 62126769446959) (lf 62126769446959)) (lf 1630361895557480490) (lf 1116998268757737483)) (node (node (lf 1695919) (lf 126451354222692) (lf 1695919) (lf 1695919)) (lf 109964384813188) (lf 3383707) (lf 83569594957848)) (node (node (lf 48930482233367) (lf 7453250292487068925960) (lf 48930482233367) (lf 48930482233367)) (lf 12396716465226540187664) (lf 3408193) (lf 15033663600)) (node (node (lf 15235113123) (lf 855771900062990356) (lf 15235113123) (lf 15235113123)) (lf 122060489244826) (lf 83572212203544) (lf 900818889976905780))) (node (node (node (lf 13221666949) (lf 119860190019656) (lf 13221666949) (lf 13221666949)) (node (lf 169328347856916) (lf 972868784883286054) (lf 169328347856916) (lf 169328347856916)) (lf 62129856716849) (lf 1117010364392734806)) (node (node (lf 11879456905) (lf 136347898544240) (lf 11879456905) (lf 11879456905)) (lf 44535120453641) (lf 3162391) (lf 7896071238244798824472)) (node (node (lf 14563877013) (lf 8191237149027105013768) (lf 14563877013) (lf 14563877013)) (lf 14698569875) (lf 3490133) (lf 15032860716)) (node (node (lf 10847144907794593103878) (lf 936830091722801172) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 123710025179297) (lf 83571944439832) (lf 98963160858676))) (node (node (node (lf 13490069641) (lf 1117002666804641864) (lf 13490069641) (lf 13490069641)) (node (lf 2039989) (lf 972885284402954308) (lf 2039989) (lf 2039989)) (lf 2023543) (lf 15033491582)) (node (node (lf 14161207443) (lf 7674512142180183867400) (lf 14161207443) (lf 14161207443)) (lf 114362699776136) (lf 3162407) (lf 119856968843288)) (node (node (lf 87971467526284) (lf 7231790286609372577804) (lf 87971467526284) (lf 87971467526284)) (lf 122610110881943) (lf 3359083) (lf 15034171436)) (node (node (lf 90067113590792198824411146) (lf 7674593214670058078230) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 15504007331) (lf 98959536521227) (lf 1116998268757737530))))) (node (node (node (node (node (lf 286725) (lf 15034171450) (lf 286725) (lf 286725)) (node (lf 11476942986) (lf 7969759134248457289750) (lf 11476942986) (lf 11476942986)) (lf 7449927751) (lf 136347495268363)) (node (node (lf 221195) (lf 123159664525398) (lf 221195) (lf 221195)) (node (lf 172627285393450) (lf 972891881472720976) (lf 172627285393450) (lf 172627285393450)) (lf 8523800679) (lf 136348770959460)) (node (node (lf 1677893651) (lf 6493929528659879837704) (lf 1677893651) (lf 1677893651)) (lf 14027415749) (lf 3326247) (lf 83569998069784)) (node (node (lf 6375596059) (lf 8191020978444014092300) (lf 6375596059) (lf 6375596059)) (lf 1108007568621101206) (lf 3482023) (lf 15033417772))) (node (node (node (lf 1204359) (lf 900825485301841984) (lf 1204359) (lf 1204359)) (node (lf 11879702695) (lf 6125057710773940551712) (lf 11879702695) (lf 11879702695)) (lf 7584145481) (lf 136347495383051)) (node (node (lf 647199) (lf 15033253988) (lf 647199) (lf 647199)) (lf 4765294659) (lf 210015244697694) (lf 136348502573176)) (node (node (lf 84023517438318590189256710) (lf 855775197792616456) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 6375989319) (lf 3359031) (lf 98966516400180)) (node (node (lf 2617548835) (lf 6124994653782087483412) (lf 2617548835) (lf 2617548835)) (lf 136904298930377) (lf 3383707) (lf 8486367063997741006900))) (node (node (node (lf 2483134469) (lf 1116998268758032448) (lf 2483134469) (lf 2483134469)) (node (lf 11216124835161333678096) (lf 7674728330355460833316) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 69826572574767) (lf 109960223293512)) (node (node (lf 3288473613) (lf 8456585316) (lf 3288473613) (lf 3288473613)) (lf 98530627489893313900199942) (lf 3326217) (lf 7379508360984463310872)) (node (node (lf 10330573015638421454868) (lf 882809989696618504) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 14027399313) (lf 3211591) (lf 10469900394)) (node (node (lf 55528894275589) (lf 747678906701889556) (lf 55528894275589) (lf 55528894275589)) (lf 69825364418639) (lf 963853892201398296) (lf 963869284760207412))) (node (node (node (lf 319495) (lf 123158725001288) (lf 319495) (lf 319495)) (node (lf 12148056213) (lf 855780697632538666) (lf 12148056213) (lf 12148056213)) (lf 811091) (lf 14630871146)) (node (node (lf 7674638256168252833928) (lf 855760904141242376) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 44535120437257) (lf 3424537) (lf 9150449835259330035736)) (node (node (lf 7969714099905612644488) (lf 7969930263337716285448) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 5973254165) (lf 3539287) (lf 105560632983596)) (node (node (lf 1368229) (lf 6125039690877872898070) (lf 1368229) (lf 1368229)) (lf 123709958062240) (lf 109961632866376) (lf 1035926877858742324)))) (node (node (node (node (lf 286731) (lf 15033303098) (lf 286731) (lf 286731)) (node (lf 26941055082509) (lf 936853186164686870) (lf 26941055082509) (lf 26941055082509)) (lf 61029808136231) (lf 900818890580885556)) (node (node (lf 1269899) (lf 1117010363385987158) (lf 1269899) (lf 1269899)) (node (lf 12886466734) (lf 999906875724578884) (lf 12886466734) (lf 12886466734)) (lf 974951) (lf 126452897808486)) (node (node (lf 10182836929063844724740) (lf 7674521149379438624776) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 1712325) (lf 3457325) (lf 1035911484695953432)) (node (node (lf 35736342700049) (lf 6493929530858903093260) (lf 35736342700049) (lf 35736342700049)) (lf 8120901719) (lf 3539315) (lf 136347495776300))) (node (node (node (lf 1335435) (lf 981902379396546624) (lf 1335435) (lf 1335435)) (node (lf 12819226795) (lf 855780696961450016) (lf 12819226795) (lf 12819226795)) (lf 8121000009) (lf 123158188318784)) (node (node (lf 1187975) (lf 126458870497382) (lf 1187975) (lf 1187975)) (lf 14161584323) (lf 3195139) (lf 85772108333080)) (node (node (lf 117657945956486) (lf 7674593206973476683784) (lf 117657945956486) (lf 117657945956486)) (lf 14966989007) (lf 3359035) (lf 109961632579656)) (node (node (lf 6644097059) (lf 675621312663830548) (lf 6644097059) (lf 6644097059)) (lf 1008925627905540248) (lf 3506559) (lf 864790092957876276))) (node (node (node (lf 9463472261) (lf 1116998269160849472) (lf 9463472261) (lf 9463472261)) (node (lf 3959857203) (lf 8781415882289246978086) (lf 3959857203) (lf 3959857203)) (lf 69826438291503) (lf 109960223506504)) (node (node (lf 3288604689) (lf 126451354255462) (lf 3288604689) (lf 3288604689)) (lf 98531217821735768159698950) (lf 3162383) (lf 810731503327019032)) (node (node (lf 10268893333) (lf 972881982244192264) (lf 10268893333) (lf 10268893333)) (lf 1728595) (lf 3342663) (lf 864790088797028396)) (node (node (lf 12148056227) (lf 7969759133148945661972) (lf 12148056227) (lf 12148056227)) (lf 123710025195735) (lf 83569594793995) (lf 1117012566435889204))) (node (node (node (lf 1368199) (lf 109958679789640) (lf 1368199) (lf 1368199)) (node (lf 170427658059798) (lf 1071961176328224810) (lf 170427658059798) (lf 170427658059798)) (lf 2023651) (lf 15033204747)) (node (node (lf 5570207763) (lf 5534689829625983565832) (lf 5570207763) (lf 5570207763)) (lf 48933703852041) (lf 3244315) (lf 900803495874592792)) (node (node (lf 85772310036618) (lf 5682263784414951669772) (lf 85772310036618) (lf 85772310036618)) (lf 52232775720983) (lf 3318163) (lf 1035937872303685676)) (node (node (lf 1368201) (lf 6125057705276382412822) (lf 1368201) (lf 1368201)) (lf 6913040483) (lf 15033663627) (lf 1116991671688314932)))) (node (node (node (node (lf 548899) (lf 8456536122) (lf 548899) (lf 548899)) (node (lf 1433647) (lf 7674728322658879438870) (lf 1433647) (lf 1433647)) (lf 1108016365720846502) (lf 1116991671687872523)) (node (node (lf 9887652990688889487364) (lf 136354072559716) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1564846) (lf 972891874627551302) (lf 1564846) (lf 1564846)) (lf 16577781975) (lf 7517061131)) (node (node (lf 702645114753925252) (lf 7231844327605877866504) (lf 702645114753925252) (lf 702645114753925252)) (lf 114362766885004) (lf 3309873) (lf 1116976278525575192)) (node (node (lf 123705863938201) (lf 747674508655378444) (lf 123705863938201) (lf 123705863938201)) (lf 66526426882073) (lf 3424633) (lf 1035926877187293236))) (node (node (node (lf 1597603) (lf 9150548936441364922432) (lf 1597603) (lf 1597603)) (node (lf 16040583343) (lf 7674728328156437577760) (lf 16040583343) (lf 16040583343)) (lf 61030076604459) (lf 105562176880704)) (node (node (lf 1695883) (lf 136354475212912) (lf 1695883) (lf 1695883)) (lf 6778593349) (lf 3449251) (lf 900803493190008856)) (node (node (lf 13745439023113) (lf 6494019600652427411464) (lf 13745439023113) (lf 13745439023113)) (lf 16040845519) (lf 3522875) (lf 1117010365802020950)) (node (node (lf 15235063971) (lf 8781325800401094754324) (lf 15235063971) (lf 15235063971)) (lf 1117015867454455960) (lf 85772108619800) (lf 900818888634728500))) (node (node (node (lf 10000375941) (lf 963880278936961096) (lf 10000375941) (lf 10000375941)) (node (lf 12148170899) (lf 1071961176059789350) (lf 12148170899) (lf 12148170899)) (lf 131407076245678) (lf 1035945571099918422)) (node (node (lf 10805715085) (lf 1117019159881777254) (lf 10805715085) (lf 10805715085)) (lf 40136939708425) (lf 3293455) (lf 83570400378904)) (node (node (lf 10268893321) (lf 7453367386077380771848) (lf 10268893321) (lf 10268893321)) (lf 14430134467) (lf 3375445) (lf 98963563118636)) (node (node (lf 3154436131) (lf 999903580813770772) (lf 3154436131) (lf 3154436131)) (lf 123160269340878) (lf 1116976279532273688) (lf 123157382823988))) (node (node (node (lf 9740205138888510980100) (lf 9150620998433449492552) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 170432221462550) (lf 972874282441424944) (lf 170432221462550) (lf 170432221462550)) (lf 1859763) (lf 15033303047)) (node (node (lf 10403094675) (lf 855765302187819016) (lf 10403094675) (lf 10403094675)) (lf 119310502109321) (lf 3178789) (lf 963853890657894424)) (node (node (lf 87971467575444) (lf 6272559594774731063308) (lf 87971467575444) (lf 87971467575444)) (lf 103367511432038939215151126) (lf 3457381) (lf 117655261069356)) (node (node (lf 1450121) (lf 7969732112650693017622) (lf 1450121) (lf 1450121)) (lf 7181459523) (lf 10470121584) (lf 1116991672091082804)))) (node (node (node (node (lf 1204357) (lf 136347495825466) (lf 1204357) (lf 1204357)) (node (lf 3154468903) (lf 999881586957139990) (lf 3154468903) (lf 3154468903)) (lf 7584145509) (lf 15033491514)) (node (node (lf 139271) (lf 136354072559728) (lf 139271) (lf 139271)) (lf 175926222913568) (lf 16712130777) (lf 136348502524016)) (node (node (lf 1237015) (lf 6272631650169745866760) (lf 1237015) (lf 1237015)) (lf 6376005711) (lf 3424565) (lf 10469900332)) (node (node (lf 864779649611399312) (lf 7674638245168773726220) (lf 864779649611399312) (lf 864779649611399312)) (lf 123709622509769) (lf 3187075) (lf 7379562419573154644020))) (node (node (node (lf 1409359877) (lf 123158188245056) (lf 1409359877) (lf 1409359877)) (node (lf 62126769446957) (lf 855777398694952996) (lf 62126769446957) (lf 62126769446957)) (lf 1957999) (lf 1116998270033264704)) (node (node (lf 927837190414745734) (lf 1117019159478976612) (lf 927837190414745734) (lf 927837190414745734)) (lf 47834058006599) (lf 3178761) (lf 1035911484024389656)) (node (node (lf 48929945346057) (lf 855780695350837256) (lf 48929945346057) (lf 48929945346057)) (lf 14027448521) (lf 3440961) (lf 136354475507832)) (node (node (lf 8338730055520019054755) (lf 720657308937617428) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 122060489179290) (lf 810731504870522904) (lf 963869283015376948))) (node (node (node (lf 13221798021) (lf 119860190117960) (lf 13221798021) (lf 13221798021)) (node (lf 1387137825643986964) (lf 999890383050162214) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 7583965233) (lf 117656804900950)) (node (node (lf 14026940553) (lf 5460866824533992112136) (lf 14026940553) (lf 14026940553)) (lf 5973286983) (lf 3211543) (lf 981890282084106264)) (node (node (lf 10805780617) (lf 909801896486158344) (lf 10805780617) (lf 10805780617)) (lf 729171) (lf 3539285) (lf 136347495383084)) (node (node (lf 15503515811) (lf 972858889278636052) (lf 15503515811) (lf 15503515811)) (lf 123710025113761) (lf 83572212875288) (lf 98963563511860))) (node (node (node (lf 13490135177) (lf 109959619412040) (lf 13490135177) (lf 13490135177)) (node (lf 1581209) (lf 114361960628294) (lf 1581209) (lf 1581209)) (lf 8523817079) (lf 126452897726564)) (node (node (lf 12013756563) (lf 7969660047360073564168) (lf 12013756563) (lf 12013756563)) (lf 118760746287240) (lf 3211559) (lf 119856968892440)) (node (node (lf 2214846491) (lf 666609715362562060) (lf 2214846491) (lf 2214846491)) (lf 1108007568621101266) (lf 3391851) (lf 136354072559660)) (node (node (lf 90068884478223274941366282) (lf 7969741119849947774998) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 6778806309) (lf 98965375057964) (lf 109957874253882))))))
set_option maxRecDepth 524288 in
private def p16311 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x93c146443d811602241f8843c96ab019c2a68b0115c22c0c00781dc933f033406180cb133d2d4e15482e315eb0b2457a8076896b038c25a4b518086032c1758076969f010c16b82c9169b2bd403a412b81f604aa5a5c35507752d2607d816e94470d541e783ba83ff08240d481fe93c70f6c19783d6936326c409b8143144526c64d8813f13c52d1e57181dc829b03d40a68116968b0f7c0d14b43958e0a6a5a0c22916510ac615882bc967f077400b82c895f30cdc57c4aaf846e2aba59ec24f050d2cee12d8b398a3a14f414d429381620a4a590c4c300e52c7613f829489df049c277816a96270df409741b5836a074a57fcb0500ed2be611b845495b7102c2c484fc8a130a9c16441ff843214240ff45a788160b322d1c299051d168658280728b3f150414e42b185620abc23d459984e21646293851a80b7099c02d811a8b1f133404c458995fe0b2204dc0850135161e03385a28b0b022c5904583830a2c4a256c0690959043e1918af881db03b4087457d83022c7203bc06300ed01ce031807280f3018c03c407580c601d20ffc08903fd05ae043816a859701a416542c980d20b2204bc085012d0b1e03482c6859f01a416742cd80d20b32093c065024d0c1604583048133021404c457182a62caa274c59909d1158e2cc85628a57166429544e78b32139a00cc591003113ee2c884fa8a87167c56d44ab8b3e12aa2a0c5430a8114de2a185368a4b150c29244eb8a8613aa2aec5710ab915ee2c385828aef161c2bb44b18b4e12c22bcc5a70af914e629c857a8aab14e42aa456f8ade15e22b6c5850ad913d62c284f4895f168425744f98b4213e2236c58f08d912c62c4846c803312c400c44af895e0062255c4ab00312ade0488ab68403024410041e380de078a101c091040508160488204840f0244103412f80da04ba098c06d026102060358080813b023404e412d80da04b20b7c08f02dd2ab602a8aac953b01bc54e44c38986164427981928a1f161c2874aef81962bba59bc345060104ae036815102552cd61f081a096670f541eb8b3186aa0f02597c41f04892cb60478b28965701bc0954575812215d2555c0551555077603381dc89ab01ac59540ab89aa02aa595c3a3073e0202594c0e5096b0cbc05f409b896a026a57ac545097d134615480ab15ea1342593c2b905f915462a385a10aa12c9607080be9647038459144cf80c602ac267859f097e01dc00385a296470a940cf4af58b421544182454981562bd409344d38156133c269859f0b2212fc2a4807500120b1a19dc45d06752c86065832109650c6e18d806305520b7416444d989b202aa58fc0ab099e167c25f8076963b018c09d812689670b8c03184b295b7133c05545a395b607722c5c5a30b1611b258cc06316312c6e582851480f7018c03d4b19808201ca277c4e109dd2ba600c80ab15d212ba58bc0f51615153e29c854e896b12d405544db89a202aa087c03f00c6032403a84db021d0a7e2cb829e962b2c1426641fd811207f2589c18915ae0a242d7c5a90a63168c29845978a7e16642cb44d789ae02aa2b2c5650ae216ba2acc5a30ab12c4609a825c959b093c12e452f85362b342974ad195a2096a587c24f04b52c36128828889b7136c2d084c081ab0cc405f404f81aa013a585c06d02552c2611b8296960f057c15180db033d2bee1278afa8a0316442804b058b22130a577c06715dd064609d819095f7096c561828895e7169c297451381c60f840d145098a12144c1224aef807e01ca123caef048d132e2d084ca8a2314441224573954e15ca282c5a10a1113f60338afa896b133c2cf84c8809f0234027809c895b13f428284ad096a12fc2a68af29607134c05544b38156133c26984ad096612fc2a48af395e601da580c5910a912bfe282856f0a992bf628b824495f706ac0ee4af985520dcc16745138b42144a57bc093065a02fa270c59109c12bd6270859109a5145e25a851695e7002416444dd8b3e1372296c073015614b425f4af1845e0a5a577c29905212b8e57184fc95db167c27e4aeb85420a4a276c5a109d915162cf854495d316842684ae785420a42572c2a3052513c605584cf095a13c40c944e389c616142814ae38b3e12fa570c4b50a092b7e0cd83e895bb16a42bfc5a30afd2b6e28280ab096a135a56cc2a30521144605585110a5b167c2674171811e05c225dc4bb0a592b0e561852e8b4b2b2c25ec4bd0b492b5e23f84a6957b2af42974ad5849e2b4e24e825d15a3165428ec5a30a3912de2cb84b70a7e0a6a25ec4bd0b261272567c47f09392b3625e853a9597122c2534ac9853a09cc563c53b0a4f169c293451f8a3e0a7425b853e958b1694561c5a70a352b06126825c957f01fc180458d824609ca274c58d08d912e625c84e8957b169c2c94abb896e14ac13945618b4e158255cc5990a3d08061178200956f08b41014ab5891609c2176c2ed12ce0b6c4b142ed85da0b7c4b04ab389fa167c28841b78b0a138a0dac1b5036e11ea558c06b01c6058417c8080955f0cdc05f4aad81b601ac0b082f7010115a62cf8568870f0cbc1a64381870e11c41c04aab80d6037c17a80808aeb08c4102434b8b4615d21a1c343069602fa554c4a50b262a9e2d385a4954b120c1cb849c95470e3c4434aa1890a127254fc251050d2a760dc822d03c5) (q (ReplayFast.packedGroup 6 0x4ec5238b9d0bad291e21885d4948b0b444f04a3d83f62a7a237c06d08ea11bc1c44a39888a2df251bc483093906be0d784fc942f0bcc50e490185e629da0d7c1af0056240450b4a198196086c2a18549097e00140394a1785c60bcc037806d00c229dc50e8a5d13ba032c0c4821b060e0c4454989a316fe00f4264809893bf01ac17182ec9203240401549dd85d60bcc5464901878a0b4417383e7173e13f627e88fd85c60eb227ec06b05d90b9e05c80af054a0922015c2e705c600aa1d1c1ab0b0d00ae01582e7075a00ac17383a305d60c3c54644c3843e13f21d1c2f305cf00ac03582ed005606be035830f035e23f44b141af861e01ac16f82e912a900ae1d182d100d600ac00d81af05ce0f6c4b282d5057a2572173c1af05ce0b4403582db05aa27844ac42e7835e0b44035802b0036258417282bd12a906be1d181af12020b5c173806d09860f6c1f08a1f147a057409d82b70b99130e036802700362a6450d815d07ba046c51d8267019204ec0c084c3149124060d7815d035e0e8c4ee83db07ba277c48080c905a201b4013801b0236099c4f08a1705ba285450c8a44942f03240368a17148e28660c084c293c300ac00d82bc93bf0b44015801b057a28d416e8a3693bb0b44015801b13ba277c16e82bd15220f8451c49df8056006c15e8a8e93bb24040368027003603241718a1f02ba060408d82671496130e2618b1892030b44015801b057a01b448082dd151e28541ee8bae920324045488a1707ba04ec51b490187b60f8450c813b147123f616a895a91f716541dac51d15810eb617882f3152d06be0d7806b11f60eb417889dc875b06bc03588fb13c20bcc4ef83db07472e841da41af85c62e840d7806b12020eb41d183b58cf610bc33643a380da01ac47e83a302cd0eb616f806b11fe2e940358bb511fd06be035890105a20eb40d78ba10c8a0ed447f41af80d601b447788fd11e22edc5d288fe835b06bc0d684b0976f04f41b885c691fb0f741ef88ff05b223f21d6c06b120201b447783ad11e2058c47f82d906e223f41ef8650875b01ac480806d0316059c1d68ba587b62e9447e400d8a962c040db8b03001a049a5dac2d1076d19fe33f869097670b544ac467f885210bc33f441d88ea11bc1c24419883a11bc20c4551815e15421d6c2d117420eb25d8c011059d2ebe09d8a34937f01b44f58137137d2eb623f84a297570a8c4a44ba9834e2bfa5d3c2d1075915460b181a289a3022c26843058aa20c125c0c18517012e9603582db11f52bd600b800715e92e8e036806b05b6243259dc24d16752d3e1538b4e92d701ac4b5840f12c519162e58651072a19125d0c281170b02e4057824900de01ac13e8b8503f12e7e05d80af06992e7613e811a97372b2c5ccc29b172f15042d84b85803600a40e94b798a3a09724d9c13b028226ca2adc55b0b6d2d1e262854b05ba0b1c004807495ff086c2c344ad895a0772564c1851591273e0d388f3844607722bcc33915fe154a277c18501e204d427745778af2146a2afc723021a1aba2adc10d0bc1119e036812d005a02fa12fc2b704be0da4233846b080623cc12e425f8ab6157c2bb852504bd26ee5a380768bff024c0468031003a0af418b45e58126023c1df45bd885617c20cac08d011e065226ac28116f213542f282790bfe09fc2de8251090a26a61ce810d15a523ce2bb85208c430234047817a89ab13542f245f5892e0e122f7c0b70126023c59883d7077d17962f28b850336188226ac4d504f22e1415282a30bde17d4046809114ce083c4cd45f584f22e1415282a30bde024451f801d005e074a2f7c08d003a00bc5ca81d31329135613c827f09aa0a9415185ef005a007408a808d0bc625ec10589d08bdf0a8c016801d022a02442f189cc8bd72ae458744d584fe09e40a784d503f617d226ac5b9005a007408a80ad0122178c4dd89a9027604f409188f3139e17ac26a85ee972b0834104899c932b26541058a408bc716e408685e291ef23dc09f89d4972712442c64b798bf60234016801d011e09fc13c8b7896a715ec29a45ed86422d4a0a7c02d02622cc40a785ec972312145c84abb957616aa5c7cb8f04e52e46139849d171f12ec2ce4b318126023c598414f805a053c5854195832a05e25c6c48504a209742c8827297170234047819702f12e261a283ea970f12141288ac8829f02340478153029e05d25c2c08d011e05e20dec4e90b5506ee0dd81bd08f50c9619282a9081e0b3a5c1c40f05992e06078854896ff022c191854296fb121c2524b7b844a06cc1014875885e10ac43a4b15884a10a4210886e944b01b41c04a0787e2100a4f2c5971541125624a8b14936f2d3416349b1936226dc09b8143144a10dc50349b793ca04fc4d48437136d27964e7843713c928864c2813f12d9035e07180d7130509de510840913f509be137846504ed2de608d817a962b0e842504097962a025a5bbc0c3007a02625bac091045e02fa5b9c0eb01e225ba5b8c4af09811526032854896df02cc058845296db0ca420382c896d703ec0984b69845e0a3a537c1fb088629ba5b3c3ab07cd2d961aa83bc823b03dc0b74119823a007c08c4b638886129212fc25f08d2100a5b0c18b07cd2d7e126827296bb065c1f24b5b8a662ae45664b598b2a12722cbc5970539084e11f821296af) (ReplayFast.packedGroup 6 0x97e086825e932308fc5cc4969849a043412e417782d205da4b3c26115ba12a22d0cacb158a23ea1a3c5a104c30fc421d4215838a098410a433f867e0d1a4b2caa9093903f607e812c92c7110c33f495f88e20f02251c4430916128a4aecaa71759256e0ef841a92af01540fc4945849a121413845c5805617124a1c431084e1fa24a0c41b082a0784229493d847e0a6a49dcb9909490986130850c9237110c21c8461094921b623a841687130e24215843110d90e26461842f10f1036611f891a813b2c2c1c4405780ae036404e4925853a2e5c56548f9889223e456e8b7c9237071459d4917849a162c5ac425f8736097a2b7c56f0a99243e1a884b09217093424784b092032e6433f48bb91762a8247ec1c511f7093412d4885871e221247cc3f3089210e2479c335017d23ae24b841491d30bec02a83008b3f167c2d848bb849a2b423dcc42b085e1ee243bc123172121d6215842d10f51ace015864c8c5b00ac3164023806a008c08d4347868e02fa356c35700710a7e14f849c8cff122c252437f892e0dfa329cac3167919161ac80388bcf0e644334261957209822d7c35908f516b61a283a707c5169647d8aa08b4315ec2d684a48b1f00ac30745798e6610ac39845518056179a27ecb0d0b5e129226fc0cd0af1136e24585a489a703345a344cd972a2652188c48306210d9e03383668997065c5b344c986522e0a25ec42110e9043e034810e81db050407644af881e0cca256c08701122d5a1efc1c504290ebe2698003002226da00fc01f006a0af21d6c47708350e4e0658332869b0a9c165433395ea12b2191c42b084a22ea188c38f06a20de2176c6ad07321aca173c42d084e10c445f42bf91fa0bb210fc41f085a10ac43b41d790e22c544354097807a025a0a6c051029906be1fe8038833b06e455b40978186025c039416786660ee41ea409b81f62c2a04cc1b103c501361c78650808b103c479402b81360b8c022802b01360c3c485404580da00ac035821f1746243a015c09b05c6291402280990056026c035804d026a06740d783e102cd0676168819c809b011404c82d1009a06765d083b6809b29140228099013601ac02685d707422a342e383db06e60b544ae404d808a291a024c4bd09450116522821f0132058c099802b01d6026c037806b00c2075c02482e7008a06740c0830b05aa24a44a088e90436033c19184cb057d011604d8099043e012417381d702c604cc01580eb017201bc03580610052011448d892d12ae25140c082a7009a033c10d82bf06ce080c49e42f38302033c2a440458136026410f804900560c4c0b182a906420b54037806b00c224a448b804511d10b9e173808b00d60c2c16a895685cf021403582d511d10afe26f82bf09b5012610f8048857f0afc09341d7817202bc13f8248833b01ac0b3c2d5122d026610f809905be026a04cc09900d600ac082806d033a059c04d81d705aa256c188817d0b6d075e035802b020a01b40b383eb0b95067604d89df0132026c16880bb015e0d3403583df144a25a41b985c7032e17a204cc06b013600ac16880af026604d448e809912b60b4c4b3819d03460f7c512896906e60adc329419d833a2e7a04cc30f09f90116022808501d6060404c80c5099a132400c81d70a85087e171809a82bb06241b981268137057404d82e7072624041c9802b0136087c1d683af05e604dc0378a5d15de13042658b76875f0bcc4d143ad80da285a1c9c2d10136057452480b915ca0bc453f419d833a066c13c855a843f0eb418889dc82bb026c015815d072600fc4c980c30b1e264c0618105137e087a1c9c2f105d628ec1888a3482bb0e4c0ae809b005601b450d8181019200fc525439385e2026a0aec15d0302026c015806d0282032401f82eb142a01cc18884c11322132c04c421f807e16820aec09b00560504064803f02ba1684279415d813600ac0a080c90325026e035802b00da2434075815d043e246409a8181024e1384279839312c20ebc062809a875f01ac036890d030204d40c9439380d601b4486818101d604d409384e109e603440c94367811206ac2574323808a02660628098843f01ac10f8963064615440358baa864701ac10f896307c206ba10fc2d100d60d9c4f0895482bb05740d7c2d113c201220aec15d00d601b4486802b035e246409a821f06460eac1c9842f08621a021c9c69f085a1a12191c5d5085a173210fc06b071a258a0d7c06b00da24341ef83e112ca0dbc4b1415d82ba0a0c03581af12c60dac5d341af87262e8433d415d85a20dac0358645075e258a015c2d1017602bc015834d148a276c024c06b151a05744aa402b93b629140d7806b005601244aa891907c205761728960809301ac16a891707c22a32015ca7713b62914015806b02ba255403582e512c2012404dc31311d5012603582e512c2060c0628049017201ac03080290612080c4af893b0646087c04d820b041a250c0f8892482bb29144ed806b02ba0b5447c415d94ee06bc01583c505a2009c00d815d0236102c13e83b308de19fc547c06f092e106a546c2db1765242e036806b05aa242a53bc9db148a01bc035892b05aa24a24edc2eb13b5292e09d8b2094930f845cf49db85c629144ed82f11515276e16880bb015e0d3452282e3035e276c0ae806d142a009c00d83e1146a))) (q (q (ReplayFast.packedGroup 6 0xa0405a802d16160a3c4de89ad027616e21e1c40908162854506813d15010c5e24980b5016e115c332809301220c5c52c8a57086e199a18bc3170812101c526431794e2102c52740c591c60314470820911c90316105820d1241011e02380c503ee020c046809103ea0c5a1d6c0b5051d0c5e4e08608860b11cc1d6414f92e610044be410f8126023c4af40c58126023c0878471029e0f04062414f821e02b400e828309aa09f404085ad012611c404783c3092600b45098a770cea19a4046808f02ea107c2f8410f894202b400e816501020be417b8093011a0c5a023c0471732053c205868b016a0a5c087414f816a00bc0f18297124d043e05a80b70122115c0878939086e254a087c0931295011e0238083816a0a5a023cb99008e053c04140c5816e0f5424a83d881071014049894b018a24240418950818b024c04684930062007406289e109420af41ed8316818b024c05b808f1665020e1548321060a043a023c6a9080a2e642458093011a020c048808f09aa18fc473894b122624e419080470c320a141268133099a070412d8b3b0b4216440628219158513360238ac91245011e049894b05520c840488939011a239c12c827b029e176c4848123059e151c2a684f915c2130c49381e703d6248c266804703520722471c8e3123e083c49b4b99816a0a5c4a44a15942a0a72328c65105391c3e210870e971f292c3ed84250fbd2e260cd83e697070c7c26f490b87de242a5c0c39d0dde10ac3754b79873a1c0a5bbcb0b0066078a379c39d0de50a3612781fb05192c9619b8b249633018c03280691219090e1218b188acb12242b24b7181ee03e41de4b59812208c40714b1f892e0ff44ed8038895f0ca42574b1b818601da54ac231040514be2978a9e94c314ac2b1827308d60de252cca9514b2101c5304a958816102454a457d83560ca42be4ac98d0e18240e2861880eb010403a4abb89da05aa47ac0f1024d090e58d82428cf7102c199447b8cf611ec47a47798d86048c3bc4a8381f604b253bc0510235284e06d81a289c310244e785070a7210d21a9cb55059209d600880170b0d03ae032806704e90066270801906a603aa4fcc0f5025927de0868b7893db0d4448b83ff1175074e02f81d28d7301fc5ac41bd837a129a2b5c6b914ed0f2e1e5816b09da15aa4dfc48b0b210e4e10d8392936f122c55d8aca9357034c19d491d80c62c7a488c091045a02fa33ec32105520b1a33dc141027626aa328c6510a7919ce06580768cdb10fc56446518a620a26127828888a302ec05c845086eb0d441ba462f8b1614a413a461f82d22c32308c2c3058a2ba21b7c06f00da284c4fc840f141901365d0867b009a1844339404d809a19445d0867b00da2a3c237841d078a0e2c4db404d80de18bc3398419087e01341b58ba10cf602ec33e83d712ca0dbc1b88a830c3e26fa317cba10c2219ea30fc04d04fe048c2e54611884219b2026cb71009a0e2c5d0867b090612742c985610622102c339806f083210fc4b2867c8ad3010426f43cd863a137a026cba10cf601b41e68a1d06d601321e6cba10cf60dac02683cd04f618441268ba1172219ea1e6c02b16e22e8433d848300da01ac2e5839712222ddc4f688ff0192187c13c82670c5e27dc552818d034e01042c98077154e158425f8aed0ad20d4402283770cfe0c9c1e6461f80da01ac5d0867b0b960e5c5bb891d09061844569824f0c3d2dde03680af03460a8c5084b7196e22e8433d848306d609ec308824d04ea12ec2ce804d09392dc6036806f174219ec1b585cb072e0ec44ff4b6796e201da5afc25104e12b260378418936f01bc20c843f009219f247bc17f1591162609b88f6801b0194006457d881e162402244d38276134c16e81b70afa005400289b696b30e9418040e381c60352592c22b16492d5e238847302052d1e0fd8b3c88f7050409a89068827104c23d4b21878a0f9a549c17d02f204445494af583f60a2a108c1fb04212bbe1e78b648aef15dc21d4aa984120a6a2d7c4970b5d2a4e0478038947f133453349c1899a299c4cd820f147d0ab604982ac883711c420d49b582da2a4a102c225040906ce0d98206855b0ab401c48ff923a270447f813b136903ae0758126923b2474488814113d9247609a81371239147e554875884b7147c12d4add86a2162a548ca910f252b462458b5e95870dcc5c0459191f616445af4ab988fe2e3c5674a9783f62a5a55bca73148608245364aa98f3607ec3f74a9191b607ec4114a19822200e212ac25504ae00e24b2c47f12c9012623f80488df3019c50c417b95221be20b8c17102f50ebe03483ae953314ac2d54a978ca62c3a549c35d07792a461c7839d0db90e361c6839b07222162546c7170722224237cc83707221b9a35cc38f073a1ae21c6c6f1071a1be253bc77907221b0a52ecb0b0709292e210842b0fcd292618a817a948f1fcc21687ba948b0fc421c4a3b8846234a51ac39f05f528961cf8b88942f122c221823f127528565cb84a48b3f167c33f49e18926277e1d384a086930e9c5c4434186920d0405f495b892e11ec0d7c3fb035d0ff61fe895a93bb12240918565959615941bb49db87f6106a4dfc295046e08cc20c49a3849a122c274499580fe0bfa4c9c1d104d1245e24289169203110c480423b847615b6055856d0795) (ReplayFast.packedGroup 6 0x344c180d105b2135c2a3898482af04cc0ae896d02b2082a06ac22b01a9023e04482090a21003628c897f011e2624203832900d60cbc06f801d017e085c0b0898507b6014c4b885470472033c0ab82d512fa0f5c183836b06fa26044b682a9001a0b3a047c06b065e037c00e80bf042e05844c283db00a625c42a3897f046a08c44ba897707ae102c261836b06fa023c4b64161865e25fc16f81f702ae0f544bd415792fe2624203897900d6037c00e80bf042e055c48881e903c225dc4b982090edd055e4bf8989080e0ca4029897112f2033c4ba841906a61bb40c0815712d9034606680d102c10886205897483e72dec4bb41ed819e032c0b0c97100a6237a0afc34d12f902661b982cc80eb0b8c05480a3042e01bc00e82a902be101454e81e3013225dc0198973043201044bc8077097e1514163836b026225b41b98075155e261a0afc0a30bda01040c8414f92fa0a9c21a40db83da08344bc405383de25fc4ba840b029e2614556897d05aa0a9c17c8987064e0b242a68ae1098625dc02981f503ee25cc06d8978829f014c0a78983003a01ac0718151846e25ea029c05302be2ab44c28aab1306053e0a8897e80a725d44c4897d0676014c4c282e903ea0882029c989067625f44ba840902c2014c4b9814f0442273c16882e50a0e260c29c83e1086612641db405380a62ac44c181f312fd0cee22d8518844325cc0a784e081b708c404880db00d62d644c1833b017d037622e80d3042e08cc117897512ee0eb44b984c31566132203ac0e513060e1c4bf80e112e2037446f813b0302022403180e51306030416e84d306e601d44c384bf0a8608844bd8af91311090e573897a82ab086410485a3048504ae0c48187030625b44b789710256055446f4505828a01ea0c8c1e712e5023e03584ff0a06141427c81b7024e00140788b7312f6023c0fa8b7512e602fc4bb8229032225e22bec1f512e50c9600a8017024e138c0ee4195864a06542b7c1ab1301004e2a5854d036e2b84093801303b90e1e18e897e85f301ac06d8aad07ba25f417c897f13060a9c18e82d3003a07cc19b80bf042e08c411a897715b625d217cc2f9070d151e0c0817f12da25bc0ac837d15050cee0d3821b063a034c19b8335130e2604045833b12e2060c2058afe88cf25b40ac89848677022c18e8069099a0cec5808b030312061c4b6812b12dd0cee154840b05910556266806912f2034c0208077097e15140aa897504360f644c48337066a261c4c08b7f0cfa06240c3836b12da2dac4b74155899a25e4069804100ee131c2aa84bf0a8a0cec202831713120cdc19a8987130219f41b9836d12da26140aa8b7686770c64069831b13020cd419d898883e705444c28aad12fa0a9c4c4820d08b225e40f9843482a3007406d806b02a20aa44c084670a8e0cd42b7840b12ea08d405f456f81b61334035831d059a0db44c38aaf12f505460a884679312083428c415181b6133418e854705920b1c205836b06e20db44ba896d130e08d40a8833708cd151e5808553099a0c7426a851983ee25e226ac0d308be0cf2266c2dd05b20b4c46f8985155a25f2264c209048910d6203897d029e0b545b6856f08690e8e04483a288fb2da44bb43ad87b20eb222bc40f06522c0428082c9002e01120b2c16513090f66069822305ba12ba1eac06b01be007455741ab860e25f20d2c409034a02245788976834b086c2c381a503560f0e1008976875b07d446f400f8006003c4dd420d880e0b6c18e820d05922c041d6420d85b60c7410683ad8aa626aa106c0170012117410e80d3041a091420382db160a140403b81dd11be25d40f48973041206744bb420d85b60c741068518862f25e410e80d305ba12bc4ba81e712f20b7418e80d312e6010403b84c7041b15544d5420b85be26120fec15702b6237c1708984835306a44b881c995b225ea0d4c17f12de25ec04d81a912ea08cc58e41a996d62bc44bb897f0136055c46f815b130a0b841b5813303522c244c441a98afa13240048b4c832b103c1538329059d06460d48209039207f45ad8288827f04fc0a18145134905d60648190815b02b41068209131d02b64c5820b13e5025e355810d0e39023618e82d90679011e1a889dc806f008401b82bc805f071454b401d808e00740178b8b0b7a17da017c0470cf210ac3384025847e14ba00ec025008e0234047801d02ea16f4046808f003a05d42fb4025804a011c331842b0cd10096056802509aa067a012c0470bde066c2f283c51662062c01286430c56177c3308123170d00964928631085618e200ec025011a00c4016801d005e045c549811a8107083410589c4808f025c023827d0d0e107c3514047812e011c13e8692808f025c13e8405008e023404886290c12020c34d81fb133600f40618093012229ac2f68a68821f11cc23b8414812f011c08781950c7e02d414786a3062e04cc30c83ad012e08fc3044097811a02445338b3b133a2e5404b43ad816a02b41244195862e011c08781950bf50c5e023810f09aa0a12087c283011a00b400e808f07aa043c08d8174821f135405a80ad005a00bc0d18495025a0eb41ec84a108fa124c08781e3062e0074016811b0b9202d405b8457012602444d8869d0d160f0c31a43d9815a068c28983a70bfd0f5626a80ad033e178c00e802d022a)) (q (ReplayFast.packedGroup 6 0x1402989750436003446f81ed05ba0c7433d4053800a08e400688df00a608d44c4808b13060c5c4bf408b80a608b44bb8235131200140f6800d11be116c0f3897303fe022c21b851513022c1418382c680a701bc047898315ee26044bf808f130601bc0298987065e007405f4053811e260c037800503da003446f801d017e0cc44c48407043a014c2c2408f80de001400e80bf019225fc106808f03c503264bf84050632003446f82f1000a08344c4833513020c6c580855309a9022e10c84c880a706a40c4896c800b25e411b8005081625fa002c00512f602e45754005846e014c4c4801d001a237c1118005017e022c4bf832900250016111800d11be0c64002897f00270b8c1994005801a237c009800480a7007400688df00a608ac4c180bf01a20cd44bf89810636153457085ed008225cc0f28975098607ca052c21d1605003628c80a51306037c00e806b001a26241988151017d00364bf80a51306116c0fa8973029e2aac17a81ef00190296174897f04360c7416d840b09aa154c5808501167d028e18e82d30a1102860c18970811f08e44c48337130e01a40688319036206e44b989770432028422f808e814302f4095409992f602c40f3897301822a740aa897680f31014183815e802703244b88153005a2c2a002c97f019225c44b680dd000a0dc40b18984800b036c4b6801d03da25e4068898300e2022c4bf82e3014a02840518005130e2ca4037897508160c9400982c8800b036c4b68071011625fc17180a5000a035404c806f04410016171854b0a9e06dc263815d000a01e206ec0db12da0074068898300e2022c4bf82e3019225c406080dd168a068c289898707020dcc2e383430dd103760f6897901920a944b840db819225c40f6897901a2260c0998a21054a144a045c8df03da25e406889830456089c112898912ea25dc20484c30a0e153c4bf808b05520a9c2b740d5818203444c1801d03da25e406a8989017e25fc196808b05522602045c2e316d9014e07280d4808b05440ab402d805a009c4bf804512de014c194832706420c744c489871302260c0b381510681014e022896f01f625b40ac80e9004e00b40b2898701b60374071898903d20cdc05f80531306035c59680df12e225e446f813b05e5014e06e8165130e082406d808b12ea25fc07d896d02b2014c4b881810205014e4bf808b12ea1334016802701c626240b28987164a25e402988df08160e4a071c0dd02ca261c013804512de03fc4bc8b2d130625fc0458975081e082406d80fb12da0564071818112e2014c10b40ff92fe022c4ba840f02ca261c06e820901b603ec4b68159004e00b4071818112e2014c25a88df07b2260a06ec0db011625d44bf81511312103c4bd8229045e25e44bb80dd0986260c283854f0329036e0b2898701b603440f6898305be25e206dc0fb12da0494045897512f625fc205808b12ea056401983a30785022e0d2804512de040407f80330416022c06d88df12fe07ac18b420b931202340f140db81b625fa045c165130e0824022896f12fe03ec4b6806502b2009c0168983096a0cbc4b880bf0302037c46f813b01160dac1b8898507b60f4c1dc84d11301022e4bf80fb12da05640748549075e022c16b856e8413009c01680c101a202fc197898282cb05944ba80fb12da06244bf837302b207ac4bc81ed03de079c10488df12e6010403b84c705b224742a78405176108260f782e311bd05960b2824312f107a60198089040625da0bfc40f01c505960f680fb12da06244bf837302b2040e20580e396aa09d4167404592f60a5c10480e312ea03ec4b6818512fe05642078329008a0be44bd4045808a07b44bc8aeb12f501164bf832901c625d420780fb12da0614043806502b2135c26c8ae10a9e040c4bc817f008a237c00b8007059e048c296410381f625b4071897512fe0ca40c28159010e019426b8ae1081e07c44e7897281c700cc071810303da25e411381e28207038c0b280fb12da0614043897f02b2040c4c481ef11be101c259410381c600cc081416592fe00cc1948989020708d40f140e382d203ec0818247130605a44bd8233041603ec4b6818512fe03a4013802d0662038c05f897102ca037c25f88df09ba04ec0f4424783d625e40b4897b0466082c07d896d030a021c4bf806502b20c7426b851708be091a105c0fb0416040e5ab810f082a11d4081400f801e133a17cc229045e25e44bb81ed07450ba60f7897485bf009c0168b4112f50b660ac8a9d12ee022448e42c796a225f211bc1eb12e903ee0ab80fb041305444c440fb82ae03ec4bc822912f503ee0ab80fb12ea0696119897a82ff07b42078ba90af903ee10480fb12f607b40d240fb82ae02c407d896f02b2009c01680a1030e05fc4c3897112f62abc02982331312237c4ba897f05c612ba10bc4cd095e237a105c027005a030406880bf0662260a104c32912fd07a60ae8127130e0dac1b883d7130a0f741ed81eb01cd05964c180d701be25c446f813b02c30b8c03d4159842e055e14b897a811b10442094015843625e44bd821715d500364ba81a712fe0114281850715c206dc2a78015001a261c1b6837308cd0036099800d13060594068897512fe069c02285070aaa116404640158652088c207813300ce014c4b882cf059a004400a8157130e) (ReplayFast.packedGroup 6 0xa6a05dc0c3017201bc20c80bb08a503861c7839d0b8d030e0a2868f00d600ac0af8695017202ec22a815d0ba201bc03682950be62a2452a8a111502253c223813b01c2030c51981731341057e0ae85d1073a0e44348804d092a195a0a2c40502ba040405d80b908aa05142e686890d020a5406d816106dd05160a2815f04fa02e414a840501761154080841f0d4a184c243824d014210240b741458172101405d845500de01b4035816b02c205d413b8145081624120b5c15d083e17520b0c13d027605820afc16b0d0a1a7c202815e827301b4035813f120604e4478417580de01b44ff840b143905be2058a8482d71084212868082cf2aa454f416180de01ac4b5893082bb00ac0ae8161050619320b2c51d0b160d8c560416180560574325842b0c8d057e215841f0d21057602683a900d62cda0acc3a700990406320804d020218dc0ac863b08fe12742c98aa7084a18cc33684a482b318b405d80b900de27841d3863308aa111454d840b14c904061c5862d00d60d14080415785fa0ad41b44155914e07ec4054153903e10b440141518712231443a88d8829f0d740a7405380a60d5c322414f86b600e2098c31502f9030e06184ae81830d7408b40838106000a058c0c101610286050829c82570f8c1f583c50255049e2428251171a097428d851d0a4e2bcc29e8945161a0a7414d821b11ee03c409e80cf024e0354272842515f904ae0c58924820704f44774101860218b207fc18b164103ee3dc8a4681f3165c56740f586fa2d245b240d5961a0a1c06a84e3098503a623b847308f206ec0ce8a95082d014e24b805281cf061c0b5403b892e00ea072c03d1635038e24b89da81c301c42c440cb819617b2056c0ad071903560c288f481a305a41e040478faa03543f78047092a1f0a023c0e10fe2038c06a87ef01a20f14250838b0756011c36640e38f6e03543f787ed0926109c3f240e181aa1fbc3f689e10fca107c3ee40df84a22e4a06ec33708a5035e082817681a31fb406b80dd074e1edc06887ec81bb03743d48b890e4903763f887ed16c203543f784a109261f9406dc4450b3d035606a87ec81af1fbc06ac42b0fb9034621687dc81930de40a584eb0acd030606088d308922362060c443088a2342058c8d711ba110446d40ad87320e741c786e88153017415e4033806602b44c640a7870a03d452e40a583aa2ad2050cac704e10266128858a812b17ac2c04093885a10ac440408f8302064a011c05d00460af2019c095015a27c41078a02804300840198116811702c40cf407b822604440d7407980ba0ac203ac44304c101ce07c86ac80c710ec5a9828680a70e941c24005800a0b9c029842f085222f2029c2e711920b9c51d4045874a2652021c8fb158a19fa01dc3fb082900b6049806f046a23ca00bc16907820c0c47c4015820a2e32009c25102460e5c55c4011831e0634195823a801b0fc448b4009849a27dc2ca8aa4800f033c052400583ae12f410f887c800725ec003897503d6001c4ba801112da003446f81c912e204ec00180a9000a03044bc80e7043a08644c4897712fe2a7403a840513022d3c0d54007802a000e001897f06520112001c97b002225b400280b1001a237c001813b15ca25c2001c01112da004c0048005002600444b6818512de25ec0018975000e005c4bc80c10162003446f802d007625dc0aa8190807705bc0cc8b68802725ec0018975000e005c4bc80050182003446f80630a5a00ec0218041002625f2003c08912ee06e4100400392f6003446f801112da000c09d8971054601e2001c97b002225b400688df00f60a6400184c5054613d44b8818102e9000e00280c1001a237c03980530006001a03dc97b00f30a4c0024053800a00444b6818112e2035c060800d11be01ec266897e800f014c4bc801112da0014060800d11be018c2a18b030a5a1be425f8501000e01ec0ee82c112fd014e4bd82a1002e022423e4017802225b400280e112e2060407289830182003446f80630a8612fc03d82dd12fd004e4b981b1000a02c4057800d11be00b40f18405055a26042c2897e8023004411b897f002e1514002801101ca260c009836b001a237c16e831d0b4d005e0088237097e001400880e112e203944c1801306d6030400688df002e26141be897f130e0c740c1801500f1005e1778504802325fc4bc805312ea086c009836b011612fc2a28aed0022102c0ee80170595004604584bf12f2014c4ba821b00260dac00688df05c22614205837d0022261a045c00d11be0014060802d161604cc0fe807a80f30014060810280a700b4595897f02660014060800d11be014c25f816080a7004c099897906d6001400688df005a15142b881fd01ce19f44c08079013100461938545000a030400688df00c60b3416782dd0022035c0508542802700b40984005800a25fa004c18112e100160168005014e023c004836b0261001602989750816003446f8005043607b40094009811e01b4045832100122602045c00500a625d410d81ed020500260458983001a237c57b800905ae06aa004c00500a625d410d800d11be07b425789890462102c4bb84c30a0e2bb42a784bf05960024339408f811e01160228988811f003446f800500a625d44b6808b1306086c0f684af065205fc170836b06e626144f189868117)))) (q (q (ReplayFast.packedGroup 6 0x1ae0048b1e80c3002412a404d80120cfa024c009017d00e60048038805714a45c940298856217a013c3f110f1006e3ff842b1001003e00481131431002600782810036003c0ae8027001209e408d4009805200ac09880088053003c15280288057003c01482a5003605740138279023600ac03582fd001200f6189817c8013003c13c803d02ba1714014800f001201341528a24807b00a4007801b004e057408a800900da01ac2ad804900c20a9401e4049809a0e7c2a840098bf205740248485001203842df824d0ab62b4a004c5f9009217a400485e080c3003c036806b054a23fa014c04d00560d14015804900de01ac01482fd03a607e2024c279001d00ae359800f005609fc13c85c50c1e0e74242810d15aa186a020c10d15a900f609f81030271003e0ae800f0b82057400780410b7e00f42e3835100c202ec1c580490ba2120424e8595049e162c1f985d28083003c0ae803d0b8e0d44020806101760e2c08080490ba2120424e859d0a82164c29385950a6200ac05c806b04b217041478b5f01322c3414e840d01da2522020c00f02ba00f42e3806101760e2c02485d1090212742ca85590932030c035835102de0ec201ec15d001e030c05d839f0b95003e06180bb009a0e7c02480770cae00f4020800f027602e4035828f0816252203bc123001d016e57684bf0ce5010603080bb07162794080403d809a003c03080c3009202ec0ae806f073e00f428983db008204ec51480af14590106037806b125624cc1b98657084a196a01ec06b00de003c01e813b017624bc080818f0082016c037806b009224b42288935125600ac19c8553160201dc051830d125101de037806b080e24aa02dc06f00d624ac01583390aa62c04091867c807b02ec007804102be0574015806f004e01dc05780c9026e00f451589b900b615a4513403d80de0f7453189c902e600f44cc40c980de01ac48a83dd126502be05d800f01860e7c030804907160dcc32b8481093a164c2938b5f0c3901de037806b14b624ac5148137138e05cc4cb803d807a137a020c06f00d6010403b831d063e24ac52f813b07ba28a203bc06f00d624bc52d813b064e28ac1ee8a6280830574037851307b6010409d8a29064e28b2020c06f00d624cc193892a801f02ec037806d001e27ec0268041064e0c7450083db13f90106037806d00d6003c482802b020203240c7815d004e030c0268141134e016c4f7804100ee131c2aa8061015e0d144fe84250679032603080bb071602bc240849d0b3612e4037806d00d6003c48289fb02ba00ac4f381470a2600fc1e689fc815f01240078061018602ec1c5804d073e195c51b85930a4e09ba007c0610186012405d838b0192003c026839f0cae28dc24183510b261584188832706ed003e02680c9015e003c024810100c2030c05d838b00560e7c32b8a370906164c2b0831107260a7a007c10100c2030c02480bb071600ac0c7818d009a003c1cf821b0cae12dc51b40af81920184061804901760e2c036806b121a02bc026839f0cae28dc24183510b2615841bb8327019902be03080c3009202ec1c5815d015e01b4035814b120613ac0d1859d073e28dc32b40cd80da01ac48680c90056040405c80af031e06341a9821b0492241a064c06d00d60324205890c81930404064818f02ba01b40138141019a010420589af00b627d2066c02b00ee130427c806102ba01b4013801b0842102c4d7811b04b2016c4fa81a70399032603080bb0716120424e859b0972057401580af00da051c0a5803f081627ac0ba81a280c3057405d8049018605645c285d7020202bc037806b02ae042c083816100c2068c06481371232102c48a40c980de01b40a24061820202ec061804902b22e140ae85d702ae042c0838161091e16d4015806f00da01ac030839f0cba0d4409180c913f6279c48282c30a2627f40668b6707ea094c31740c9817601240618159170a05742eb8157073e197409183510202042c0838161091e0e2c015806d02d627ac06481758a260f7450d8b83143d05ae05d80490186102c0ac41618b6a01bc036806b00c2050409a818f031a2434482804d03b2076c1cf86110cb905660ac869082af030c05d8159018601341a2804d02ae155c553869f14721a9a0abc0c301760e7c32e8351071601ac0ab415f818602ec0af80c3017605840ac85f882c305742db85e9009217cc057819f00de01b4552859302ea05ac0b041758bd205742db8aa50b2a156405d849907620d44061838b00d605be1b482b5068a0bf20b5c15d0b6e04040c6818f06a212342d9806f00da01ac030810b020e050409a890d120a0b1416181ad03b62ba20b0c123028b279c20589ea818702ec01580490c92030c13e864d07162a842c98aa70c9628e432740c397420512024c06f0092106421f80c30d6609f42c7802b020205742e2864f049a122c33f85a90b56167c28e852b162209ca061c06f0092106421f80bb02ba030c0ac85d70cba1a9c33f85ab0a562e4c1288624828b057414240c382be02ea024c0c301760e2c015806f083210fc0a28a8f08de0f14024864f02bf0e7c026414580de106421f89650cbd030e0378419087e02ec1c58101146e16742a085930ac2149c241840502ba00ac05c806d00d625942ee829502462e4c484826f141a11ac1bb83270726) (q (ReplayFast.packedGroup 6 0x2f405940ed94fa253c16b8a8081c328bc22f8a3081ab233422188c4807701cc03584970023004401d404d85720132068c0070e7d02be3c5842d0f2102960a9881480df0e6c17640398b5e01bc01c409d824600ca03fc3b3057d00d602e80a9006a045a03ec12504e501e65888ad080ab11cc083401981e60062029c49114c1012e0c383ca809311c4436404588360aca020c07913260ac200ec77d112a07ec403401395322d8a008c1e1001b037404e4007800e109421580ed0026003402488a4801b004c0068041090a001c212842b01da0e3c008805500fe09fc02288890f7e20c4052888a8023035400e801101a1004e00680070856004c24287d10cd619bc45388bb0b4a127402583630212165448b853107f20fdc25584f70396202c0aa8b3c8027014c009405581da1214003842508562e3c191807f04fe210405288c080270034003842b002601f43834013800e10ac07c804700261f8a00ecb8f01f21c12006c007085603b400e800d00aa0126024811a80ab0034003842b114e004c456400d803a015413d80070856035424b80af001a03461ce86fa815f0e743574055803a09ec003842b04f2015442180af118d0156215805500fb004c38640558856121424e85930a4e2a9c5b180ed113201544458069873e052a02ac0df102d00760038425085600741ce8054803b0074003405584f61c1200ec323084a10ac460801388862592003c00701da00740a280130093011408f401381da001c00e8013028a121424e8593008a22c445487d7110e0fc4126890e803b014c003401384f6001e003801d000e1c0c0038b79154216542bf810104f222c433b883d1172004c407401d81ee1c0a003c049000e007402a8497001a1bfa00ec069003a03b40248007073e03e40948345092e28d447483fd05721f34068803880d3012400380690e22015438c8103087e19fc2d486c10a6228f436b4069803a03b40248007073e09e41a28069092e03841fe81f5021501a61ce8aa10b2a15fc080807d00d21084467868d11aa004c40c4069918622f4465844912c9004624b800d879e0452003c147000e004438887090dee00343674011800e051c55080f90b261f1429380df0f31001e0a38485000e1c4438486f707e20d44550859501321b5a003c1471542164c5538279090a16742a085950afe04040038777112620d432c829d05362b5c00884a4800f2a842ca857f020216742a085930ac2149c55380ed05a20d44091837906ee037c193806910421fec14d84a513ca0f241378457000d040634b843d0d0503de07c87d681a305b4577407d908a108442440558e1e1c22024c48500aa12742ca8531009101561ce86b080a703b41d48345157d01263a3871f147a1caa020c041009210ac39140498e4e0106020813f084a10ac3a0404181ee10ac068855f0b4a03dc21580d10abe014c09d80ed003a0e2c24d80d505f6038424b82b900aa01f41fe803906b20dfc1e283d10092078420c843f158201044ae851a81a3014c09d80d101d902961268443020219fc02182390b5607040fc852b014903de09d80ed090a04e407b414b86aa0f3c1bf41398d7204e4242849d0b2a1d1c3a18735049a0fc456e4147871e0e7437b414591521084457413f8e8a10843a1413b81da0d14029c0530e7904e61c787348253292c3ef4045892e011207bc0f70d61014e215873a808b007402283fd05720aec01c812900a5049e23884751281032e02580ca823f2a8c215888482370e74380411586aa26d404e410b84f6041c134811300e6029a083c47904ae2972081c49707fa10640f3801d0076043c007826882030a6c5cb8b6281f7146c2938ab481db126400a842f073203b2006c351001903e624280f7849a26a2076c499002a10c40a8878910262a8455e8a3c81cf126400a40b381660922070c39f060103561c786f281a30ea455f40cd96c20a7202fc05f12ad032628a824480831f8c3868041102d030e59c8b0e809b013417e40af959e16742a0896508b60a6a049c3c516e101be1ab806e80eb03dc08b4013873a004c26d896501f2060c195844b031e15b2020c39d008100a60fd8346803707ec03a4015802a21f44018881091621c40668860802b032400d80af0126005401480fb162a10ac061838b17020e3c2f3819710ae2bbc1e78a2302d22e245ae8afb10560c2c0be81c5020a049a061c25108fe12745698ab90b2a164c08685310a4e27b406a8944805300a400ac0af0036024c43787b3084a21ac42e80c307162e041c7886510a2065c1aa83cf1446125c1f283830616047c00a817c818721bc4b2844302a102be05780c3110221c443e8803091603360688537019903462d88b6310f503362458b0d02d221a4577885910f60d445b183f1013216a2064c5790e5d030e00d80c304f62e02061c093000a122c1288405093a2e4426d85950b2614c42938b0d050e09c407884c309fe13b407340af815e09ec5c08860815f024c00d80af10c20dac56784db12ca1654195853104a22ae4586858301e20f2a049c873012621fa057c27b015a006c1288861015e10ac42e40bf88be2a1a05dc1bb040d02e618183c0815f21f442b88770ddd028e059819e8037006c401407b869e0c0c06840098012053a029c00900a501ce004807280ef00240d7406f8012256a036c00900f5) (ReplayFast.packedGroup 6 0x332022c86f1002010401c825110fe122c1d586ef17260d4429480270b1501061d0885f14460f3c18483e2807f122c1388a99159500ee0fd8577159900e6428803910a6107c42b403990aa00143d8840510b621441f88857088600e40e3824d0916258c00983470b52130c28e857f0b1613fc5608a45055603bc1b3403990b6001402187b08027122c0098270805727dc015403589fe06140788aba8007000c041820f139500c63f9841f0fd100b628e8531159a035c144401980ca0062010c0050369002619580088023116c108400f8106270a006c13d05390026078804a800b09f400280070162002446c88d311ba207c1f9848716fa16a42988099161a0d3c00b889e8013001413c827d000e02c402d805d001200343c688d103f623442458346801b107c40d4009947216c42a0841f0f1624f4423400584f2001c002827d04f6016c006829100ba0024014827904fa09ec168840504ce07d40f881e70366003c24581c1000e0ec41a28011087e12942d485ab069614ac17e82b50806281c2348b93111d00460f38418801f004401a4009801209e413e800d03ea017401d826303ce07440e782670382016c002827b00d600e420c835907da10fc5b7800f073e068c098803d05f9002613c827d00ba00ec006826303ce07c40fa81d1039e099c0e0805b000a09ec010802d000e00a4148803b076203dc3a583450b5214c439c800900620ef40b4810080630f74589803e805b09e413e800500b600340e081cf03a207d40f382630076017401081f104ce09ec003802905221cfc1a2801114e62a1c22f874a802315ac0bd8011047e01544e84021800e09f4035803908320d641f6843f00ae003e1bf82ff078a0ad425485730805003613c827d000a09ec01d8021008201140ef81ef03c2003400783b104d2095c23c8345021e0bf45b7802d01ba0eec0b88059009a0182007c03b001e0ec41a28b26801b09ec24b803104d211e412b800d021d00c613d8113022200c4007404584f209f402e804107160084003803b00b6001413d830504d202440828113022201b40fc806b00e20bdc014848b083210fc2ba84a5037e013c0078303008901760038793104623744278a910049013e2d485ab0afe139c522811f02910106002804103de013a02ac143127d013e17f830f0601010613c827b04fa0084003803b0522016c182826902260444035812d012207e4020856b02f6004411f829b14822944504854107fe09ac136835f08d9008613c827d000a09ec01081df03d607bc003829103aa00ec02d840501a21d343a580f7091616a42d5834b0afe14ac39c8345009e015417e82b505760024046874907e2110c503843913b229d454280cb12a501561258270809f001c3a6874b01ee16a42bf8739068a0bf402e874900ea030422180b9148900861828269004209e413e800504f601540fb804f083215d458b8007052201bc04e874b016a1c82037c00700af0e7c39f405584f202440fc402184f209f4003829104f6008413280e900aa0c140f580570ad605ec008823f06ca274202bcab70e41008613c827d000e00ec148800504f609a401081df03d607bc0ce807313f2015c0374073892e029c17f805d00e5015e2b5807f02f50086134827904fa001413d805703ee0082020c0f9142229cc55580bf01e500860278007052200840a6820700820274037856b00ff004411f807e80df2adc3bc8a1080af09a413c827d0522001420282d104f607e411c8057040a2c5c020806f00ff001c39f817b05361ce429e853b068a14c455388e9016e2b2c049811680df29544a789a114da039457184c280b7001c06a88c90f1623344238051932219fa020c5f5070210744758337024d00fe070803f01c2117c23d403f9366253201aca5513aa29cc4a78a6d007e016c2614011828e2a32002c27d000a09ec00881f503de00d41828268806b01440408b6f08310046037827b04fa0054187801100fe0102008c107006a01bc052827904fa0a4418780150c4209ec23c847304ae02a41d980ad00c2004407140ad80b205c41868a2281530154084407f892e01fa052c06f006a09ec13e827902260444054803700620ecc0568291014a0052037c27904fa0a440858014806700cc09b80c4806b001c083827b04fa09e407680350e6601bc1838291014a04941d940a5929e0b8c5404035806a09e4148827d04f6001c39980bd0766125c0148151014a02bc0fd873906aa03d408a80bb139900a608d871b091600a205ec27904fa09ec399829100de02f208ac0bb015e07ec08a40ed84f20a4413e800702161cca01ac27d000e09e413d81070e660a4401a80ed023a2bbc39c40ed876602b407640d581aa2322092ca230e7103ce0798716823f048c447411b8e261c5c221871a822b281409b8938820f09f400a8007020d042e085894705c629e2085c2eb05aa252205bc0070f26001c46d8a3d104502d611f8a3e8077001c05a80b70075042605680bc82031d243968af50e4102763738769013a20da014c7130db21c2c38d80290d85024620c8b6f020100ee2298090806300c401d409181220a4434d86090c521aa453786a2820f22dc21688aa820710242038a52808b0fec02241018456092207cca43080229f207bc74d0e96122c5b1874881e7048c44840bd950e253c16e8a808167))) (q (q (ReplayFast.packedGroup 6 0x1c03e403d800e00f2014c007005101c6003807081ef001c28f40f5800e1ce2079c007152103c6003860481df001c3fe40ed800e2132074c0070e95039e00387ac81cb001c3cd40e3800e212a070c00711b1037e003879081bb001c3b440d7800e1e3a06ac0070f25034e003884e81a3001c40e40cd800e1d7a065c007103d031e00387f6818b001c39640c3800e1d32060c0070eb102fe00388da817b001c394402d800e1cda004c0070e92001c004819b116500260038005008e1e3c02f81c5103a093c46d802d161e14a42d4851b15e609fc00480288177001c3c8878f08861e4a043c0070fee021c03a40b7877a006a015c0cf043a00aa02bc3c700ad00d601a84c280f72d0c5c9405f8f16233400287e1049a2324462805b1029008602f81f900f60082040c6bd01021b02048c83501220a0c36e80b7002a00143d0883104be07143b140b79062024400e89e1083e0292048c007106d01ce4f080a48023237441187f7119a1e4c46d83f1159a148428781c5002100ae19580848037006c141802b016e00143d1824d01221b7c05d882f13ee14a403940bb816e00ac00d8495107102de140801a8057001401580b70f9102e6128805a816f001400d802b0f9a107c3e5801d13c201b2043c443008d00ae01582830035011621380148057006c00e8087008a02440868969006602d403383a10056220a022c0450122021c00d81c5003a097c00a83a7016a23f204dc24d04b5011600e80910c06021c00d8495008a1dd2043c6bb0dfa021c37d4095819e026a00dc007003500262458acb00e62c34252800904e5006e44f801b112d01b621680148037024400287cf0efe01b4404889d012a006a05ac51b0a3a2a9c29e8acb01fe0a72058c2b7002902be00287e2815b033c0c1809281570b6c00a40a985ca005203ec823103e110c40e407389121632022c10d0057093412e851d0a7a0a74294853d0b522ad45c9807305362b2c33f8223019e0f1c0424015808a00140158047002a00ac3cf87bd120208fc3a8402b805601f43b98015105a0364022407d802a01f4022882908860fc43b0824d091623f4290851b0af62a9c258843909460d3c18183c50776209203ec04501b21dc41f8807c814f258c54c8ad0814b02a437a80a7106600143e089690a361474553853d014902a61418030814f0a04018c0070061029632a888d15960a7433f832b0536033c0c1821d013502760b388fa810b0214278409b810a15b200cc0850031026604280aa81270214288409191320244451842b114102464508091003a278420f889a812322842168862811b0dec07e408982b6026a026c46b0ac900f60268adf03360224082803c81132b7c0cd881f159a146c44f8af30c3e05e418583be8077122c27e4011802200ea043c02f00a9021600380850a162bcc046808701120a2c3134085811a181c048863d010a022410986a0811b02440028283011a18342fe860b0c2a021c04280890426142c579828a811b0264086808d0126180204cc085011216ec2e184ad0a6a143c1ef85ce81270214044810d042a023431140918502181c34c80050c2e024428d827f12d21762048c08715e60a34313408d96b612b2041c99f01a6031c476407f849a166456040558da6020c36b842d083e01fc02a86d48107001c36c4081885a01fe022807f0de210ac015407f85021b6c00280270056036435b407d92c6093424581650b5101ee15782bc80eb001c3f94073892201f201cc29d158e037a00ac281002900ae015882701ce0a04438402b803a1ffc00a825110e60114015849310d6018c11f876c8057125401c84a1000a0eac3d9802b0dd501c6361810d0eb101b60e28896804f1b3c03686cf003a009c363842d0d91009e4f086cb004e1b22036c06d0da101be0c583ea80db10ac364406b8456114a02bc48d058a0dd202ac9e1003900ce12680fb1581007600e8033000a1f5a019c055003a00cc458802f11510156407801d803a015c0198055003a1fe406c880a803b00cc035823f0a5e07ec00e806d116901ae128803300aa20fc02d806a80db00cc11f8005053614f429d857f154e01bc036804703f62d8c232806080df2034221891b16c612a41818489078a2d2c402406d853614f4298803301862cf40e281fb114d01ae02a883a80c7123c222893a80b707ec0304055800e016c140805480b7016c14088aa80c3110c14380630a6e11842d88b6280b70a0402d405d842217ac286405b8066204401788b280af00143ca4055800a1f6200bc24f090e11241f98b7d0b5214c42c58289069e005a019c75d000a1d4c3c287810f061e1c221877d0cfe16a42d587830a6215fc1f88a45161a01ec4d14031806600c2027c251147a14cc2958b9280671e34019851b15e61e344688b47103500ce47e88be806300143f4400f83de00140078031009e00cc3eb841f0fa1013e3e98033874e2cda018c005009e00c2013c41f0d9d003e027800500aa001400780270f6a107c3d94027885a109c3ed400f8fbe009c21684230fcd000e0198003001d01563dd8943009900c601887e0809f00145c7404d800e00143f9404b800e02c2022c02701ce21f2020c1fb0ca62b32013c8670e6221bc43f8801091609440208039050220ac022804b0dde132c1e28351004e06f2025c123172626dc29583c50a7e) (ReplayFast.packedGroup 6 0x3c3fa40098006007401d804b000204cc0058011025e01d4091879d005e094403d845f0012283a008c0030246007401d804b000204cc005800f80520f1409783e9001304cc01789e9141a050403489091556282a001c01d00761f1403687be8003007401d8003001e000402287ea8003007401d8003001e062c00880010012029401c87968023000c0c580450b3e0022007c7f50fce1f140008031024602fc5be400b801e002c00287990016003c00287570022001c3e24011809e011a007c005001e002c009807d0eaa1f8c11f801d00c60042009c41f003a004606080c30fd6021c1a2812a801f0014005806d015e01f43aa8a17008d003609180908017002c28d89688017002c1268527003a00ec5c9809080172b0428d851d0a4e14f4007800d1582146c0078391009600741af803b0016015a006c00d15a1003e560851d0a7a148c2ae851b0a4e093400e803b001e0da4231835101d60044449893d0ef50046560851d0a7a146c2938aa715a200cc565867f02420cac111829b012a0a72007c01d00762b0428d8aa70a4a09341b0800f016e03040588011002600cc245867f03aa11b421f800107da105c0524013803a00ec44540118a4612e428d8561024612441bc80150291003e00e8ac10a36149c12680b5017202cc5c9801d00760294005c90b11150006002800b00021114042400b800e0004002803d004e002c2228405087e1f1400e8123009200c40148053078a14fc14e818b07ce005c0078276801700040028445007a001c00e80c1004e1f140918391025e00bc508400188120004126844f00162ad400d85290a56147429f88fb00320a6a005c00107de093424382710a52162c1a8800a8003000422280a680170244003c03b00390006000824d088a002c55a80071025002e0ea802f0205001e294852b0a3a14c429f809c80031114053824d088a113c243800700ca0004005809f01d626fc29581cb0a7e13ec064829a800f1114126844d089e121c00384091569001e25d852b0b6214fc253829d015a0a6a001c0bd02c6000c04580a1052e031c0598007002217fc00f8aad014602ec1ee8083025e00844a0801300b201da009c00503a6004a010c0bd02c6000c5914013800a114c58c82030232270404b89d913ae274402889ad0656116410e8189005a024a008c0b3017a058c00180a1000e031c0088b07002602a40348a7e802729ec0558a78800700740178003017a0f841ee80b3000e004c0548034802700bc00980ab0069004e0178a7880070c54059801d000e02f40b1800500462924059801d000e00dc05e8aad0006067410182250041000e059801d000e02f45568163017604bc0c5800303d6013403584188007001401b81d3004600840ea8169000a00ac0018013053a14f429d851d154e25a4023875b12c61d5a009c06f00be01c402d824d002500ae017802700aa2704328806080330fbc01581c3038e033c00c81c5049a122c01f806701d601fc29483630b1500fe067802b030609340498099147213d42d485ab0326147429580788033060c126848b065619fc2d485ab0a3a162c2958ac115a204d400c84f3011d00ae1f7824d09161684565803f136e06f449281c3038a071c2d481db0302033c28e8ac11622006428a8b2e804b026c2d089bf00862cec0c18065005500460088024817b02cc05c408381660ff2012c02512b2020c5454009801202f2063c0091669028e00480a281170024045400793be001a062c349000d030e4f0800681830e9c00340bb8742001a05cc4a1000d02de24f80068167124c003409180120242053c0091089028600481a0811b0024370408980121b92043c0090f4d021600487aa80fb00243d2407580121eba039c0090dc501c6004874e80df00243b5406180121ad202fc0090ecd016e004876480af001c24a807280a3002414889d2809b0024059404180de036a01ec283000d00ee24a8006806b00d41f44017800e0a0c0448b13002d00d653f8069010629ec556894c805f0024148402580be01a44b04011817202a405589548013004400e4007803a0044026803d004a037c004802f000d009601e804d049a016c01a80d501e6009201ac051008208fc11e8241053a03c402b80090176029c0308013006a00ea02bc48b147211142d485ab00761474295856311ee25a45608ad1010a0d9402b84ee80b703b406980dd00b60022026c03d019603bc02680cc80a32404004404d81b2001a01ec00500790106245853b154e2d8c004403d80ea039c063808700a2030200dc24d0916028200bc08d016d004600b801115be0a0401e834500da001a008c3c5000a0a0400d8009000e004402680bb010e010403e404d8012259c25480f7076a16a200bc281002d00a602689b680370a0413f8029000a01c4086801a817f014c2d540bd800a1e9a00ac2d7002902e6178801481070b8c00a406985aa005202fc2eb0029012e1cd801480930e5400a403185820052016c2390105006e072800900ea02e406340178012031400e80f50036030c00b8031000e0fc412780e9085a0054034802d06a2122427485ab16c5006e00280bc8013002407180d701a2006c11f80e0803702fc245800901c6006c14d893b173614f429f843f078a14c42958b0d16be05a40ea83bd0092012a003c00700bd0046003801080fb)) (q (ReplayFast.packedGroup 2 0x1401380030012036400340098102030c1a280c100821afa003c6bd142e1c1a001c001000a009c38c870901121b040e2802480030014000810d001500060058365005e000400e80c10266000c003812f03162844091800d0f8e1f1406d80568007007406280018266002c00e803b0096000400181230012) (ReplayFast.packedGroup 1 0x1e801d0006000400280270012001c38680550d8a08fc0e2805d0e290026046841f00e6030c03640078002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16311 : (runProg 6 (evenMask 217) (s16311,get4 s16311 0) p16311).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h31 h42 h46 h52 h64 h79 h84 h92 h93 h99 h102 h106 h116 h118 h127
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u91 := (R u27 Z1341 27)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have u117 := (R u126 (R u118 (R u102 Z2806 102) 118) 126)
  have u120 := (R u126 (R u118 (R u102 Z2812 102) 118) 126)
  have u114 := (R u126 (R u118 (R u102 Z2815 102) 118) 126)
  have u86 := (R u126 (R u118 (R u102 Z2818 102) 118) 126)
  have good : Claims4 f s16311 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5529 u93 93) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1070 u86 86) u93 93),Z7224,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,(R u52 Z2576 52),(R (R Z4199 u86 86) u93 93)⟩,⟨⟨Z189,(R Z5707 u127 127),Z189,Z189⟩,⟨(R u92 (R u84 Z1438 84) 92),(R (R Z7778 u31 31) u99 99),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,(R u57 Z3020 57),(R (R Z4682 u114 114) u120 120)⟩,⟨⟨(R u65 Z431 65),Z6745,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R Z1869 u99 99) u116 116),Z3501,(R (R Z4883 u48 48) u114 114)⟩,⟨⟨(R u7 Z710 7),Z6895,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z2237 u99 99),Z3805,(R (R (R Z5292 u48 48) u86 86) u114 114)⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R Z5585 u93 93) u120 120) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1145 7),(R Z7277 u99 99),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u52 Z2668 52),(R (R Z4396 u48 48) u93 93)⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5836 u45 45) u120 120) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u92 Z1637 92),(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z4723 u120 120)⟩,⟨⟨(R u27 Z499 27),Z6795,(R u27 Z499 27),(R u27 Z499 27)⟩,(R u7 Z1990 7),Z3568,(R (R Z4935 u14 14) u86 86)⟩,⟨⟨(R Z807 u79 79),(R Z7005 u31 31),(R Z807 u79 79),(R Z807 u79 79)⟩,Z2274,Z3868,Z5343⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5638 u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1202,(R Z7513 u31 31),Z1202,Z1202⟩,Z2826,(R Z4466 u127 127)⟩,⟨⟨Z334,(R (R Z5856 u114 114) u127 127),Z334,Z334⟩,Z1773,Z3352,(R (R Z4781 u86 86) u120 120)⟩,⟨⟨Z557,Z6831,Z557,Z557⟩,(R u102 Z2058 102),Z3619,(R (R Z5042 u14 14) u114 114)⟩,⟨⟨Z864,Z7078,Z864,Z864⟩,(R (R Z2346 u110 110) u125 125),(R Z3994 u93 93),Z5385⟩⟩,⟨⟨⟨Z88,(R Z5685 u45 45),Z88,Z88⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z7622,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R u57 Z2939 57),(R Z4620 u127 127)⟩,⟨⟨(R u71 Z368 71),Z6717,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1827,Z3425,(R Z4832 u114 114)⟩,⟨⟨Z590,(R Z6864 u99 99),Z590,Z590⟩,(R u46 (R u42 Z2141 42) 46),Z3716,(R Z5235 u86 86)⟩,⟨⟨(R u84 Z950 84),(R Z7155 u99 99),(R u84 Z950 84),(R u84 Z950 84)⟩,Z2498,(R Z4058 u14 14),(R Z5406 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5564 u45 45) u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1077,(R Z7239 u31 31),Z1077,Z1077⟩,(R u52 Z2620 52),(R Z4248 u86 86)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5803 u114 114) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z7793 u31 31),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,(R u57 Z3030 57),(R (R Z4690 u114 114) u127 127)⟩,⟨⟨(R u42 Z450 42),(R Z6755 u31 31),(R u42 Z450 42),(R u42 Z450 42)⟩,(R u118 (R u102 Z1953 102) 118),Z3519,(R (R Z4891 u114 114) u120 120)⟩,⟨⟨(R u7 Z723 7),Z6900,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z2241 u99 99),Z3833,(R (R (R Z5300 u86 86) u114 114) u120 120)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5594 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1163 71),(R Z7416 u99 99),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u52 Z2674 52),(R Z4416 u93 93)⟩,⟨⟨(R u7 Z316 7),(R (R (R Z5840 u48 48) u114 114) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u1 Z1672 1),(R (R (R Z3235 u31 31) u61 61) u64 64),(R Z4732 u127 127)⟩,⟨⟨Z523,Z6810,Z523,Z523⟩,(R u7 Z1996 7),Z3574,(R Z4950 u14 14)⟩,⟨⟨(R u1 Z817 1),Z7041,(R u1 Z817 1),(R u1 Z817 1)⟩,Z2286,Z3882,(R Z5348 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5644 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1232 u86 86) u120 120),(R Z7547 u99 99),(R (R Z1232 u86 86) u120 120),(R (R Z1232 u86 86) u120 120)⟩,Z2836,Z4494⟩,⟨⟨(R u7 Z339 7),(R (R Z5860 u114 114) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1788,Z3372,(R Z4793 u114 114)⟩,⟨⟨(R Z570 u28 28),(R (R Z6849 u31 31) u99 99),(R Z570 u28 28),(R Z570 u28 28)⟩,(R u102 Z2071 102),Z3645,(R (R Z5052 u14 14) u117 117)⟩,⟨⟨(R Z885 u20 20),Z7104,(R Z885 u20 20),(R Z885 u20 20)⟩,Z2420,(R Z4020 u45 45),(R (R Z5391 u45 45) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5691 u48 48),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z7653 u31 31) u99 99),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R u57 Z2946 57),(R (R Z4640 u45 45) u120 120)⟩,⟨⟨Z387,Z6723,Z387,Z387⟩,(R u52 Z1832 52),Z3437,Z4840⟩,⟨⟨Z599,Z6878,Z599,Z599⟩,(R (R u42 Z2160 42) u58 58),Z3750,(R Z5245 u86 86)⟩,⟨⟨(R u84 Z999 84),(R Z7193 u31 31),(R u84 Z999 84),(R u84 Z999 84)⟩,(R (R Z2504 u110 110) u128 128),(R Z4086 u14 14),Z5410⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5570 u48 48) u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z7261 u31 31),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2652,(R Z4286 u48 48)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5814 u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R (R Z1602 u79 79) u91 91) u93 93) u127 127),Z7809,(R (R (R (R Z1602 u79 79) u91 91) u93 93) u127 127),(R (R (R (R Z1602 u79 79) u91 91) u93 93) u127 127)⟩,(R u57 (R u27 Z3034 27) 57),Z4702⟩,⟨⟨Z472,Z6760,Z472,Z472⟩,(R u102 Z1963 102),Z3545,(R (R Z4898 u117 117) u120 120)⟩,⟨⟨(R Z779 u14 14),(R Z6910 u99 99),(R Z779 u14 14),(R Z779 u14 14)⟩,(R u42 Z2246 42),Z3854,(R (R Z5310 u86 86) u120 120)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5619 u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1171 71),(R Z7456 u31 31),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u52 Z2683 52),(R Z4448 u114 114)⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5847 u48 48) u117 117) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u65 Z1695 65),Z3321,(R (R Z4748 u14 14) u120 120)⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z6814,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,(R u71 Z2013 71),Z3591,(R (R Z4999 u14 14) u120 120)⟩,⟨⟨(R u65 Z840 65),Z7047,(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z2291 u106 106),Z3886,Z5354⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5674 u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z7579 u31 31),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,(R (R Z2874 u117 117) u120 120),(R Z4594 u48 48)⟩,⟨⟨(R u7 Z343 7),(R Z5864 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1818,Z3384,Z4797⟩,⟨⟨Z577,(R Z6853 u31 31),Z577,Z577⟩,(R u57 (R u42 Z2086 42) 57),Z3663,(R Z5196 u86 86)⟩,⟨⟨(R u84 Z904 84),(R Z7119 u31 31),(R u84 Z904 84),(R u84 Z904 84)⟩,Z2432,Z4030,(R (R Z5397 u48 48) u114 114)⟩⟩,⟨⟨⟨Z141,(R Z5696 u114 114),Z141,Z141⟩,⟨(R (R (R u27 Z1363 27) u28 28) u31 31),(R Z7672 u99 99),(R (R (R u27 Z1363 27) u28 28) u31 31),(R (R (R u27 Z1363 27) u28 28) u31 31)⟩,(R u121 Z2956 121),(R (R Z4652 u48 48) u114 114)⟩,⟨⟨(R u1 Z398 1),Z6733,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u52 Z1837 52),Z3469,Z4847⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z6886,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,Z2198,Z3763,(R (R Z5254 u86 86) u117 117)⟩,⟨⟨(R u92 (R u84 Z1007 84) 92),Z7203,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,(R u57 Z2512 57),(R (R Z4100 u14 14) u114 114),(R (R Z5414 u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5578 u93 93) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1132 7),Z7269,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2662 u99 99) u116 116),Z4308⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R (R (R Z5827 u45 45) u114 114) u127 127),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1606,(R Z7824 u99 99),Z1606,Z1606⟩,Z3071,(R Z4715 u117 117)⟩,⟨⟨(R Z489 u106 106),(R Z6786 u99 99),(R Z489 u106 106),(R Z489 u106 106)⟩,Z1977,Z3551,(R (R Z4902 u120 120) u127 127)⟩,⟨⟨Z798,Z6968,Z798,Z798⟩,(R u42 Z2256 42),Z3861,(R (R Z5337 u93 93) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5625 u45 45) u48 48),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1182,Z7465,Z1182,Z1182⟩,(R (R Z2740 u54 54) u61 61),(R Z4460 u120 120)⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5851 u48 48) u120 120) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u102 Z1739 102),Z3337,(R Z4775 u86 86)⟩,⟨⟨Z550,(R Z6820 u31 31),Z550,Z550⟩,(R (R Z2052 u38 38) u48 48),Z3613,(R (R Z5034 u14 14) u45 45)⟩,⟨⟨(R u65 Z849 65),Z7069,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2336,(R Z3976 u14 14),(R Z5360 u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5678,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1288,(R Z7612 u99 99),Z1288,Z1288⟩,(R u52 Z2884 52),(R Z4609 u120 120)⟩,⟨⟨(R u71 Z363 71),(R (R Z5869 u117 117) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1823,Z3390,(R Z4824 u93 93)⟩,⟨⟨Z581,Z6858,Z581,Z581⟩,(R u121 Z2125 121),Z3708,(R Z5206 u86 86)⟩,⟨⟨(R u27 Z932 27),(R Z7144 u31 31),(R u27 Z932 27),(R u27 Z932 27)⟩,(R (R Z2453 u79 79) u127 127),Z4043,(R Z5401 u48 48)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5702 u117 117) u120 120),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R (R Z7769 u31 31) u99 99),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,(R u121 Z2963 121),(R (R Z4664 u48 48) u120 120)⟩,⟨⟨(R u65 Z422 65),Z6740,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1862,Z3489,Z4874⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z6890,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,Z2213,Z3799,(R Z5283 u86 86)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R Z7218 u31 31),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R u57 Z2525 57),(R Z4114 u14 14),(R (R Z5514 u48 48) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5530 u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1072 u86 86) u117 117),Z7227,(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,(R (R Z2585 u54 54) u58 58),(R (R Z4221 u45 45) u86 86)⟩,⟨⟨Z194,(R (R Z5790 u45 45) u114 114),Z194,Z194⟩,⟨(R u92 (R u84 Z1440 84) 92),(R (R Z7779 u31 31) u99 99),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,(R u57 Z3021 57),(R (R Z4683 u114 114) u120 120)⟩,⟨⟨Z436,Z6749,Z436,Z436⟩,Z1871,Z3503,(R (R Z4886 u48 48) u120 120)⟩,⟨⟨(R u7 Z714 7),Z6896,(R u7 Z714 7),(R u7 Z714 7)⟩,Z2238,Z3806,(R (R (R Z5294 u48 48) u86 86) u117 117)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z5586 u93 93) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1148 7),Z7279,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u52 Z2669 52),(R (R Z4399 u93 93) u114 114)⟩,⟨⟨(R u7 Z305 7),(R (R Z5837 u45 45) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u92 Z1638 92),(R (R Z3232 u61 61) u64 64),(R Z4724 u120 120)⟩,⟨⟨(R u27 Z503 27),(R Z6797 u31 31),(R u27 Z503 27),(R u27 Z503 27)⟩,(R u7 Z1992 7),Z3569,(R (R Z4946 u14 14) u114 114)⟩,⟨⟨(R Z809 u79 79),(R Z7018 u99 99),(R Z809 u79 79),(R Z809 u79 79)⟩,Z2275,Z3875,(R Z5344 u45 45)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5639 u114 114) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1203 u20 20),(R Z7535 u31 31),(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2827,(R Z4468 u127 127)⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5857 u114 114) u117 117) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1779,Z3353,(R Z4782 u86 86)⟩,⟨⟨Z561,(R Z6832 u99 99),Z561,Z561⟩,Z2061,Z3620,(R (R (R Z5044 u14 14) u114 114) u120 120)⟩,⟨⟨Z873,Z7083,Z873,Z873⟩,(R Z2347 u125 125),(R Z3995 u93 93),(R Z5386 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5686 u45 45) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u92 Z1316 92),Z7624,(R u92 Z1316 92),(R u92 Z1316 92)⟩,(R u57 Z2940 57),(R (R Z4628 u45 45) u114 114)⟩,⟨⟨(R u71 Z369 71),Z6719,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u52 Z1828 52),Z3427,Z4833⟩,⟨⟨(R u92 Z591 92),(R Z6865 u99 99),(R u92 Z591 92),(R u92 Z591 92)⟩,(R u46 (R u42 Z2143 42) 46),Z3719,(R Z5238 u86 86)⟩,⟨⟨(R Z969 u91 91),Z7159,(R Z969 u91 91),(R Z969 u91 91)⟩,(R (R Z2501 u110 110) u128 128),(R Z4060 u14 14),(R (R Z5407 u114 114) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z5566 u48 48) u93 93) u114 114),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1079,(R Z7257 u31 31),Z1079,Z1079⟩,(R u52 Z2623 52),(R Z4259 u93 93)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5806 u114 114) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z7798 u99 99),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,(R u57 (R u27 Z3031 27) 57),(R Z4696 u117 117)⟩,⟨⟨(R u42 Z455 42),Z6756,(R u42 Z455 42),(R u42 Z455 42)⟩,(R u102 Z1954 102),Z3527,(R Z4892 u114 114)⟩,⟨⟨Z758,Z6903,Z758,Z758⟩,Z2242,Z3835,(R (R Z5301 u86 86) u114 114)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5595 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1165 71),Z7418,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u52 Z2677 52),(R (R Z4420 u93 93) u127 127)⟩,⟨⟨(R u7 Z317 7),(R (R Z5841 u48 48) u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u1 Z1677 1),Z3317,(R (R Z4734 u14 14) u86 86)⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z6811 u99 99),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,(R u7 Z1997 7),Z3575,(R (R (R Z4976 u14 14) u93 93) u120 120)⟩,⟨⟨(R u1 Z823 1),Z7042,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2287,Z3883,(R Z5349 u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5648 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1235,(R Z7549 u99 99),Z1235,Z1235⟩,Z2840,(R Z4502 u120 120)⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5861 u114 114) u120 120) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1789,Z3373,Z4794⟩,⟨⟨(R Z571 u28 28),(R Z6850 u31 31),(R Z571 u28 28),(R Z571 u28 28)⟩,Z2074,Z3647,(R (R Z5054 u14 14) u120 120)⟩,⟨⟨(R Z887 u20 20),Z7107,(R Z887 u20 20),(R Z887 u20 20)⟩,(R (R Z2423 u45 45) u48 48),(R Z4022 u48 48),(R Z5392 u45 45)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5693 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u27 Z1355 27),(R Z7654 u31 31),(R u27 Z1355 27),(R u27 Z1355 27)⟩,(R u57 Z2947 57),(R (R Z4649 u48 48) u114 114)⟩,⟨⟨(R u1 Z389 1),(R Z6724 u99 99),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u52 Z1834 52),Z3439,(R Z4843 u114 114)⟩,⟨⟨(R (R Z621 u14 14) u45 45),Z6880,(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,Z2189,Z3752,(R (R Z5246 u86 86) u127 127)⟩,⟨⟨(R u92 (R u84 Z1001 84) 92),(R Z7195 u99 99),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,(R (R Z2506 u110 110) u128 128),(R Z4088 u14 14),(R Z5411 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5574 u93 93) u114 114) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z7264 u31 31),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,Z2657,(R Z4302 u120 120)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5815 u120 120) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z7819 u99 99),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,(R u121 Z3046 121),Z4704⟩,⟨⟨Z483,(R Z6770 u31 31),Z483,Z483⟩,(R u118 (R u102 Z1966 102) 118),Z3546,(R Z4899 u117 117)⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R Z6939 u99 99),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,Z2250,Z3858,(R (R Z5312 u86 86) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5620,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1172 71),(R Z7457 u31 31),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u52 (R Z2688 u20 20) 52),Z4450⟩,⟨⟨(R u71 Z322 71),(R (R Z5848 u48 48) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1706 u99 99),Z3322,(R Z4749 u14 14)⟩,⟨⟨Z546,Z6815,Z546,Z546⟩,(R u71 Z2018 71),Z3593,(R Z5000 u14 14)⟩,⟨⟨(R u65 Z843 65),Z7048,(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z2292 u106 106),(R Z3899 u14 14),(R Z5357 u114 114)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5675,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u57 (R u27 Z1250 27) 57),(R (R Z7598 u31 31) u99 99),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z4598 u114 114)⟩,⟨⟨(R u7 Z344 7),(R Z5866 u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1819,Z3385,(R (R Z4820 u93 93) u114 114)⟩,⟨⟨(R u92 Z578 92),(R Z6855 u31 31),(R u92 Z578 92),(R u92 Z578 92)⟩,(R u57 Z2097 57),Z3691,(R (R Z5201 u48 48) u86 86)⟩,⟨⟨(R (R Z915 u86 86) u114 114),(R Z7140 u31 31),(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,(R Z2449 u79 79),(R Z4034 u117 117),(R Z5398 u48 48)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5697 u114 114) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u31 31),(R Z7701 u31 31),(R (R (R u27 Z1364 27) u28 28) u31 31),(R (R (R u27 Z1364 27) u28 28) u31 31)⟩,(R u121 Z2957 121),(R Z4654 u48 48)⟩,⟨⟨(R u1 Z402 1),Z6736,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u52 Z1838 52),Z3471,(R Z4870 u114 114)⟩,⟨⟨Z689,Z6887,Z689,Z689⟩,Z2207,Z3775,(R (R Z5257 u86 86) u127 127)⟩,⟨⟨(R u84 Z1008 84),Z7204,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u57 Z2518 57),(R Z4102 u14 14),(R Z5415 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5579 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1135 7),(R Z7273 u99 99),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2663 u99 99) u116 116),(R Z4374 u93 93)⟩,⟨⟨(R Z270 u38 38),(R (R Z5831 u45 45) u127 127),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R Z7829 u99 99),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,(R u52 Z3079 52),(R Z4716 u117 117)⟩,⟨⟨(R Z490 u106 106),Z6787,(R Z490 u106 106),(R Z490 u106 106)⟩,(R u7 Z1981 7),Z3563,(R Z4903 u127 127)⟩,⟨⟨Z800,(R Z6973 u31 31),Z800,Z800⟩,(R u42 Z2257 42),Z3863,(R Z5338 u93 93)⟩⟩,⟨⟨⟨Z35,(R (R Z5634 u48 48) u117 117),Z35,Z35⟩,⟨Z1184,(R Z7469 u99 99),Z1184,Z1184⟩,(R (R Z2741 u54 54) u61 61),Z4462⟩,⟨⟨(R u71 Z329 71),(R (R Z5853 u114 114) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,(R u102 Z1751 102),Z3339,(R (R Z4776 u45 45) u86 86)⟩,⟨⟨Z551,(R Z6822 u99 99),Z551,Z551⟩,(R Z2053 u38 38),Z3614,(R (R (R Z5036 u14 14) u48 48) u114 114)⟩,⟨⟨(R u65 Z854 65),Z7070,(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R Z2342 u110 110) u125 125),(R Z3983 u86 86),Z5361⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5679 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z7613 u99 99),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u52 Z2885 52),(R Z4610 u120 120)⟩,⟨⟨(R u71 Z365 71),(R (R Z5871 u117 117) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u52 Z1824 52),Z3413,Z4826⟩,⟨⟨(R u92 Z582 92),Z6859,(R u92 Z582 92),(R u92 Z582 92)⟩,(R u121 Z2126 121),Z3712,(R (R Z5207 u86 86) u127 127)⟩,⟨⟨(R u27 Z935 27),(R Z7145 u99 99),(R u27 Z935 27),(R u27 Z935 27)⟩,Z2485,Z4044,(R Z5403 u114 114)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5703 u117 117),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z7771 u31 31),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4666 u48 48)⟩,⟨⟨(R u65 Z424 65),(R Z6741 u99 99),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1865 u99 99) u116 116),Z3491,(R (R Z4877 u45 45) u114 114)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z6892 u31 31),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,Z2219,Z3800,(R (R Z5284 u86 86) u127 127)⟩,⟨⟨Z1032,(R Z7220 u99 99),Z1032,Z1032⟩,(R u121 Z2547 121),(R Z4116 u14 14),(R (R Z5518 u93 93) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5552 u48 48) u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z1073 u86 86) u93 93) u117 117),(R Z7229 u31 31),(R (R (R Z1073 u86 86) u93 93) u117 117),(R (R (R Z1073 u86 86) u93 93) u117 117)⟩,Z2613,(R Z4245 u86 86)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5796 u48 48) u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u92 (R Z1443 u91 91) 92),(R (R Z7781 u31 31) u99 99),(R u92 (R Z1443 u91 91) 92),(R u92 (R Z1443 u91 91) 92)⟩,(R u57 (R u27 Z3022 27) 57),(R Z4686 u114 114)⟩,⟨⟨Z440,Z6751,Z440,Z440⟩,(R (R Z1893 u38 38) u45 45),Z3505,(R Z4889 u114 114)⟩,⟨⟨(R u7 Z716 7),Z6897,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z2239 u99 99),Z3823,(R (R (R Z5295 u48 48) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z5590 u45 45),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u71 Z1158 71),Z7289,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u52 Z2671 52),(R Z4414 u93 93)⟩,⟨⟨(R u7 Z306 7),(R (R Z5838 u48 48) u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u92 Z1649 92),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R Z4726 u120 120) u127 127)⟩,⟨⟨(R u27 Z512 27),(R Z6799 u99 99),(R u27 Z512 27),(R u27 Z512 27)⟩,(R u7 Z1993 7),Z3570,(R (R Z4948 u14 14) u117 117)⟩,⟨⟨Z811,Z7038,Z811,Z811⟩,Z2277,Z3880,(R Z5346 u114 114)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5640 u114 114) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1205 u20 20),(R Z7539 u99 99),(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2830,(R Z4486 u48 48)⟩,⟨⟨(R u7 Z336 7),(R (R Z5858 u114 114) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1782,Z3355,(R (R Z4783 u86 86) u127 127)⟩,⟨⟨Z564,Z6833,Z564,Z564⟩,(R u102 Z2067 102),Z3642,(R (R Z5048 u14 14) u120 120)⟩,⟨⟨Z882,Z7084,Z882,Z882⟩,Z2401,Z4002,(R Z5387 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5687 u48 48) u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u92 Z1317 92),Z7629,(R u92 Z1317 92),(R u92 Z1317 92)⟩,(R u57 Z2941 57),(R Z4632 u45 45)⟩,⟨⟨(R u71 Z370 71),Z6720,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u52 Z1830 52),Z3428,(R Z4835 u120 120)⟩,⟨⟨(R u92 Z592 92),(R Z6866 u99 99),(R u92 Z592 92),(R u92 Z592 92)⟩,(R u46 (R u42 Z2149 42) 46),Z3722,(R (R Z5243 u86 86) u117 117)⟩,⟨⟨(R u84 Z997 84),Z7169,(R u84 Z997 84),(R u84 Z997 84)⟩,(R Z2502 u110 110),(R (R Z4068 u14 14) u93 93),(R Z5408 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5568 u48 48) u93 93) u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1082,(R (R Z7258 u31 31) u99 99),Z1082,Z1082⟩,Z2629,Z4263⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5810 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z7799 u99 99),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u57 Z3032 57),(R Z4697 u120 120)⟩,⟨⟨(R u42 Z456 42),(R Z6757 u99 99),(R u42 Z456 42),(R u42 Z456 42)⟩,(R u118 (R u102 Z1956 102) 118),Z3530,(R (R Z4893 u114 114) u127 127)⟩,⟨⟨Z764,Z6905,Z764,Z764⟩,(R u42 Z2244 42),Z3837,(R Z5305 u86 86)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5597 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1167 71),Z7420,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u52 Z2678 52),Z4422⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5842 u48 48) u114 114) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,(R u65 Z1692 65),Z3318,(R Z4739 u14 14)⟩,⟨⟨(R Z541 u79 79),Z6812,(R Z541 u79 79),(R Z541 u79 79)⟩,(R u71 Z2007 71),Z3579,(R (R Z4977 u14 14) u93 93)⟩,⟨⟨(R u1 Z825 1),(R Z7044 u31 31),(R u1 Z825 1),(R u1 Z825 1)⟩,(R Z2289 u106 106),Z3884,Z5350⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5650 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z7571 u99 99),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,Z2842,Z4506⟩,⟨⟨(R u7 Z341 7),(R (R Z5862 u114 114) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1790,Z3375,(R Z4795 u117 117)⟩,⟨⟨Z574,(R Z6851 u31 31),Z574,Z574⟩,(R Z2081 u120 120),Z3649,(R (R Z5056 u14 14) u127 127)⟩,⟨⟨(R Z888 u20 20),(R Z7109 u31 31),(R Z888 u20 20),(R Z888 u20 20)⟩,(R (R Z2425 u45 45) u48 48),(R Z4026 u114 114),(R (R Z5394 u45 45) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5694 u114 114) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u27 Z1361 27),(R Z7656 u31 31),(R u27 Z1361 27),(R u27 Z1361 27)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4650 u48 48) u114 114)⟩,⟨⟨(R u1 Z392 1),Z6726,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u52 Z1835 52),Z3443,Z4844⟩,⟨⟨Z632,Z6884,Z632,Z632⟩,Z2194,Z3754,(R (R Z5252 u86 86) u114 114)⟩,⟨⟨(R u84 Z1002 84),Z7198,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z2507,(R (R Z4092 u14 14) u45 45),(R (R Z5412 u117 117) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5575 u93 93) u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z7265 u99 99),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R (R Z2660 u99 99) u116 116),(R Z4303 u120 120)⟩,⟨⟨Z247,(R (R (R Z5819 u45 45) u48 48) u117 117),Z247,Z247⟩,⟨(R (R (R Z1604 u79 79) u91 91) u127 127),(R Z7822 u99 99),(R (R (R Z1604 u79 79) u91 91) u127 127),(R (R (R Z1604 u79 79) u91 91) u127 127)⟩,(R u121 Z3047 121),(R Z4706 u127 127)⟩,⟨⟨Z487,Z6780,Z487,Z487⟩,(R u118 (R u102 Z1969 102) 118),Z3547,(R (R Z4900 u117 117) u127 127)⟩,⟨⟨Z796,(R Z6950 u31 31),Z796,Z796⟩,Z2251,Z3859,(R (R Z5333 u48 48) u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5622 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1174 71),(R Z7461 u99 99),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u52 (R Z2689 u20 20) 52),(R Z4456 u117 117)⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5849 u48 48) u117 117) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,Z1712,Z3326,(R Z4771 u86 86)⟩,⟨⟨Z547,Z6817,Z547,Z547⟩,(R u71 Z2019 71),Z3594,(R (R Z5026 u14 14) u120 120)⟩,⟨⟨(R u65 Z845 65),Z7049,(R u65 Z845 65),(R u65 Z845 65)⟩,Z2293,Z3967,Z5358⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5676 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 Z1270 121),(R Z7601 u31 31),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2876 u120 120) u127 127),Z4601⟩,⟨⟨(R u71 Z361 71),(R (R Z5867 u120 120) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u52 Z1821 52),Z3386,(R Z4821 u93 93)⟩,⟨⟨Z579,(R Z6856 u99 99),Z579,Z579⟩,(R u121 Z2121 121),Z3696,(R (R Z5202 u86 86) u114 114)⟩,⟨⟨Z917,(R Z7141 u31 31),Z917,Z917⟩,(R (R Z2451 u79 79) u127 127),(R Z4038 u120 120),(R (R Z5399 u48 48) u117 117)⟩⟩,⟨⟨⟨Z163,(R Z5699 u120 120),Z163,Z163⟩,⟨(R (R u27 Z1365 27) u28 28),(R Z7704 u31 31),(R (R u27 Z1365 27) u28 28),(R (R u27 Z1365 27) u28 28)⟩,(R u121 Z2961 121),(R Z4656 u48 48)⟩,⟨⟨(R u65 Z415 65),Z6737,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1857,Z3472,Z4871⟩,⟨⟨(R Z700 u110 110),Z6888,(R Z700 u110 110),(R Z700 u110 110)⟩,Z2210,Z3776,(R (R Z5277 u45 45) u86 86)⟩,⟨⟨(R u92 (R u84 Z1010 84) 92),(R Z7208 u99 99),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,(R u57 Z2522 57),(R (R Z4108 u14 14) u117 117),(R (R Z5416 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5582 u93 93) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1139 7),(R Z7274 u99 99),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2664 u99 99) u116 116),(R Z4386 u93 93)⟩,⟨⟨(R Z294 u86 86),(R (R Z5833 u45 45) u117 117),(R Z294 u86 86),(R Z294 u86 86)⟩,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z4720 u117 117) u127 127)⟩,⟨⟨(R Z492 u106 106),Z6789,(R Z492 u106 106),(R Z492 u106 106)⟩,(R u7 Z1984 7),Z3564,(R (R Z4921 u14 14) u86 86)⟩,⟨⟨Z803,(R Z6983 u31 31),Z803,Z803⟩,(R u42 Z2258 42),Z3864,(R (R Z5339 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5635 u48 48) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1191,(R Z7471 u99 99),Z1191,Z1191⟩,(R (R Z2744 u54 54) u61 61),Z4463⟩,⟨⟨(R u71 Z332 71),(R (R Z5854 u114 114) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1762 u106 106) u114 114),Z3341,(R (R Z4778 u86 86) u114 114)⟩,⟨⟨Z553,Z6823,Z553,Z553⟩,(R Z2055 u48 48),Z3615,(R (R (R Z5039 u14 14) u48 48) u120 120)⟩,⟨⟨(R u65 Z856 65),(R Z7073 u31 31),(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R Z2344 u110 110) u125 125),(R Z3984 u86 86),(R Z5362 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5681 u45 45) u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z7614 u99 99),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,Z2888,Z4614⟩,⟨⟨(R u71 Z366 71),(R (R Z5872 u120 120) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1825,Z3422,Z4829⟩,⟨⟨(R u92 Z588 92),Z6860,(R u92 Z588 92),(R u92 Z588 92)⟩,(R u121 Z2128 121),Z3713,(R (R (R Z5228 u48 48) u86 86) u93 93)⟩,⟨⟨(R Z940 u20 20),(R Z7153 u99 99),(R Z940 u20 20),(R Z940 u20 20)⟩,Z2487,(R Z4046 u127 127),(R (R Z5404 u114 114) u117 117)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z5705 u120 120),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z7772 u31 31),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,Z3018,(R (R Z4670 u48 48) u127 127)⟩,⟨⟨(R u65 Z428 65),Z6743,(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R Z1867 u99 99) u116 116),Z3498,(R (R Z4879 u45 45) u117 117)⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z6893,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,Z2222,Z3801,(R (R (R Z5285 u45 45) u48 48) u86 86)⟩,⟨⟨Z1044,Z7222,Z1044,Z1044⟩,(R u121 Z2548 121),(R Z4191 u86 86),(R Z5519 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5559 u45 45) u48 48) u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z1074 u86 86) u93 93) u117 117),Z7234,(R (R (R Z1074 u86 86) u93 93) u117 117),(R (R (R Z1074 u86 86) u93 93) u117 117)⟩,(R u52 Z2619 52),(R Z4247 u86 86)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5799 u48 48) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z7787 u31 31),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,(R u57 Z3029 57),(R Z4688 u114 114)⟩,⟨⟨(R u42 Z444 42),Z6753,(R u42 Z444 42),(R u42 Z444 42)⟩,(R u102 Z1951 102),Z3506,(R (R Z4890 u114 114) u117 117)⟩,⟨⟨(R u7 Z720 7),Z6898,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z2240 u99 99),Z3830,(R (R (R Z5297 u48 48) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5592 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1161 71),Z7398,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u52 Z2672 52),(R Z4415 u93 93)⟩,⟨⟨(R u7 Z315 7),(R (R (R Z5839 u48 48) u114 114) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u1 Z1663 1),(R (R (R Z3234 u31 31) u61 61) u64 64),(R Z4730 u127 127)⟩,⟨⟨Z515,(R Z6809 u31 31),Z515,Z515⟩,(R u7 Z1995 7),Z3572,(R (R Z4949 u14 14) u120 120)⟩,⟨⟨(R u1 Z814 1),Z7040,(R u1 Z814 1),(R u1 Z814 1)⟩,Z2285,Z3881,Z5347⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5641 u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1207 u20 20),Z7541,(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2834,(R Z4490 u114 114)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5859 u114 114) u117 117) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1787,Z3359,Z4787⟩,⟨⟨(R Z569 u28 28),(R Z6848 u31 31),(R Z569 u28 28),(R Z569 u28 28)⟩,(R u102 Z2069 102),Z3644,(R (R (R Z5051 u14 14) u117 117) u120 120)⟩,⟨⟨Z884,(R Z7100 u99 99),Z884,Z884⟩,Z2418,Z4014,(R Z5389 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5690 u48 48) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u92 Z1328 92),(R Z7634 u31 31),(R u92 Z1328 92),(R u92 Z1328 92)⟩,(R u57 Z2945 57),(R (R Z4636 u45 45) u117 117)⟩,⟨⟨Z386,(R Z6722 u31 31),Z386,Z386⟩,Z1831,Z3434,Z4836⟩,⟨⟨Z594,Z6874,Z594,Z594⟩,(R u42 Z2151 42),Z3724,(R (R Z5244 u86 86) u120 120)⟩,⟨⟨(R u92 (R u84 Z998 84) 92),Z7189,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,(R (R Z2503 u110 110) u128 128),(R Z4074 u14 14),(R Z5409 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5569 u48 48) u93 93) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1088,(R Z7260 u31 31),Z1088,Z1088⟩,Z2632,Z4266⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5812 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u93 93),(R Z7800 u99 99),(R (R (R Z1600 u79 79) u91 91) u93 93),(R (R (R Z1600 u79 79) u91 91) u93 93)⟩,(R u57 (R u27 Z3033 27) 57),(R Z4698 u120 120)⟩,⟨⟨(R Z461 u14 14),Z6759,(R Z461 u14 14),(R Z461 u14 14)⟩,(R u118 (R u102 Z1962 102) 118),Z3531,(R Z4895 u120 120)⟩,⟨⟨Z775,Z6906,Z775,Z775⟩,(R u42 Z2245 42),Z3841,(R (R Z5308 u86 86) u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5617 u45 45),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1169 71),(R Z7435 u31 31),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u52 Z2680 52),(R Z4442 u48 48)⟩,⟨⟨(R u71 Z319 71),(R (R Z5844 u48 48) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u65 Z1694 65),Z3319,(R (R Z4745 u14 14) u114 114)⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z6813,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,(R u71 Z2012 71),Z3589,(R (R Z4996 u14 14) u114 114)⟩,⟨⟨(R u1 Z827 1),(R Z7046 u99 99),(R u1 Z827 1),(R u1 Z827 1)⟩,(R Z2290 u106 106),Z3885,(R Z5351 u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5652 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u57 Z1242 57),Z7577,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2843,(R Z4510 u127 127)⟩,⟨⟨(R u7 Z342 7),(R (R Z5863 u117 117) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1791,Z3382,(R Z4796 u120 120)⟩,⟨⟨(R u92 Z575 92),(R Z6852 u31 31),(R u92 Z575 92),(R u92 Z575 92)⟩,Z2083,Z3651,(R Z5195 u86 86)⟩,⟨⟨(R u84 Z892 84),Z7114,(R u84 Z892 84),(R u84 Z892 84)⟩,Z2428,(R Z4027 u114 114),(R Z5395 u45 45)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5695 u114 114) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R u27 Z1362 27) u28 28) u31 31),(R Z7659 u31 31),(R (R (R u27 Z1362 27) u28 28) u31 31),(R (R (R u27 Z1362 27) u28 28) u31 31)⟩,(R u121 Z2955 121),(R (R Z4651 u48 48) u114 114)⟩,⟨⟨(R u1 Z396 1),Z6731,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1836,Z3445,(R Z4846 u120 120)⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z6885,(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,Z2196,Z3756,(R Z5253 u86 86)⟩,⟨⟨(R u92 (R u84 Z1004 84) 92),Z7202,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,(R u57 Z2509 57),(R (R Z4096 u14 14) u48 48),(R Z5413 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5576 u93 93) u114 114) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1129,Z7267,Z1129,Z1129⟩,(R Z2661 u116 116),Z4307⟩,⟨⟨(R Z268 u14 14),(R (R Z5826 u45 45) u114 114),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R (R (R Z1605 u79 79) u91 91) u93 93) u127 127),(R Z7823 u99 99),(R (R (R (R Z1605 u79 79) u91 91) u93 93) u127 127),(R (R (R (R Z1605 u79 79) u91 91) u93 93) u127 127)⟩,(R u121 Z3058 121),(R (R Z4711 u117 117) u120 120)⟩,⟨⟨(R Z488 u106 106),Z6785,(R Z488 u106 106),(R Z488 u106 106)⟩,(R (R u102 Z1972 102) u110 110),Z3550,(R Z4901 u120 120)⟩,⟨⟨Z797,(R Z6964 u99 99),Z797,Z797⟩,Z2252,Z3860,(R Z5335 u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5623,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1175 71),Z7463,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2735,(R Z4458 u120 120)⟩,⟨⟨(R u71 Z326 71),(R (R Z5850 u48 48) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,(R u42 Z1726 42),Z3333,(R Z4772 u86 86)⟩,⟨⟨Z548,Z6818,Z548,Z548⟩,(R u71 Z2023 71),Z3596,(R Z5027 u14 14)⟩,⟨⟨(R u65 Z847 65),Z7052,(R u65 Z847 65),(R u65 Z847 65)⟩,(R Z2294 u106 106),(R Z3974 u14 14),(R Z5359 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5677 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 Z1271 121),(R Z7604 u31 31),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2877 u117 117) u127 127),Z4602⟩,⟨⟨(R u71 Z362 71),(R Z5868 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1822,Z3388,(R (R Z4823 u93 93) u120 120)⟩,⟨⟨(R u92 Z580 92),Z6857,(R u92 Z580 92),(R u92 Z580 92)⟩,(R u121 Z2123 121),Z3707,(R (R Z5205 u86 86) u120 120)⟩,⟨⟨(R u27 Z928 27),(R Z7142 u31 31),(R u27 Z928 27),(R u27 Z928 27)⟩,(R (R Z2452 u79 79) u127 127),Z4042,(R (R Z5400 u48 48) u120 120)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5700,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R (R u27 Z1366 27) u28 28) u31 31),(R Z7714 u99 99),(R (R (R u27 Z1366 27) u28 28) u31 31),(R (R (R u27 Z1366 27) u28 28) u31 31)⟩,(R u121 Z2962 121),(R (R Z4661 u48 48) u120 120)⟩,⟨⟨(R u65 Z418 65),(R Z6739 u31 31),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1859,Z3488,(R Z4873 u120 120)⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z6889,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,Z2212,Z3780,(R (R Z5282 u86 86) u120 120)⟩,⟨⟨(R u92 (R u84 Z1013 84) 92),Z7211,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,(R u57 Z2524 57),(R (R Z4112 u14 14) u120 120),(R Z5417 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5584 u93 93) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1141 7),(R Z7275 u99 99),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u52 Z2667 52),(R (R Z4394 u48 48) u93 93)⟩,⟨⟨(R u7 Z303 7),(R (R Z5835 u45 45) u120 120),(R u7 Z303 7),(R u7 Z303 7)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u92 Z3107 92),(R Z4722 u120 120)⟩,⟨⟨Z493,Z6794,Z493,Z493⟩,(R u7 Z1986 7),Z3566,(R (R (R Z4934 u14 14) u86 86) u120 120)⟩,⟨⟨(R Z805 u79 79),Z6987,(R Z805 u79 79),(R Z805 u79 79)⟩,Z2273,Z3866,Z5340⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5637 u48 48) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1197,(R Z7503 u31 31),Z1197,Z1197⟩,Z2825,Z4464⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z5855 u114 114),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,Z1770,Z3351,(R Z4779 u86 86)⟩,⟨⟨Z555,(R Z6830 u31 31),Z555,Z555⟩,(R u102 Z2057 102),Z3616,(R (R Z5040 u14 14) u48 48)⟩,⟨⟨Z859,(R Z7075 u99 99),Z859,Z859⟩,(R (R Z2345 u110 110) u125 125),Z3986,(R Z5384 u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5684 u45 45) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z7615 u99 99),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u52 Z2897 52),(R Z4618 u127 127)⟩,⟨⟨(R u71 Z367 71),Z6713,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u52 Z1826 52),Z3424,(R Z4830 u45 45)⟩,⟨⟨(R u92 Z589 92),(R Z6863 u99 99),(R u92 Z589 92),(R u92 Z589 92)⟩,(R u46 (R u42 Z2137 42) 46),Z3715,(R (R Z5233 u86 86) u93 93)⟩,⟨⟨(R u84 Z947 84),(R Z7154 u99 99),(R u84 Z947 84),(R u84 Z947 84)⟩,Z2489,(R Z4048 u127 127),(R (R Z5405 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z5706 u120 120) u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R (R Z7777 u31 31) u99 99),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,(R u57 Z3019 57),(R Z4674 u114 114)⟩,⟨⟨(R u65 Z430 65),Z6744,(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z1868 u99 99) u116 116),Z3500,(R (R Z4880 u45 45) u120 120)⟩,⟨⟨(R u7 Z707 7),(R Z6894 u99 99),(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z2236 u99 99),Z3803,(R (R Z5290 u45 45) u86 86)⟩,⟨⟨Z1046,Z7223,Z1046,Z1046⟩,(R u52 Z2564 52),(R Z4192 u86 86),(R (R Z5526 u93 93) u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16311 ok16311)
