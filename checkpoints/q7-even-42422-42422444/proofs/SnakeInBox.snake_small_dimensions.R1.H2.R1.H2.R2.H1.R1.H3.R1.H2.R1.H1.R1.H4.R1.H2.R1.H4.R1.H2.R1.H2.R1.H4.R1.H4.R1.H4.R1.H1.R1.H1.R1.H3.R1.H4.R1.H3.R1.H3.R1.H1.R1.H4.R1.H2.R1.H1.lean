import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s40391 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227973) (lf 1044931881311010848) (lf 90117)) (node (lf 87046201075363972919820304) (lf 125352379449355) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35738356162593) (lf 8412679166894570913844) (lf 35738356162593) (lf 35738356162593)) (node (lf 1062977070778040516) (lf 7674593206973476683784) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 106507) (lf 3506553) (lf 1044943976610185258) (lf 106507)) (node (lf 88859811120685952352403462) (lf 900825483422728216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821732469624815622) (lf 963875879145439290) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129856897103) (lf 7231799293808627335180) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1543675923) (lf 1080949681804935196) (lf 1543675923) (lf 1543675923)) (node (lf 7449485359) (lf 1008892084880883740) (lf 7449485359) (lf 7449485359)) (node (lf 5302214727) (lf 963880279473832008) (lf 5302214727) (lf 5302214727)) (node (lf 974903) (lf 7231871355800711905300) (lf 974903) (lf 974903))) (node (node (lf 711654513434574986) (lf 123151745236999) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12685058227) (lf 94566053527596) (lf 12685058227) (lf 12685058227)) (node (lf 1761481) (lf 6051198663690790535176) (lf 1761481) (lf 1761481)) (node (lf 3293463) (lf 7674593214670058078230) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597573) (lf 3293515) (lf 8781541979780278698016) (lf 1597573)) (node (lf 2617548835) (lf 85765799510040) (lf 2617548835) (lf 2617548835)) (node (lf 17248559281) (lf 1035926878395613236) (lf 17248559281) (lf 17248559281)) (node (lf 128108608643239) (lf 1044931879700398088) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 11610988677) (lf 109960223064075) (lf 1044957171152568368) (lf 11610988677)) (node (lf 1351817) (lf 117655797940248) (lf 1351817) (lf 1351817)) (node (lf 1477220814650114056) (lf 117654858416186) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1080995317645164718) (lf 1044923083875680268) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 29138736029715) (lf 1035922481355735084) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040583343) (lf 900805694495195164) (lf 16040583343) (lf 16040583343)) (node (lf 1712209) (lf 1008923972329013334) (lf 1712209) (lf 1712209)) (node (lf 7449862207) (lf 7305766418486741418004) (lf 7449862207) (lf 7449862207))) (node (node (lf 86322065875085) (lf 900825487650652224) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819292327) (lf 8412679162496524402732) (lf 12819292327) (lf 12819292327)) (node (lf 6376054815) (lf 6272568599774962565128) (lf 6376054815) (lf 6376054815)) (node (lf 3195173) (lf 7674728322658879438870) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3490145) (lf 7674728330355460833316) (lf 4630618117)) (node (lf 8338730055520019054755) (lf 1026915279751708696) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235375299) (lf 8486367065097252634678) (lf 15235375299) (lf 15235375299)) (node (lf 9076843046387410583718) (lf 8191246156226359771144) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1302667) (lf 9060171800) (lf 8191291225207982391364) (lf 1302667)) (node (lf 94569476931722) (lf 6715389547731715719196) (lf 94569476931722) (lf 94569476931722)) (node (lf 13490495625) (lf 131949449314362) (lf 13490495625) (lf 13490495625)) (node (lf 141303419363537) (lf 6272568606372032331796) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 47830836387863) (lf 1008905281906409524) (lf 47830836387863) (lf 47830836387863)) (node (lf 16174686383) (lf 1035913683316555804) (lf 16174686383) (lf 16174686383)) (node (lf 14027399313) (lf 1035951067651424352) (lf 14027399313) (lf 14027399313)) (node (lf 3318163) (lf 8781559987581718446100) (lf 3318163) (lf 3318163))) (node (node (lf 6375612447) (lf 963880280480464968) (lf 6375612447) (lf 6375612447)) (node (lf 1414164371814629418) (lf 94566053920812) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101321377) (lf 7674539163777948139528) (lf 15101321377) (lf 15101321377)) (node (lf 3457325) (lf 7305631313796454940698) (lf 3457325) (lf 3457325)))) (node (node (node (lf 319495) (lf 3539307) (lf 8781532975879558823974) (lf 319495)) (node (lf 12148121765) (lf 900819985864507416) (lf 12148121765) (lf 12148121765)) (node (lf 15369576645) (lf 8412724203990356328502) (lf 15369576645) (lf 15369576645)) (node (lf 1630363545429098570) (lf 6124985642184786214924) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 3288473609) (lf 8053260295) (lf 3288473609) (lf 3288473609)) (node (lf 130303739125901) (lf 810733701947621404) (lf 130303739125901) (lf 130303739125901)) (node (lf 13624713357) (lf 8855446067257749012544) (lf 13624713357) (lf 13624713357)) (node (lf 974899) (lf 6272613642368306118676) (lf 974899) (lf 974899))) (node (node (lf 13745439023113) (lf 900819990092513334) (lf 13745439023113) (lf 13745439023113)) (node (lf 3557187619) (lf 810742498980167724) (lf 3557187619) (lf 3557187619)) (node (lf 65427317907479) (lf 5903588682303826657288) (lf 65427317907479) (lf 65427317907479)) (node (lf 3244301) (lf 7305631311597431685142) (lf 3244301) (lf 3244301))) (node (node (lf 14966841503) (lf 117655797940235) (lf 14966841503) (lf 14966841503)) (node (lf 35738356211743) (lf 98964100038708) (lf 35738356211743) (lf 35738356211743)) (node (lf 15369789635) (lf 6125057697579801018376) (lf 15369789635) (lf 15369789635)) (node (lf 3522871) (lf 7305649331493499338784) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548871) (lf 3211591) (lf 1044939577892519968) (lf 548871)) (node (lf 123708011454623) (lf 126451891093515) (lf 123708011454623) (lf 123708011454623)) (node (lf 175926222913568) (lf 963869284357554228) (lf 175926222913568) (lf 175926222913568)) (node (lf 1062977070777794724) (lf 6494019600652427411464) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 1155211) (lf 3416479) (lf 1044939578966261808) (lf 1155211)) (node (lf 15503581351) (lf 105560230330392) (lf 15503581351) (lf 15503581351)) (node (lf 127008023044291) (lf 105560230330426) (lf 127008023044291) (lf 127008023044291)) (node (lf 7449960551) (lf 8191029985643268849676) (lf 7449960551) (lf 7449960551))) (node (node (lf 1812127763) (lf 85771236081692) (lf 1812127763) (lf 1812127763)) (node (lf 4228243495) (lf 1080949679992553500) (lf 4228243495) (lf 4228243495)) (node (lf 7449731143) (lf 1026930673317609544) (lf 7449731143) (lf 7449731143)) (node (lf 16577781975) (lf 8191102047635353419796) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214830107) (lf 125351036928011) (lf 2214830107) (lf 2214830107)) (node (lf 12148056213) (lf 8412580083304722071596) (lf 12148056213) (lf 12148056213)) (node (lf 14966939803) (lf 7010429355525432049672) (lf 14966939803) (lf 14966939803)) (node (lf 3490073) (lf 7231889371298733047830) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335435) (lf 3244369) (lf 1044957170078826528) (lf 1335435)) (node (lf 2886000675) (lf 1008892084880637976) (lf 2886000675) (lf 2886000675)) (node (lf 1597507) (lf 864791188308705334) (lf 1597507) (lf 1597507)) (node (lf 135805324288199) (lf 7674701293364533772296) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 647185) (lf 126452897726475) (lf 7674737351848366751806) (lf 647185)) (node (lf 1908913) (lf 1080987063388209176) (lf 1908913) (lf 1908913)) (node (lf 13490512069) (lf 123152416636986) (lf 13490512069) (lf 13490512069)) (node (lf 1974385) (lf 7010528436916257636364) (lf 1974385) (lf 1974385))) (node (node (lf 29138736029701) (lf 94567329103916) (lf 29138736029701) (lf 29138736029701)) (node (lf 62126769446959) (lf 8486466129995403804700) (lf 62126769446959) (lf 62126769446959)) (node (lf 53331750363153) (lf 1026938370838528086) (lf 53331750363153) (lf 53331750363153)) (node (lf 210014103650366) (lf 7453367392674450538516) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 103914654638229) (lf 1008911878707740736) (lf 103914654638229) (lf 103914654638229)) (node (lf 16577388711) (lf 8412724198492798189612) (lf 16577388711) (lf 16577388711)) (node (lf 15101321375) (lf 7305586267904576503816) (lf 15101321375) (lf 15101321375)) (node (lf 3211559) (lf 7453376400973216923670) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9463472261) (lf 3424613) (lf 8191291207615796346916) (lf 9463472261)) (node (lf 55528894275619) (lf 94566053412888) (lf 55528894275619) (lf 55528894275619)) (node (lf 55530236715013) (lf 7896107283534492270646) (lf 55530236715013) (lf 55530236715013)) (node (lf 128108608659657) (lf 8191264170624869285896) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1433735) (lf 109960223064088) (lf 1071984267817238596) (lf 1433735)) (node (lf 26941055131661) (lf 7895981168451274506268) (lf 26941055131661) (lf 26941055131661)) (node (lf 15638012041) (lf 8486403099391829803072) (lf 15638012041) (lf 15638012041)) (node (lf 132507057660081) (lf 7305586274501646270484) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 84023517438318590189256710) (lf 1035926877187244043) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16174686381) (lf 85769960898588) (lf 16174686381) (lf 16174686381)) (node (lf 8855446076609906933904) (lf 8855473108646722584676) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3482023) (lf 1044957169273520148) (lf 3482023) (lf 3482023))) (node (node (lf 4228112407) (lf 1035937874518523976) (lf 4228112407) (lf 4228112407)) (node (lf 12953559221) (lf 8264961099116549947444) (lf 12953559221) (lf 12953559221)) (node (lf 17248821409) (lf 6051252706886319079432) (lf 17248821409) (lf 17248821409)) (node (lf 3244337) (lf 7231871359099246788634) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1368199) (lf 3408241) (lf 1044943976341749798) (lf 1368199)) (node (lf 15369412773) (lf 100062672109592) (lf 15369412773) (lf 15369412773)) (node (lf 1613957) (lf 1008906380142968886) (lf 1613957) (lf 1613957)) (node (lf 13355938164155175485482) (lf 7231790286609372577804) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 5436219409) (lf 810733703893778460) (lf 5436219409) (lf 5436219409)) (node (lf 103915460010125) (lf 7084369465202851627036) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906513037) (lf 8855464081656258527296) (lf 15906513037) (lf 15906513037)) (node (lf 1666396739890462770) (lf 7305631310497920057364) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1261025489527685140) (lf 1035927978913873974) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12282405043) (lf 8264961094718503436332) (lf 12282405043) (lf 12282405043)) (node (lf 12618104419007622332438) (lf 6493884492663606050824) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3211535) (lf 8781370837496880168982) (lf 3211535) (lf 3211535))) (node (node (lf 35736342749209) (lf 1080987064931844192) (lf 35736342749209) (lf 35736342749209)) (node (lf 4228341815) (lf 8412580087702768582708) (lf 4228341815) (lf 4228341815)) (node (lf 1035953273856082082) (lf 7305649318299359805448) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3473723) (lf 7305658338692754096160) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 286739) (lf 3342663) (lf 7674728328156437577760) (lf 286739)) (node (lf 123708011454609) (lf 8053932043) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953575585) (lf 8855446060660679245876) (lf 12953575585) (lf 12953575585)) (node (lf 56631493189671) (lf 8191120055436793167880) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1155085) (lf 3441023) (lf 8191237171017337569328) (lf 1155085)) (node (lf 1368229) (lf 1035937872303685656) (lf 1368229) (lf 1368229)) (node (lf 8486466157489772093574) (lf 1026930672914726970) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7449960495) (lf 7305604284502109274124) (lf 7449960495) (lf 7449960495))) (node (node (lf 10134659219) (lf 864785690750451723) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 8265006121918684200988) (lf 11879702695) (lf 11879702695)) (node (lf 14966989007) (lf 8855473093253559795784) (lf 14966989007) (lf 14966989007)) (node (lf 25233924214) (lf 7231889370199221420052) (lf 25233924214) (lf 25233924214))) (node (node (lf 18143888187405) (lf 7114014731) (lf 18143888187405) (lf 18143888187405)) (node (lf 30239992635415) (lf 864785694508711980) (lf 30239992635415) (lf 30239992635415)) (node (lf 1654938) (lf 7674512142180183867400) (lf 1654938) (lf 1654938)) (node (lf 3244315) (lf 7305703369191469744150) (lf 3244315) (lf 3244315)))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 7305676355290286866468) (lf 7158066364012550996100)) (node (lf 11476967587) (lf 1080949679992307736) (lf 11476967587) (lf 11476967587)) (node (lf 5033746499) (lf 1035927976698921014) (lf 5033746499) (lf 5033746499)) (node (lf 127008828350631) (lf 7305793433487435923464) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647199) (lf 85770966892568) (lf 1044949475510583358) (lf 647199)) (node (lf 58827831877675) (lf 1080989262411497496) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912455614601) (lf 125351439925306) (lf 114912455614601) (lf 114912455614601)) (node (lf 1657386792661942320) (lf 1044939576550342668) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 12147925139) (lf 864790088797028363) (lf 12147925139) (lf 12147925139)) (node (lf 62126769446929) (lf 8412724189696705167388) (lf 62126769446929) (lf 62126769446929)) (node (lf 12396716473473078771728) (lf 1080981565830152278) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 141303352131776) (lf 8781532965983954173972) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 846764701413228692) (lf 1035933474257109003) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 135802505322663) (lf 1008900882584829996) (lf 135802505322663) (lf 135802505322663)) (node (lf 1843297) (lf 1044917586049024008) (lf 1843297) (lf 1843297)) (node (lf 3326247) (lf 7674755344256643710998) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000375941) (lf 3408231) (lf 7305703377987562766374) (lf 10000375941)) (node (lf 55528894275589) (lf 1008905279020367896) (lf 55528894275589) (lf 55528894275589)) (node (lf 13490495683) (lf 900819988146356278) (lf 13490495683) (lf 13490495683)) (node (lf 15638257865) (lf 8781587002582412951560) (lf 15638257865) (lf 15638257865))) (node (node (lf 1695919) (lf 123154362794008) (lf 8191291226307494019142) (lf 1695919)) (node (lf 1351106279510458380) (lf 8855211860285916020764) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1486246156383641610) (lf 8412679173491640680512) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 141303419117745) (lf 1044917586854330388) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 118209782145171) (lf 98965375500340) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953460881) (lf 7084360466799689891884) (lf 12953460881) (lf 12953460881)) (node (lf 1613973) (lf 1080989262948466788) (lf 1613973) (lf 1613973)) (node (lf 3178761) (lf 7305604289999667413014) (lf 3178761) (lf 3178761))) (node (node (lf 10805829783) (lf 109960491892808) (lf 10805829783) (lf 10805829783)) (node (lf 12685058205) (lf 819754096281436212) (lf 12685058205) (lf 12685058205)) (node (lf 6913040483) (lf 7010483398720960593928) (lf 6913040483) (lf 6913040483)) (node (lf 3391797) (lf 7305703371390492999706) (lf 3391797) (lf 3391797)))) (node (node (node (lf 40133852274697) (lf 3359091) (lf 1071984265803972646) (lf 40133852274697)) (node (lf 8412526040113556504708) (lf 109955995090968) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56629748359235) (lf 1026920778652483638) (lf 56629748359235) (lf 56629748359235)) (node (lf 1941733) (lf 8191020978444014092300) (lf 1941733) (lf 1941733))) (node (node (lf 10805715081) (lf 864776899422322716) (lf 10805715081) (lf 10805715081)) (node (lf 8707655931444491223180) (lf 8412535038512355262492) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 129756332376204) (lf 1035933475465379904) (lf 129756332376204) (lf 129756332376204)) (node (lf 16510632114) (lf 1044923084412551188) (lf 16510632114) (lf 16510632114))) (node (node (lf 1269787) (lf 1080963975456096310) (lf 1269787) (lf 1269787)) (node (lf 12282388627) (lf 819749698234925100) (lf 12282388627) (lf 12282388627)) (node (lf 14967038103) (lf 7453115184498247565320) (lf 14967038103) (lf 14967038103)) (node (lf 3326223) (lf 7231862349700968775702) (lf 3326223) (lf 3326223))) (node (node (lf 35736342732825) (lf 1035953267681312868) (lf 35736342732825) (lf 35736342732825)) (node (lf 96111964126363120197550110) (lf 864790092555223092) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1603336999258325028) (lf 1044925282630533128) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375425) (lf 7305676353091263610912) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1106053) (lf 3162443) (lf 7453376406470775062560) (lf 1106053)) (node (lf 8265006124671624773776) (lf 131950724448368) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12953559217) (lf 8855464075059188760628) (lf 12953559217) (lf 12953559217)) (node (lf 13208400242012121219110) (lf 7305703361494888349704) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 9887652997286160605194) (lf 85770966892555) (lf 8191246178216592326704) (lf 9887652997286160605194)) (node (lf 1908903) (lf 1026938369496236056) (lf 1908903) (lf 1908903)) (node (lf 40136939708425) (lf 109959216431162) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507192058063) (lf 7305631306099873546252) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12013723795) (lf 1008900880973791239) (lf 12013723795) (lf 12013723795)) (node (lf 12819226795) (lf 8855301932278463594524) (lf 12819226795) (lf 12819226795)) (node (lf 16040714443) (lf 8412724221582542372950) (lf 16040714443) (lf 16040714443)) (node (lf 2105581) (lf 7453277320681902964756) (lf 2105581) (lf 2105581))) (node (node (lf 10477894764999764770828) (lf 9060679738) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 11437512784544503578646) (lf 8486403088396713525292) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510338135) (lf 5682272789415183171592) (lf 6510338135) (lf 6510338135)) (node (lf 3178785) (lf 8191210135125922136086) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483101701) (lf 3277151) (lf 7674701308757696561188) (lf 2483101701)) (node (lf 12013854883) (lf 94561892663320) (lf 12013854883) (lf 12013854883)) (node (lf 13624713411) (lf 7379562420672666271798) (lf 13624713411) (lf 13624713411)) (node (lf 135805189808295) (lf 1044942874816839688) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1187975) (lf 98965106622488) (lf 8191246189211708604484) (lf 1187975)) (node (lf 90068884532267569981440010) (lf 126451891093528) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027399365) (lf 1080990361923141690) (lf 14027399365) (lf 14027399365)) (node (lf 132507192107185) (lf 1044943974596919308) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 810733704834072708) (lf 963869285364187188) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11879702701) (lf 1008892086491807772) (lf 11879702701) (lf 11879702701)) (node (lf 16174948559) (lf 1026943867457142880) (lf 16174948559) (lf 16174948559)) (node (lf 3219847) (lf 1044943975133790228) (lf 3219847) (lf 3219847))) (node (node (lf 1302559) (lf 105562176946240) (lf 1302559) (lf 1302559)) (node (lf 1581239) (lf 1026915281094344748) (lf 1581239) (lf 1581239)) (node (lf 6510223393) (lf 6493947543058389352456) (lf 6510223393) (lf 6510223393)) (node (lf 3260715) (lf 6051252716781923729434) (lf 3260715) (lf 3260715)))) (node (node (node (lf 7231862348606289805445) (lf 3359083) (lf 7305793449980110340134) (lf 7231862348606289805445)) (node (lf 11611185315) (lf 1080962874132037656) (lf 11611185315) (lf 11611185315)) (node (lf 15369543875) (lf 8486466144289054965814) (lf 15369543875) (lf 15369543875)) (node (lf 16175145161) (lf 5534689831825006821388) (lf 16175145161) (lf 16175145161))) (node (node (lf 2214731789) (lf 126452897726488) (lf 8191291228506517274698) (lf 2214731789)) (node (lf 97318390292621) (lf 7084360458003596869660) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027415749) (lf 963875881427320896) (lf 14027415749) (lf 14027415749)) (node (lf 9445818464107209818288) (lf 7305604288900155785236) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 963870385950048390) (lf 98965375615028) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8855301943827497320592) (lf 8412526040109193527340) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 52232641470487) (lf 131949449314410) (lf 52232641470487) (lf 52232641470487)) (node (lf 3293449) (lf 6125039690877872898070) (lf 3293449) (lf 3293449))) (node (node (lf 12819095707) (lf 1035945571099918422) (lf 12819095707) (lf 12819095707)) (node (lf 35738356244535) (lf 1026919677798334516) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181492323) (lf 7674566185375712411656) (lf 7181492323) (lf 7181492323)) (node (lf 3522869) (lf 7674737332057157451802) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9740205143287027277830) (lf 3408249) (lf 1044939578563608618) (lf 9740205143287027277830)) (node (lf 10846928735012479320070) (lf 126450682773528) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56630687883331) (lf 1080963973644107830) (lf 56630687883331) (lf 56630687883331)) (node (lf 62129856929895) (lf 6051207673089068548108) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14027071633) (lf 1026906486007955484) (lf 14027071633) (lf 14027071633)) (node (lf 1433647) (lf 819740902141902876) (lf 1433647) (lf 1433647)) (node (lf 5436465227) (lf 8412679177889687191624) (lf 5436465227) (lf 5436465227)) (node (lf 8121147479) (lf 7305649324896429572116) (lf 8121147479) (lf 8121147479))) (node (node (lf 87421711769747) (lf 109960223064122) (lf 87421711769747) (lf 87421711769747)) (node (lf 169328347856932) (lf 1026915279751823404) (lf 169328347856932) (lf 169328347856932)) (node (lf 135804653068487) (lf 8781280757807751200776) (lf 135804653068487) (lf 135804653068487)) (node (lf 3162391) (lf 1044925283570057238) (lf 3162391) (lf 3162391))) (node (node (lf 53328528744465) (lf 1080989263955099748) (lf 53328528744465) (lf 53328528744465)) (node (lf 105565935485086) (lf 8486403092794760036404) (lf 105565935485086) (lf 105565935485086)) (node (lf 125909316706469) (lf 7010510420318724866056) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522881) (lf 7231916398394055458848) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 155653) (lf 3293509) (lf 7305766425083811184672) (lf 155653)) (node (lf 87046201075363972919787536) (lf 125353654681700) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 175926223028272) (lf 8486466143189543338036) (lf 175926223028272) (lf 175926223028272)) (node (lf 1062977070778040484) (lf 8191102041038283653128) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 221195) (lf 3539321) (lf 8781541985277836836906) (lf 221195)) (node (lf 12282290339) (lf 963875879145439256) (lf 12282290339) (lf 12282290339)) (node (lf 98531217821735768226848774) (lf 1008911876090232890) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129856897071) (lf 7305586270103599759372) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1812111379) (lf 85769960259591) (lf 1812111379) (lf 1812111379)) (node (lf 3154468903) (lf 1026906483658801180) (lf 3154468903) (lf 3154468903)) (node (lf 6375989323) (lf 8486511190180933402696) (lf 6375989323) (lf 6375989323)) (node (lf 7986798679) (lf 7305658332095684329492) (lf 7986798679) (lf 7986798679))) (node (node (lf 1286173) (lf 123154362794042) (lf 1286173) (lf 1286173)) (node (lf 12148170917) (lf 7379562415175108132908) (lf 12148170917) (lf 12148170917)) (node (lf 15101255881) (lf 6124985639985762959368) (lf 15101255881) (lf 15101255881)) (node (lf 3326231) (lf 8191102048734865047574) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1204359) (lf 3342667) (lf 7674755349754201849888) (lf 1204359)) (node (lf 2885984291) (lf 864776894657298456) (lf 2885984291) (lf 2885984291)) (node (lf 17248559265) (lf 1080962874132480052) (lf 17248559265) (lf 17248559265)) (node (lf 135805726957799) (lf 8781442887394336833544) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 11611119757) (lf 117656804573195) (lf 7305793463174249873470) (lf 11611119757)) (node (lf 1908901) (lf 1026943867054456856) (lf 1908901) (lf 1908901)) (node (lf 1477224663142154248) (lf 117655797940282) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 131957436039342) (lf 7231871351402665394188) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 29139004465171) (lf 94567060553772) (lf 29139004465171) (lf 29139004465171)) (node (lf 8781505959783715651750) (lf 900805695434719260) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750412361) (lf 8486529212276024311894) (lf 53331750412361) (lf 53331750412361)) (node (lf 210014640652382) (lf 7674701299961603538964) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 103914386186389) (lf 963875882433953856) (lf 103914386186389) (lf 103914386186389)) (node (lf 12819292311) (lf 8486466138791496826924) (lf 12819292311) (lf 12819292311)) (node (lf 12913153249393488019486) (lf 6493929528659879837704) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3227941) (lf 8191237156723686408214) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 7674737337554715590692) (lf 2483200005)) (node (lf 1351717) (lf 1035922479140667416) (lf 1351717) (lf 1351717)) (node (lf 1017924579749298371) (lf 864791191127326774) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 9076870068535266164902) (lf 1044943974328483848) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1433739) (lf 9328607256) (lf 1044949475913236548) (lf 1433739)) (node (lf 95668988559498) (lf 774704901707366428) (lf 95668988559498) (lf 95668988559498)) (node (lf 128106595131529) (lf 7896107289032050409536) (lf 128106595131529) (lf 128106595131529)) (node (lf 141303419363505) (lf 6493929535256949604372) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 47832447000599) (lf 1026919677798285323) (lf 47832447000599) (lf 47832447000599)) (node (lf 132504104607919) (lf 8855473069064303984668) (lf 132504104607919) (lf 132504104607919)) (node (lf 16175079633) (lf 123153356243040) (lf 16175079633) (lf 16175079633)) (node (lf 3326211) (lf 8191291198819703324692) (lf 3326211) (lf 3326211))) (node (node (lf 2080595991) (lf 963880277192015883) (lf 2080595991) (lf 2080595991)) (node (lf 1414164371814629402) (lf 1080958476622889004) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025113761) (lf 8191047997842755108872) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522861) (lf 7674566195271317061658) (lf 3522861) (lf 3522861)))) (node (node (node (lf 581639) (lf 3285391) (lf 7453376409769309945894) (lf 581639)) (node (lf 11611185285) (lf 1008906378532012056) (lf 11611185285) (lf 11611185285)) (node (lf 13490495621) (lf 8486511180285328752694) (lf 13490495621) (lf 13490495621)) (node (lf 1630363545429098538) (lf 6272559594774731063308) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 5435957257) (lf 9060679704) (lf 5435957257) (lf 5435957257)) (node (lf 103915728511141) (lf 8855247889082935050268) (lf 103915728511141) (lf 103915728511141)) (node (lf 15906463885) (lf 1008911877701107776) (lf 15906463885) (lf 15906463885)) (node (lf 811091) (lf 6493974571253223391252) (lf 811091) (lf 811091))) (node (node (lf 18143619768329) (lf 900819985864507403) (lf 18143619768329) (lf 18143619768329)) (node (lf 3557187603) (lf 819749694074175532) (lf 3557187603) (lf 3557187603)) (node (lf 65426780905495) (lf 6051162634893771505672) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293453) (lf 7674566193072293806102) (lf 3293453) (lf 3293453))) (node (node (lf 8191210140627843104918) (lf 1026943869403299936) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592311) (lf 7379562419573154644020) (lf 4362592311) (lf 4362592311)) (node (lf 15369789603) (lf 6272631650169745866760) (lf 15369789603) (lf 15369789603)) (node (lf 3359035) (lf 7674584212968361459744) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 155659) (lf 3227975) (lf 8781505950983259668512) (lf 155659)) (node (lf 106113677893777) (lf 126453166309478) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953575613) (lf 8412724202890844700724) (lf 12953575613) (lf 12953575613)) (node (lf 1892455) (lf 7231889363602151653384) (lf 1892455) (lf 1892455))) (node (node (lf 1269899) (lf 3359103) (lf 8781505959779352690736) (lf 1269899)) (node (lf 15503646887) (lf 1080969471201902616) (lf 15503646887) (lf 15503646887)) (node (lf 7896134315035445444742) (lf 105561169854522) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 61030076833871) (lf 1044917586317459468) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 3422740499) (lf 810742499986800684) (lf 3422740499) (lf 3422740499)) (node (lf 7449468967) (lf 85769960505372) (lf 7449468967) (lf 7449468967)) (node (lf 7449862223) (lf 8855464086054305038408) (lf 7449862223) (lf 7449862223)) (node (lf 16577781943) (lf 1044926382947483668) (lf 16577781943) (lf 16577781943))) (node (node (lf 15944730714125) (lf 125353654517818) (lf 15944730714125) (lf 15944730714125)) (node (lf 846776247694688404) (lf 8486367059599694495788) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1818826) (lf 7231790284410349322248) (lf 1818826) (lf 1818826)) (node (lf 3522841) (lf 7305676347593705472022) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1597579) (lf 3342673) (lf 1071984265401319456) (lf 1597579)) (node (lf 3422871587) (lf 1026906483658555416) (lf 3422871587) (lf 3422871587)) (node (lf 4765294659) (lf 900819985864540214) (lf 4765294659) (lf 4765294659)) (node (lf 128108608413863) (lf 8191210127429340741640) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 385035) (lf 9060565003) (lf 1044943977952362558) (lf 385035)) (node (lf 1908873) (lf 123153356161048) (lf 1908873) (lf 1908873)) (node (lf 128106595147973) (lf 1080987063388209210) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129856716849) (lf 7305703363693911605260) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10182728842672787832836) (lf 819754097288069172) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 35737416605713) (lf 963856089278496796) (lf 35737416605713) (lf 35737416605713)) (node (lf 62127843385361) (lf 1035945569153761366) (lf 62127843385361) (lf 62127843385361)) (node (lf 17248952545) (lf 7674728321559367811092) (lf 17248952545) (lf 17248952545))) (node (node (lf 103914654638221) (lf 1026926274868150283) (lf 103914654638221) (lf 103914654638221)) (node (lf 16577388695) (lf 8486511174787770613804) (lf 16577388695) (lf 16577388695)) (node (lf 14967038159) (lf 7453160220494521352200) (lf 14967038159) (lf 14967038159)) (node (lf 3227943) (lf 7674737329858134196246) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000343173) (lf 3457381) (lf 1044949473765752868) (lf 10000343173)) (node (lf 29140078338053) (lf 98959939239960) (lf 29140078338053) (lf 29140078338053)) (node (lf 1459205866317692932) (lf 8265042165009354391606) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 15638257893) (lf 1044946173351772168) (lf 15638257893) (lf 15638257893))) (node (node (lf 1695879) (lf 109955994812427) (lf 7674755370644922777670) (lf 1695879)) (node (lf 24741897609229) (lf 8264916049926136627228) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560226109437932765320) (lf 900825485704495168) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 141303419314385) (lf 7453160227091591118868) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 84023517546408279848181766) (lf 98963160465415) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 106114751766673) (lf 1080949680529866780) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839151171) (lf 1035953266674679908) (lf 5839151171) (lf 5839151171)) (node (lf 3514795) (lf 1071984264596013076) (lf 3514795) (lf 3514795))) (node (node (lf 6375596055) (lf 109960223342664) (lf 6375596055) (lf 6375596055)) (node (lf 12953559213) (lf 8412535051706494795828) (lf 12953559213) (lf 12953559213)) (node (lf 141302345375905) (lf 6125039683181291503624) (lf 141302345375905) (lf 141302345375905)) (node (lf 3260721) (lf 7305658335394219212826) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1630343) (lf 3441009) (lf 8781541983078813581350) (lf 1630343)) (node (lf 15369281669) (lf 1080963973643681816) (lf 15369281669) (lf 15369281669)) (node (lf 15369543813) (lf 8486529194683838267446) (lf 15369543813) (lf 15369543813)) (node (lf 16175177957) (lf 7305577262904345001996) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731940489) (lf 819740903148535836) (lf 9731940489) (lf 9731940489)) (node (lf 130303739076749) (lf 7379517370382741323804) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906414733) (lf 1026926276210622528) (lf 15906414733) (lf 15906414733)) (node (lf 2023651) (lf 7453205263087864905748) (lf 2023651) (lf 2023651))) (node (node (lf 1261021641035644936) (lf 1035927976698888203) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12148170915) (lf 8412535047308448284716) (lf 12148170915) (lf 12148170915)) (node (lf 12618104422856248573974) (lf 7010393326728413020168) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3244303) (lf 6125057705276382412822) (lf 3244303) (lf 3244303))) (node (node (lf 53328528793625) (lf 123153356161031) (lf 53328528793625) (lf 53328528793625)) (node (lf 4228341807) (lf 8486367063997741006900) (lf 4228341807) (lf 4228341807)) (node (lf 1876069) (lf 7453223270889304653832) (lf 1876069) (lf 1876069)) (node (lf 3522875) (lf 7674593220167616217120) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548883) (lf 3424585) (lf 8191237162221244547104) (lf 548883)) (node (lf 864779649745649808) (lf 9329115242) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 17248559295) (lf 1008905280631341108) (lf 17248559295) (lf 17248559295)) (node (lf 61029808136231) (lf 1044928581165465608) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 80999653353768227677749252) (lf 3473791) (lf 1044942877501194288) (lf 80999653353768227677749252)) (node (lf 1450151) (lf 109958276907032) (lf 1450151) (lf 1450151)) (node (lf 8486466157489704943750) (lf 1035937872303685690) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449927759) (lf 7674539165976971395084) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403094675) (lf 900814488306286599) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 8412580074508629049372) (lf 12819243183) (lf 12819243183)) (node (lf 16040730831) (lf 1080973869248757832) (lf 16040730831) (lf 16040730831)) (node (lf 25233924214) (lf 1044928581970771988) (lf 25233924214) (lf 25233924214))) (node (node (lf 2214830101) (lf 9329000506) (lf 2214830101) (lf 2214830101)) (node (lf 34638307581975) (lf 7896107278036934131756) (lf 34638307581975) (lf 34638307581975)) (node (lf 794653) (lf 8191020976244990836744) (lf 794653) (lf 794653)) (node (lf 3277083) (lf 7674638250666331865110) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1089541) (lf 3490135) (lf 7231916400593078714404) (lf 1089541)) (node (lf 12013838499) (lf 85769960259608) (lf 12013838499) (lf 12013838499)) (node (lf 5570617411) (lf 100062672142390) (lf 5570617411) (lf 5570617411)) (node (lf 135805726941383) (lf 7453367386077380771848) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 647215) (lf 94567060045848) (lf 8781587032269226901566) (lf 647215)) (node (lf 58827831861283) (lf 125352379449368) (lf 58827831861283) (lf 58827831861283)) (node (lf 15638012103) (lf 1080989262411497530) (lf 15638012103) (lf 15638012103)) (node (lf 1657386792661942320) (lf 7305793435686459179020) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10537312389) (lf 900818886352863239) (lf 10537312389) (lf 10537312389)) (node (lf 11215908654132681342992) (lf 8486511165991677591580) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 101553901350691461298454544) (lf 117655798104150) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3162371) (lf 7453376399873705295892) (lf 3162371) (lf 3162371))) (node (node (lf 846764701413228684) (lf 105562176831552) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9076653868811560468630) (lf 8486529189186280128556) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338129) (lf 8781325793804024987656) (lf 6510338129) (lf 6510338129)) (node (lf 3162411) (lf 1044949472826228758) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221601413) (lf 3424615) (lf 7305766428382346068006) (lf 13221601413)) (node (lf 10773132750418740527108) (lf 1026919677798285336) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125907571876035) (lf 8855337975369133785142) (lf 125907571876035) (lf 125907571876035)) (node (lf 132506789388489) (lf 1044957168468213768) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7600842271574581133446) (lf 123151744958475) (lf 1044949476047454278) (lf 7600842271574581133446)) (node (lf 1351104630041640972) (lf 774704905868115996) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12175328513094792527882) (lf 8486466149786613104704) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9445818464107210014928) (lf 8781325800401094754324) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 118209782210711) (lf 1080962875944468532) (lf 118209782210711) (lf 118209782210711)) (node (lf 16174817457) (lf 7379508371979579588652) (lf 16174817457) (lf 16174817457)) (node (lf 1605780) (lf 1080990361923174502) (lf 1605780) (lf 1605780)) (node (lf 3211529) (lf 7674539171474529533974) (lf 3211529) (lf 3211529))) (node (node (lf 12819112095) (lf 1008923973335646294) (lf 12819112095) (lf 12819112095)) (node (lf 12684992669) (lf 864790088797077556) (lf 12684992669) (lf 12684992669)) (node (lf 7181475939) (lf 7231844327605877866504) (lf 7181475939) (lf 7181475939)) (node (lf 3424565) (lf 1044931880908357658) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9739988966106397196292) (lf 3391859) (lf 7231916403891613597738) (lf 9739988966106397196292)) (node (lf 1368103) (lf 117653516009496) (lf 1368103) (lf 1368103)) (node (lf 47834058006599) (lf 1035927976967716918) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906676909) (lf 1044916486805815308) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879456905) (lf 900805696441352220) (lf 11879456905) (lf 11879456905)) (node (lf 8707709976289488486540) (lf 8486322014807327686684) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 129755929673868) (lf 1080969471202246720) (lf 129755929673868) (lf 129755929673868)) (node (lf 2023543) (lf 8781370836397368541204) (lf 2023543) (lf 2023543))) (node (node (lf 85231410240267290920763402) (lf 100064618807350) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 819754100241744018) (lf 864785690750566444) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 16577650887) (lf 7674476113383164837896) (lf 16577650887) (lf 16577650887)) (node (lf 3178773) (lf 7305649325995941199894) (lf 3178773) (lf 3178773))) (node (node (lf 53328528777241) (lf 1035953267949748324) (lf 53328528777241) (lf 53328528777241)) (node (lf 864796144030826654) (lf 7896107282434980642868) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1603336999258325028) (lf 8781388844198808289288) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408193) (lf 1044928582776078368) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138821) (lf 3195211) (lf 7674737335355692335136) (lf 1138821)) (node (lf 1008911880453079184) (lf 774704900767711256) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12953559201) (lf 1026919679140855860) (lf 12953559201) (lf 12953559201)) (node (lf 13208400238163494748198) (lf 7453277314084833198088) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 95118293082253) (lf 94567060045835) (lf 1044943977012838448) (lf 95118293082253)) (node (lf 1450149) (lf 1035945568885194776) (lf 1450149) (lf 1450149)) (node (lf 44535120453641) (lf 1008923970718318650) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507192058031) (lf 7453205258689818394636) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013756563) (lf 1008900883591462956) (lf 12013756563) (lf 12013756563)) (node (lf 16040452267) (lf 864776898415689756) (lf 16040452267) (lf 16040452267)) (node (lf 14966972615) (lf 8486511197877514797142) (lf 14966972615) (lf 14966972615)) (node (lf 2105533) (lf 7674638249566820237332) (lf 2105533) (lf 2105533))) (node (node (lf 88521223397525) (lf 8053538827) (lf 88521223397525) (lf 88521223397525)) (node (lf 11437512780695877238806) (lf 900814490588217388) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332690001951) (lf 5903633718300100444168) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211553) (lf 1044939577221431318) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 1044939578160955428) (lf 4630585349)) (node (lf 15235080355) (lf 864785690750451736) (lf 15235080355) (lf 15235080355)) (node (lf 15235326147) (lf 7896071254737473241142) (lf 15235326147) (lf 15235326147)) (node (lf 9076870068535266394310) (lf 8781532959386884407304) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1302673) (lf 98959536357387) (lf 1044943978355015748) (lf 1302673)) (node (lf 783720904639398026) (lf 131948912394264) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 128107132035269) (lf 126451891093562) (lf 128107132035269) (lf 128107132035269)) (node (lf 141303419363561) (lf 5903633724897170210836) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 30238247673875) (lf 1008905279020367879) (lf 30238247673875) (lf 30238247673875)) (node (lf 106114751783085) (lf 1026906484061798428) (lf 106114751783085) (lf 106114751783085)) (node (lf 132506252353743) (lf 8855464099248444571744) (lf 132506252353743) (lf 132506252353743)) (node (lf 3227907) (lf 8781541973183208931348) (lf 3227907) (lf 3227907))) (node (node (lf 2214846491) (lf 105561169854475) (lf 2214846491) (lf 2214846491)) (node (lf 1581237) (lf 1035922479409578028) (lf 1581237) (lf 1581237)) (node (lf 1585320401457250336) (lf 7231817306008113594376) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3309867) (lf 6125039693076896153626) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1105927) (lf 3391851) (lf 7674728331454972461094) (lf 1105927)) (node (lf 12148056227) (lf 98964099989528) (lf 12148056227) (lf 12148056227)) (node (lf 1646789) (lf 963870382929657910) (lf 1646789) (lf 1646789)) (node (lf 1080992019110461640) (lf 5682263784414951669772) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3288473613) (lf 9060565016) (lf 1044957173300052048) (lf 3288473613)) (node (lf 103915460059301) (lf 7379508363183486566428) (lf 103915460059301) (lf 103915460059301)) (node (lf 15906513099) (lf 8412724209487914467392) (lf 15906513099) (lf 15906513099)) (node (lf 9445818464106941382832) (lf 7674539170375017906196) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 963870386419851398) (lf 100064618299446) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1466419) (lf 8486313016404165951532) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 5460866824533992112136) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326217) (lf 6493974572352735019030) (lf 3326217) (lf 3326217))) (node (node (lf 14966579355) (lf 1035945571368353878) (lf 14966579355) (lf 14966579355)) (node (lf 35738356244511) (lf 1035926877187293236) (lf 35738356244511) (lf 35738356244511)) (node (lf 6913024067) (lf 8191075019440519381000) (lf 6913024067) (lf 6913024067)) (node (lf 3359031) (lf 1044943975536443418) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13490004101) (lf 3424633) (lf 8781505956480817807402) (lf 13490004101)) (node (lf 10847144907794593103878) (lf 7114014744) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630687948871) (lf 100063612059702) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584211051) (lf 6124994649384040972300) (lf 7584211051) (lf 7584211051))) (node (node (lf 14027202705) (lf 1035913685262712860) (lf 14027202705) (lf 14027202705)) (node (lf 3288719403) (lf 864776894657544220) (lf 3288719403) (lf 3288719403)) (node (lf 5436465223) (lf 8486466154184659615816) (lf 5436465223) (lf 5436465223)) (node (lf 8121147447) (lf 7674584206371291693076) (lf 8121147447) (lf 8121147447))) (node (node (lf 10671595675) (lf 109955995090955) (lf 10671595675) (lf 10671595675)) (node (lf 169328347856916) (lf 1035922479140782124) (lf 169328347856916) (lf 169328347856916)) (node (lf 122609976533143) (lf 5534689829625983565832) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211543) (lf 8781388851895389683734) (lf 3211543) (lf 3211543))) (node (node (lf 53330676293657) (lf 1080989262411497483) (lf 53330676293657) (lf 53330676293657)) (node (lf 864796144030826654) (lf 900818888634728500) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 130307766132933) (lf 7231871349203642138632) (lf 130307766132933) (lf 130307766132933)) (node (lf 3547567) (lf 7305703374689027883040) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 286725) (lf 3342661) (lf 7674701306558673305632) (lf 286725)) (node (lf 106113677910173) (lf 1080990363466727526) (lf 106113677910173) (lf 106113677910173)) (node (lf 175926223028256) (lf 963869283418030132) (lf 175926223028256) (lf 175926223028256)) (node (lf 1044961022799544484) (lf 1044926382142177288) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 352267) (lf 3187075) (lf 1071984266072408106) (lf 352267)) (node (lf 15503515811) (lf 1008911876090232856) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821735768159698950) (lf 1026926274868150330) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584211023) (lf 7453160222693544607756) (lf 7584211023) (lf 7584211023))) (node (node (lf 3422724115) (lf 85770967646236) (lf 3422724115) (lf 3422724115)) (node (lf 4228243499) (lf 1035913683047759900) (lf 4228243499) (lf 4228243499)) (node (lf 7449731147) (lf 1008916274808094792) (lf 7449731147) (lf 7449731147)) (node (lf 7986798647) (lf 7453232284685629177876) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143888236565) (lf 123151745237003) (lf 18143888236565) (lf 18143888236565)) (node (lf 12148170901) (lf 7896071249239915102252) (lf 12148170901) (lf 12148170901)) (node (lf 1843401) (lf 6272559592575707807752) (lf 1843401) (lf 1843401)) (node (lf 3375385) (lf 1044926383081701398) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1335431) (lf 3178833) (lf 1044946174962384928) (lf 1335431)) (node (lf 3422855203) (lf 900805692213133336) (lf 3422855203) (lf 3422855203)) (node (lf 141300197630113) (lf 98964100431924) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407277777095) (lf 7231979435594699227144) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 6346382602072256233604) (lf 123154362793995) (lf 7674728344649111994430) (lf 6346382602072256233604)) (node (lf 15637717129) (lf 1035951066443415576) (lf 15637717129) (lf 15637717129)) (node (lf 1477224663142137864) (lf 1026943867054456890) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1080995317645164718) (lf 7305658327697637818380) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 15944596496389) (lf 94567060668460) (lf 15944596496389) (lf 15944596496389)) (node (lf 1450033) (lf 8265105201110486532124) (lf 1450033) (lf 1450033)) (node (lf 62127843434569) (lf 1026938369899003990) (lf 62127843434569) (lf 62127843434569)) (node (lf 210014640652350) (lf 1044939577087213588) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 103914386186381) (lf 963875879145439243) (lf 103914386186381) (lf 103914386186381)) (node (lf 16577454263) (lf 963864885371519020) (lf 16577454263) (lf 16577454263)) (node (lf 15101321431) (lf 7010438362724686807048) (lf 15101321431) (lf 15101321431)) (node (lf 3309861) (lf 1044942875756363798) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630683653) (lf 3375461) (lf 1044943976207532068) (lf 4630683653)) (node (lf 29140078338083) (lf 94565113888792) (lf 29140078338083) (lf 29140078338083)) (node (lf 1613893) (lf 8855301946572114755638) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 8781541966586139164680) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695883) (lf 105562176487448) (lf 8781587035567761784900) (lf 1695883)) (node (lf 1417261) (lf 7084324429206577840156) (lf 1417261) (lf 1417261)) (node (lf 15638077641) (lf 8265042170506912530496) (lf 15638077641) (lf 15638077641)) (node (lf 132507191877809) (lf 7010438369321756573716) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 47832446984211) (lf 1026919680415924276) (lf 47832446984211) (lf 47832446984211)) (node (lf 12953460909) (lf 1035913684256079900) (lf 12953460909) (lf 12953460909)) (node (lf 15101206673) (lf 1080987063925211232) (lf 15101206673) (lf 15101206673)) (node (lf 3350935) (lf 1044949472692011028) (lf 3350935) (lf 3350935))) (node (node (lf 4228112411) (lf 1008916276754251848) (lf 4228112411) (lf 4228112411)) (node (lf 1414164371814563866) (lf 7084369478396991160372) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 17248821457) (lf 1044919785072312328) (lf 17248821457) (lf 17248821457)) (node (lf 3178801) (lf 8781370839695903424538) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122439) (lf 3309935) (lf 7674737338654227218470) (lf 1122439)) (node (lf 15369347237) (lf 1026920777309929496) (lf 15369347237) (lf 15369347237)) (node (lf 125907571875973) (lf 1008906379203444790) (lf 125907571875973) (lf 125907571875973)) (node (lf 1630363545428901930) (lf 6493920523659648335884) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 3288604689) (lf 9329115160) (lf 3288604689) (lf 3288604689)) (node (lf 103915728511117) (lf 810733702887145500) (lf 103915728511117) (lf 103915728511117)) (node (lf 15906513093) (lf 8486529200181396406336) (lf 15906513093) (lf 15906513093)) (node (lf 811059) (lf 7010483405318030360596) (lf 811059) (lf 811059))) (node (node (lf 18143619751945) (lf 963870384875814966) (lf 18143619751945) (lf 18143619751945)) (node (lf 3959873587) (lf 7084369473998944649260) (lf 3959873587) (lf 3959873587)) (node (lf 12618104422856248672326) (lf 6124949611188743929864) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3326221) (lf 8191075027137100775446) (lf 3326221) (lf 3326221))) (node (node (lf 1318945) (lf 1035951068658057312) (lf 1318945) (lf 1318945)) (node (lf 4362592303) (lf 7896071253637961613364) (lf 4362592303) (lf 4362592303)) (node (lf 15504007363) (lf 6493992579054663139336) (lf 15504007363) (lf 15504007363)) (node (lf 3391803) (lf 1044925284241145888) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 286731) (lf 3260743) (lf 7305793446681575456800) (lf 286731)) (node (lf 123705863938193) (lf 131950455947370) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115691421857) (lf 8486511179185817124916) (lf 106115691421857) (lf 106115691421857)) (node (lf 61029808365639) (lf 7305676339897124077576) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1400971) (lf 3383707) (lf 7305793455477668479024) (lf 1400971)) (node (lf 127005875298467) (lf 105561169854488) (lf 127005875298467) (lf 127005875298467)) (node (lf 8486430125394151096454) (lf 963880277192015930) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030076833839) (lf 8781325796003048243212) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5570224147) (lf 94561892663303) (lf 5570224147) (lf 5570224147)) (node (lf 7449600047) (lf 7379562406379015110684) (lf 7449600047) (lf 7449600047)) (node (lf 14027448523) (lf 1026930674257133640) (lf 14027448523) (lf 14027448523)) (node (lf 16577650871) (lf 8781397857995132813332) (lf 16577650871) (lf 16577650871))) (node (node (lf 1946378261) (lf 126452897726522) (lf 1946378261) (lf 1946378261)) (node (lf 1499191) (lf 864785693569187884) (lf 1499191) (lf 1499191)) (node (lf 1818778) (lf 7305577260705321746440) (lf 1818778) (lf 1818778)) (node (lf 3162395) (lf 8781415873493153955862) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335443) (lf 3342675) (lf 7231871364596804927524) (lf 1335443)) (node (lf 6644097059) (lf 1035913683047514136) (lf 6644097059) (lf 6644097059)) (node (lf 5033730115) (lf 1008906378532044854) (lf 5033730115) (lf 5033730115)) (node (lf 131407143526599) (lf 1044939576281907208) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 647179) (lf 131950455947275) (lf 8781541996272953114686) (lf 647179)) (node (lf 1044931881714614408) (lf 1035953265466703896) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14027399367) (lf 123153356161082) (lf 14027399367) (lf 14027399367)) (node (lf 202317723713616) (lf 1044931879968833548) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 10182836931262867980292) (lf 819754091852234763) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 62126769446957) (lf 8855401011470265925660) (lf 62126769446957) (lf 62126769446957)) (node (lf 12396644407632502259728) (lf 8855473100950141190230) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17248952513) (lf 8191237155624174780436) (lf 17248952513) (lf 17248952513))) (node (node (lf 103914386137229) (lf 1026926277485690944) (lf 103914386137229) (lf 103914386137229)) (node (lf 105015642841255) (lf 1008900881645305900) (lf 105015642841255) (lf 105015642841255)) (node (lf 14967038111) (lf 7674521149379438624776) (lf 14967038111) (lf 14967038111)) (node (lf 3260711) (lf 8191246163922941165590) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074084997) (lf 3539301) (lf 7305676356389798494246) (lf 11074084997)) (node (lf 55528894341157) (lf 864790088797028376) (lf 55528894341157) (lf 55528894341157)) (node (lf 1459221259480481796) (lf 8412616117599299239990) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 132506789404873) (lf 8191291192222633558024) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1433759) (lf 117656804573208) (lf 8191264204709729747014) (lf 1433759)) (node (lf 26941055082509) (lf 8486276978811053899804) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 900825486644019264) (lf 1663051) (lf 1663051)) (node (lf 141303419314353) (lf 7674521155976508391444) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 84023517546408279781031942) (lf 98965107064884) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 132504104607917) (lf 6715425585324827770924) (lf 132504104607917) (lf 132504104607917)) (node (lf 5839151123) (lf 1080989262411546724) (lf 5839151123) (lf 5839151123)) (node (lf 3547567) (lf 5903651740395191353366) (lf 3547567) (lf 3547567))) (node (node (lf 6375858207) (lf 1080973870792310856) (lf 6375858207) (lf 6375858207)) (node (lf 12953559197) (lf 819754095341912116) (lf 12953559197) (lf 12953559197)) (node (lf 1153045214564843680) (lf 6272613635771236352008) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3309873) (lf 7305676349792728727578) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122313) (lf 3457393) (lf 8191291208715307974694) (lf 1122313)) (node (lf 99517413499013) (lf 100063611633688) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 1026920777712959542) (lf 1630279) (lf 1630279)) (node (lf 1974509) (lf 7453151215494289850380) (lf 1974509) (lf 1974509))) (node (node (lf 10805715085) (lf 85770967138332) (lf 10805715085) (lf 10805715085)) (node (lf 6936768500368374268044) (lf 7896026204447548293148) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 129756332376260) (lf 1035933474525855808) (lf 129756332376260) (lf 129756332376260)) (node (lf 2023603) (lf 7674566191972782178324) (lf 2023603) (lf 2023603))) (node (node (lf 1261025489527685128) (lf 100062672109579) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12148170899) (lf 8486322023603420708908) (lf 12148170899) (lf 12148170899)) (node (lf 14967038151) (lf 7231754255613330292744) (lf 14967038151) (lf 14967038151)) (node (lf 3260687) (lf 6272631657866327261206) (lf 3260687) (lf 3260687))) (node (node (lf 53330676293663) (lf 123154362990688) (lf 53330676293663) (lf 53330676293663)) (node (lf 4228309039) (lf 864790091615698996) (lf 4228309039) (lf 4228309039)) (node (lf 195719848542276) (lf 7674584199774221926408) (lf 195719848542276) (lf 195719848542276)) (node (lf 3309887) (lf 8191102054232423186464) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 548899) (lf 3457353) (lf 1044942876427452448) (lf 548899)) (node (lf 1008894837821505680) (lf 131950456012912) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 106115691323553) (lf 8486529193584326639668) (lf 106115691323553) (lf 106115691323553)) (node (lf 65427854647335) (lf 8781415865796572561416) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 9887580933094851559428) (lf 3539327) (lf 7453376415266868084784) (lf 9887580933094851559428)) (node (lf 15637815463) (lf 109959216431128) (lf 15637815463) (lf 15637815463)) (node (lf 1646665) (lf 109958276907066) (lf 1646665) (lf 1646665)) (node (lf 7449927727) (lf 7010483400919983849484) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013707411) (lf 900814492534374444) (lf 12013707411) (lf 12013707411)) (node (lf 16040468655) (lf 8486367050803601473564) (lf 16040468655) (lf 16040468655)) (node (lf 13893198023) (lf 109959216709704) (lf 13893198023) (lf 13893198023)) (node (lf 25233924214) (lf 7231916391796985692180) (lf 25233924214) (lf 25233924214))) (node (node (lf 2214830093) (lf 131948912001035) (lf 2214830093) (lf 2214830093)) (node (lf 65424633159703) (lf 8265042159511796252716) (lf 65424633159703) (lf 65424633159703)) (node (lf 23354671132) (lf 1044916486537379848) (lf 23354671132) (lf 23354671132)) (node (lf 3293467) (lf 8781442895090918227990) (lf 3293467) (lf 3293467)))) (node (node (node (lf 872488965) (lf 3178845) (lf 7305703376888051138596) (lf 872488965)) (node (lf 15235063971) (lf 810742494416699416) (lf 15235063971) (lf 15235063971)) (node (lf 6644359235) (lf 1080963973643714614) (lf 6644359235) (lf 6644359235)) (node (lf 135805726941351) (lf 7674728314962298044424) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 81605370723245044590002182) (lf 94567328481304) (lf 1071984267414585406) (lf 81605370723245044590002182)) (node (lf 90067113590792198824411146) (lf 126450951569432) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13490512009) (lf 125352379449402) (lf 13490512009) (lf 13490512009)) (node (lf 202317723467824) (lf 7674728317161321299980) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 12147990677) (lf 900818890580885556) (lf 12147990677) (lf 12147990677)) (node (lf 11216124826914795126800) (lf 1008892085552283676) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14027448521) (lf 1080981566367072342) (lf 14027448521) (lf 14027448521)) (node (lf 3187075) (lf 7674737328758622568468) (lf 3187075) (lf 3187075))) (node (node (lf 846763051944411276) (lf 1080969471201902603) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953510069) (lf 1026915280154820652) (lf 12953510069) (lf 12953510069)) (node (lf 6510338081) (lf 5903651732698609958920) (lf 6510338081) (lf 6510338081)) (node (lf 3195179) (lf 1044957169407737878) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074183301) (lf 3457383) (lf 1044939578295173158) (lf 11074183301)) (node (lf 10773348923200854310916) (lf 1035926877187244056) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1614019) (lf 900819989085880374) (lf 1614019) (lf 1614019)) (node (lf 16175145189) (lf 8781650052977196253192) (lf 16175145189) (lf 16175145189))) (node (node (lf 1187857) (lf 125353386082328) (lf 1044957172628963398) (lf 1187857)) (node (lf 1351106279510409228) (lf 6715425576528734748700) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1695947) (lf 963875880487796800) (lf 1695947) (lf 1695947)) (node (lf 9445818464107210014896) (lf 6493947549655459119124) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 819742003734659206) (lf 98965107179572) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16174686353) (lf 7896017206044386557996) (lf 16174686353) (lf 16174686353)) (node (lf 1761367) (lf 126451891126374) (lf 1761367) (lf 1761367)) (node (lf 3227913) (lf 8781343815899115896854) (lf 3227913) (lf 3227913))) (node (node (lf 14966595743) (lf 1026938371845161046) (lf 14966595743) (lf 14966595743)) (node (lf 864795044384964764) (lf 900818886352912436) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 6778806339) (lf 7305631303900850290696) (lf 6778806339) (lf 6778806339)) (node (lf 3473717) (lf 7305793443383040573466) (lf 3473717) (lf 3473717)))) (node (node (node (lf 79791760533807327459983364) (lf 3252619) (lf 7305703380186586021930) (lf 79791760533807327459983364)) (node (lf 56628540137507) (lf 123151745237016) (lf 56628540137507) (lf 56628540137507)) (node (lf 56630151028807) (lf 8855473083357955145782) (lf 56630151028807) (lf 56630151028807)) (node (lf 1941677) (lf 8781316788803793485836) (lf 1941677) (lf 1941677))) (node (node (lf 14026940553) (lf 963856091224653852) (lf 14026940553) (lf 14026940553)) (node (lf 8707709974640019669132) (lf 819740901202378780) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 129756332327052) (lf 105561170198592) (lf 129756332327052) (lf 129756332327052)) (node (lf 991351) (lf 6125057704176870785044) (lf 991351) (lf 991351))) (node (node (lf 10404098780955983101962) (lf 100063611633675) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1482805) (lf 900814488306401324) (lf 1482805) (lf 1482805)) (node (lf 14430036119) (lf 8190984947447971807240) (lf 14430036119) (lf 14430036119)) (node (lf 3195157) (lf 7674584207470803320854) (lf 3195157) (lf 3195157))) (node (node (lf 53330676293661) (lf 125351439925259) (lf 53330676293661) (lf 53330676293661)) (node (lf 105565935550638) (lf 8265042163909842763828) (lf 105565935550638) (lf 105565935550638)) (node (lf 195719848296484) (lf 6272640657369000624136) (lf 195719848296484) (lf 195719848296484)) (node (lf 3440961) (lf 8781415878990712094752) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 8191246169420499304480) (lf 1204357)) (node (lf 1008911880453062800) (lf 810733698323546136) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 106115557105825) (lf 1035926877456089140) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407277777123) (lf 7674638242969750470664) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 11611021453) (lf 9060171787) (lf 8781541988576371720240) (lf 11611021453)) (node (lf 11879620745) (lf 117654858416152) (lf 11879620745) (lf 11879620745)) (node (lf 44535120437257) (lf 1026938369496236090) (lf 44535120437257) (lf 44535120437257)) (node (lf 131957436235982) (lf 7674566187574735667212) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 801725406134829203) (lf 1026915282100977708) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 12819226791) (lf 7896107269240841109532) (lf 12819226791) (lf 12819226791)) (node (lf 16040714439) (lf 1008923971389489238) (lf 16040714439) (lf 16040714439)) (node (lf 1941693) (lf 1044931880505704468) (lf 1941693) (lf 1941693))) (node (node (lf 88521223397517) (lf 9329115194) (lf 88521223397517) (lf 88521223397517)) (node (lf 12282388647) (lf 900814491527741484) (lf 12282388647) (lf 12282388647)) (node (lf 6510338127) (lf 6051207670890045292552) (lf 6510338127) (lf 6510338127)) (node (lf 3244321) (lf 8781505945485701529622) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1409392645) (lf 3342687) (lf 8781505953182282924068) (lf 1409392645)) (node (lf 12013887651) (lf 900814488306286616) (lf 12013887651) (lf 12013887651)) (node (lf 13624729795) (lf 8265006136212335362102) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394278) (lf 7453376393276635529224) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1433745) (lf 100064618266648) (lf 8781541999571487998020) (lf 1433745)) (node (lf 783720904639398026) (lf 8053932056) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912455598217) (lf 131948912394298) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507192074449) (lf 6051207677487115059220) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 47830433718291) (lf 1008905281637974068) (lf 47830433718291) (lf 47830433718291)) (node (lf 132503030849709) (lf 8855464061865049227292) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101206729) (lf 1026943868396666976) (lf 15101206729) (lf 15101206729)) (node (lf 3285391) (lf 7674755343157132083220) (lf 3285391) (lf 3285391))) (node (node (lf 2214846487) (lf 105562445381696) (lf 2214846487) (lf 2214846487)) (node (lf 12886393012) (lf 8855473077860397006892) (lf 12886393012) (lf 12886393012)) (node (lf 15101321425) (lf 7305604282303086018568) (lf 15101321425) (lf 15101321425)) (node (lf 3391789) (lf 7010483408616565243930) (lf 3391789) (lf 3391789)))) (node (node (node (lf 73735) (lf 3441003) (lf 8191237165519779430438) (lf 73735)) (node (lf 15369281699) (lf 100059450884120) (lf 15369281699) (lf 15369281699)) (node (lf 15369576645) (lf 8855401025763917086774) (lf 15369576645) (lf 15369576645)) (node (lf 61030076801099) (lf 5903624713299868942348) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 5435957261) (lf 131950455947288) (lf 1071984268622544976) (lf 5435957261)) (node (lf 130303739125925) (lf 8264952078723155656732) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027415693) (lf 8486511185782886891584) (lf 14027415693) (lf 14027415693)) (node (lf 9445818463007429755056) (lf 6051252713483388846100) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 7896026205551422750854) (lf 864791188308672523) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3691421747) (lf 810742498040643628) (lf 3691421747) (lf 3691421747)) (node (lf 65427317907527) (lf 5534653800828964536328) (lf 65427317907527) (lf 65427317907527)) (node (lf 3178765) (lf 7010483406417541988374) (lf 3178765) (lf 3178765))) (node (node (lf 12819095703) (lf 1080981567373705302) (lf 12819095703) (lf 12819095703)) (node (lf 4362592315) (lf 98963160514612) (lf 4362592315) (lf 4362592315)) (node (lf 7181459523) (lf 1044923083607244808) (lf 7181459523) (lf 7181459523)) (node (lf 3408183) (lf 7010501426313609642016) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13490069641) (lf 3449251) (lf 7305793452179133595690) (lf 13490069641)) (node (lf 10847144912192639614982) (lf 131948912001048) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98530627489893313900199942) (lf 1080963974181027894) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129856929871) (lf 6272568601973985820684) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 7674638256168252833928) (lf 85769020735495) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3288719399) (lf 900805692213379100) (lf 3288719399) (lf 3288719399)) (node (lf 6376005711) (lf 963880278534307912) (lf 6376005711) (lf 6376005711)) (node (lf 974951) (lf 6272640663966070390804) (lf 974951) (lf 974951))) (node (node (lf 10537361555) (lf 117653516009479) (lf 10537361555) (lf 10537361555)) (node (lf 1387137825643986964) (lf 94565114003500) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1108007568553853078) (lf 5682263782215928414216) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3227927) (lf 7231871356900223533078) (lf 3227927) (lf 3227927))) (node (node (lf 87045020344130017658339344) (lf 1080989264223535204) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 105015575691422) (lf 8855337974269622157364) (lf 105015575691422) (lf 105015575691422)) (node (lf 128108474179749) (lf 7305658325498614562824) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178821) (lf 7674638256163890004000) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 548869) (lf 3162439) (lf 8191210140623480274976) (lf 548869)) (node (lf 123705863954589) (lf 126452897874022) (lf 123705863954589) (lf 123705863954589)) (node (lf 1441187619047604256) (lf 8855401024664405458996) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1062975421309026468) (lf 8781397851398063046664) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 614411) (lf 3219847) (lf 7305766433879904206896) (lf 614411)) (node (lf 12282355879) (lf 1026926274868150296) (lf 12282355879) (lf 12282355879)) (node (lf 127007083520195) (lf 1035933474257109050) (lf 127007083520195) (lf 127007083520195)) (node (lf 7584210991) (lf 7674521151578461880332) (lf 7584210991) (lf 7584210991))) (node (node (lf 5570207763) (lf 85769960259595) (lf 5570207763) (lf 5570207763)) (node (lf 7449468971) (lf 85769020981276) (lf 7449468971) (lf 7449468971)) (node (lf 6375989319) (lf 1008916275747618888) (lf 6375989319) (lf 6375989319)) (node (lf 7986667575) (lf 7674593213570546450452) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143888236557) (lf 123154631229498) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685058197) (lf 8265006130714777223212) (lf 12685058197) (lf 12685058197)) (node (lf 15034138824) (lf 6493920521460625080328) (lf 15034138824) (lf 15034138824)) (node (lf 3424537) (lf 6494019608349008805910) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1204363) (lf 3211601) (lf 1044949473497317408) (lf 1204363)) (node (lf 6644080675) (lf 963856087935844376) (lf 6644080675) (lf 6644080675)) (node (lf 9445602264933595480224) (lf 1080962874669400116) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407277777063) (lf 7305766411889671651336) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 253969) (lf 125353386082315) (lf 1044942878440718398) (lf 253969)) (node (lf 1450121) (lf 123152416636952) (lf 1450121) (lf 1450121)) (node (lf 114912455614661) (lf 1035951066443415610) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407076245678) (lf 1044926382410612748) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 29139004497941) (lf 94566053412875) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737416622125) (lf 8412679153700431380508) (lf 35737416622125) (lf 35737416622125)) (node (lf 62128917192777) (lf 8855464093750886432854) (lf 62128917192777) (lf 62128917192777)) (node (lf 210014640521278) (lf 7305793440084505690132) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 88521223348365) (lf 963875882702389312) (lf 88521223348365) (lf 88521223348365)) (node (lf 12282290327) (lf 963864886311043116) (lf 12282290327) (lf 12282290327)) (node (lf 15101321423) (lf 7231799291609604079624) (lf 15101321423) (lf 15101321423)) (node (lf 3162407) (lf 8781532967083465801750) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630814725) (lf 3391845) (lf 8781541981979301953572) (lf 4630814725)) (node (lf 55528357404707) (lf 1080958476085461016) (lf 55528357404707) (lf 55528357404707)) (node (lf 55530236715075) (lf 864791192066850870) (lf 55530236715075) (lf 55530236715075)) (node (lf 132506789404901) (lf 7674755336560062316552) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1302663) (lf 109955994812423) (lf 1044957172494745668) (lf 1302663)) (node (lf 26941055131685) (lf 7379472334386467536924) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027399305) (lf 8412616123096857378880) (lf 14027399305) (lf 14027399305)) (node (lf 132507057856721) (lf 7231799298206673846292) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 84022336846697872777953286) (lf 1035926879402246196) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879686289) (lf 1080949679992946716) (lf 11879686289) (lf 11879686289)) (node (lf 16174948497) (lf 1035953265735155812) (lf 16174948497) (lf 16174948497)) (node (lf 3449251) (lf 8781587009179482718228) (lf 3449251) (lf 3449251))) (node (node (lf 6375596059) (lf 1026930675263766600) (lf 6375596059) (lf 6375596059)) (node (lf 1414162721943142426) (lf 7379517383576880857140) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101206689) (lf 8781343808202534502408) (lf 15101206689) (lf 15101206689)) (node (lf 3211569) (lf 7305649328194964455450) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1237127) (lf 3375473) (lf 8191246172719034187814) (lf 1237127)) (node (lf 12148056197) (lf 1035927976698888216) (lf 12148056197) (lf 12148056197)) (node (lf 1876165) (lf 8855446061760190873654) (lf 1876165) (lf 1876165)) (node (lf 1630361895557480490) (lf 7010429357724455305228) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 5436088337) (lf 774704906874748956) (lf 5436088337) (lf 5436088337)) (node (lf 130304007577741) (lf 819740897981153308) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027366541) (lf 1026926275271098432) (lf 14027366541) (lf 14027366541)) (node (lf 679987) (lf 7231844334202947633172) (lf 679987) (lf 679987))) (node (node (lf 10330320810210796666888) (lf 1008906381149601846) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 3691405347) (lf 7379517379178834346028) (lf 3691405347) (lf 3691405347)) (node (lf 12618104422856248672278) (lf 6272523563778688778248) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3162383) (lf 1044923084546768918) (lf 3162383) (lf 3162383))) (node (node (lf 18144022470681) (lf 123154362876000) (lf 18144022470681) (lf 18144022470681)) (node (lf 4362592287) (lf 8265006135112823734324) (lf 4362592287) (lf 4362592287)) (node (lf 15504007331) (lf 7231862342004387381256) (lf 15504007331) (lf 15504007331)) (node (lf 3440955) (lf 7231871362397781671968) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548875) (lf 3293511) (lf 7453367399271520305184) (lf 548875)) (node (lf 123708011454621) (lf 9060679786) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953575601) (lf 1008905279691817012) (lf 12953575601) (lf 12953575601)) (node (lf 61029808365607) (lf 7674611221371986198536) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1663115) (lf 3408255) (lf 7674728336952530599984) (lf 1663115)) (node (lf 8486322024707295297670) (lf 1008916274136809496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466154191170060422) (lf 1008916274136809530) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449960527) (lf 7010456379322219577356) (lf 7449960527) (lf 7449960527))) (node (node (lf 5570256915) (lf 94567060160556) (lf 5570256915) (lf 5570256915)) (node (lf 11879702699) (lf 7896071240443822080028) (lf 11879702699) (lf 11879702699)) (node (lf 14027448519) (lf 1035937872572366920) (lf 14027448519) (lf 14027448519)) (node (lf 135805122822326) (lf 6494019607249497178132) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1946378253) (lf 126450682773515) (lf 1946378253) (lf 1946378253)) (node (lf 34638307680295) (lf 8855301941074556616748) (lf 34638307680295) (lf 34638307680295)) (node (lf 14899822746) (lf 7453151213295266594824) (lf 14899822746) (lf 14899822746)) (node (lf 3195163) (lf 7231916392896497319958) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597587) (lf 3359063) (lf 7305658340891777351716) (lf 1597587)) (node (lf 11208532131) (lf 85769020735512) (lf 11208532131) (lf 11208532131)) (node (lf 6644342851) (lf 1026920777309962294) (lf 6644342851) (lf 6644342851)) (node (lf 131407143526567) (lf 8781505937789120135176) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 385055) (lf 9060679691) (lf 1044946176975650878) (lf 385055)) (node (lf 1400875) (lf 125351439925272) (lf 1400875) (lf 1400875)) (node (lf 128107132035271) (lf 1035953265466703930) (lf 128107132035271) (lf 128107132035271)) (node (lf 202317723713584) (lf 7305766414088694906892) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10537312403) (lf 98965106671668) (lf 10537312403) (lf 10537312403)) (node (lf 62125695672337) (lf 963856090218020892) (lf 62125695672337) (lf 62125695672337)) (node (lf 12396716465226540187664) (lf 1035945570093285462) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 17248821441) (lf 1044942875622146068) (lf 17248821441) (lf 17248821441))) (node (node (lf 720662262378037388) (lf 1035933476472012864) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105015642742935) (lf 8855446056262632734764) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008928926440472734) (lf 8191029983444245594120) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3309863) (lf 1044943975268007958) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221568645) (lf 3359079) (lf 7231916401692590342182) (lf 13221568645)) (node (lf 55528357404677) (lf 963869282075574296) (lf 55528357404677) (lf 55528357404677)) (node (lf 13490495683) (lf 8486403093894271664182) (lf 13490495683) (lf 13490495683)) (node (lf 16175145191) (lf 1044949471886704648) (lf 16175145191) (lf 16175145191))) (node (node (lf 1695903) (lf 123151744958471) (lf 1044946177512521798) (lf 1695903)) (node (lf 1351106279510458404) (lf 774704904928591900) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1486230763019452426) (lf 8265105220901695832128) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 132506789224625) (lf 8191029990041315360788) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 100615985488019) (lf 98963160465419) (lf 100615985488019) (lf 100615985488019)) (node (lf 132503030833297) (lf 810742494819418156) (lf 132503030833297) (lf 132503030833297)) (node (lf 1522263958621798418) (lf 125352379498596) (lf 1522263958621798418) (lf 1522263958621798418)) (node (lf 3383707) (lf 7231817313704694988822) (lf 3383707) (lf 3383707))) (node (node (lf 10805829787) (lf 109960223457352) (lf 10805829787) (lf 10805829787)) (node (lf 12685058221) (lf 8855256909476329340980) (lf 12685058221) (lf 12685058221)) (node (lf 1859683) (lf 6493974564656153624584) (lf 1859683) (lf 1859683)) (node (lf 3375413) (lf 7231916395095520575514) (lf 3375413) (lf 3375413)))) (node (node (node (lf 40133852209157) (lf 3482023) (lf 1044949473899970598) (lf 40133852209157)) (node (lf 125906229502117) (lf 105557411708952) (lf 125906229502117) (lf 125906229502117)) (node (lf 47833655337027) (lf 8855464076158700388406) (lf 47833655337027) (lf 47833655337027)) (node (lf 16175177901) (lf 7674512144379207122956) (lf 16175177901) (lf 16175177901))) (node (node (lf 11879456909) (lf 85765799510027) (lf 11879456909) (lf 11879456909)) (node (lf 8707709976289488486564) (lf 8264961085922410414108) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114362766885004) (lf 8855473088855513284672) (lf 114362766885004) (lf 114362766885004)) (node (lf 1859763) (lf 8191075026037589147668) (lf 1859763) (lf 1859763))) (node (node (lf 1261025489527668744) (lf 1080963975187660854) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12282388643) (lf 819749697295401004) (lf 12282388643) (lf 12282388643)) (node (lf 16577716439) (lf 7305541231908302716936) (lf 16577716439) (lf 16577716439)) (node (lf 3293455) (lf 6493992586751244533782) (lf 3293455) (lf 3293455))) (node (node (lf 18143888220177) (lf 123153356161035) (lf 18143888220177) (lf 18143888220177)) (node (lf 4228309023) (lf 8855301945472603127860) (lf 4228309023) (lf 4228309023)) (node (lf 195719848542244) (lf 8191093033839028895752) (lf 195719848542244) (lf 195719848542244)) (node (lf 3350935) (lf 1044926383752790048) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490121) (lf 8781532972581023940640) (lf 77978150488493595035746308)) (node (lf 1008911880453079196) (lf 131949449314315) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 141300197744801) (lf 1026919678201331764) (lf 141300197744801) (lf 141300197744801)) (node (lf 13208400242012121219142) (lf 7231916385199915925512) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 9887652990688889487364) (lf 9059893259) (lf 7674737344151785357360) (lf 9887652990688889487364)) (node (lf 1368201) (lf 1008923970718318616) (lf 1368201) (lf 1368201)) (node (lf 44535120453701) (lf 1080973869248479290) (lf 44535120453701) (lf 44535120453701)) (node (lf 110620845065368920025317422) (lf 7231844329804901122060) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10403111059) (lf 963864887317676076) (lf 10403111059) (lf 10403111059)) (node (lf 11745452199) (lf 864776897476165660) (lf 11745452199) (lf 11745452199)) (node (lf 14966972619) (lf 1080973869785677896) (lf 14966972619) (lf 14966972619)) (node (lf 3080313) (lf 7305703368091958116372) (lf 3080313) (lf 3080313))) (node (node (lf 1946329101) (lf 131950724382778) (lf 1946329101) (lf 1946329101)) (node (lf 11437512784544503578662) (lf 8412616112101741101100) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1826911) (lf 8781316786604770230280) (lf 1826911) (lf 1826911)) (node (lf 3391773) (lf 7305766419586253045782) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409359877) (lf 3277149) (lf 7305766427282834440228) (lf 1409359877)) (node (lf 11476983971) (lf 819749693805658136) (lf 11476983971) (lf 11476983971)) (node (lf 13356277955) (lf 100063611666486) (lf 13356277955) (lf 13356277955)) (node (lf 131407143297191) (lf 8191237149027105013768) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187979) (lf 98959536357383) (lf 7674737355146901635140) (lf 1187979)) (node (lf 90068884478223274941366282) (lf 1080990361923141656) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595147913) (lf 126450951569466) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507192107241) (lf 7674737324360576057356) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12147925125) (lf 900818890849321012) (lf 12147925125) (lf 12147925125)) (node (lf 11216124835161333678096) (lf 8855446047466539712540) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 15101206735) (lf 8486529217773582450784) (lf 15101206735) (lf 15101206735)) (node (lf 3195139) (lf 8191246162823429537812) (lf 3195139) (lf 3195139))) (node (node (lf 846764701413179532) (lf 1080969473014235200) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1499317) (lf 8855464070661142249516) (lf 1499317) (lf 1499317)) (node (lf 53332689952801) (lf 6125012661583527231496) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244331) (lf 1071984264730230806) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221798021) (lf 3506535) (lf 8781505954281794551846) (lf 13221798021)) (node (lf 10773348927598900822020) (lf 98963160465432) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15369543875) (lf 8412679167994082541622) (lf 15369543875) (lf 15369543875)) (node (lf 15638241481) (lf 1071984263790706696) (lf 15638241481) (lf 15638241481))) (node (node (lf 1140957193) (lf 125353654517784) (lf 1071984267951456326) (lf 1140957193)) (node (lf 97318390292645) (lf 810733698726395932) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663171) (lf 8855401031261475225664) (lf 1663171) (lf 1663171)) (node (lf 8892402629997261095088) (lf 7010456383720266088468) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 963857191810515078) (lf 98964099989515) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 132504104607889) (lf 8264952087519248678956) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232641470535) (lf 1080990362460094566) (lf 52232641470535) (lf 52232641470535)) (node (lf 3260681) (lf 6051252714582900473878) (lf 3260681) (lf 3260681))) (node (node (lf 10671579287) (lf 1026938372113596502) (lf 10671579287) (lf 10671579287)) (node (lf 1564735) (lf 1008905279020417076) (lf 1564735) (lf 1564735)) (node (lf 6778806307) (lf 7453205256490795139080) (lf 6778806307) (lf 6778806307)) (node (lf 3506485) (lf 7453376403172240179226) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9740205138888510980100) (lf 3375481) (lf 7305766430581369323562) (lf 9740205138888510980100)) (node (lf 56628540203047) (lf 125351036928024) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687899719) (lf 1035927977907241014) (lf 56630687899719) (lf 56630687899719)) (node (lf 1957999) (lf 5903633720499123699724) (lf 1957999) (lf 1957999))) (node (node (lf 11879587985) (lf 1008892087498440732) (lf 11879587985) (lf 11879587985)) (node (lf 8707709976289488437388) (lf 8855256896282189807644) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1695823) (lf 1080969471739166784) (lf 1695823) (lf 1695823)) (node (lf 8121147495) (lf 6493992585651732906004) (lf 8121147495) (lf 8121147495))) (node (node (lf 10404224882845061103626) (lf 105557411708939) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 29140480991253) (lf 1008900880973905964) (lf 29140480991253) (lf 29140480991253)) (node (lf 16577650839) (lf 1044912088490803208) (lf 16577650839) (lf 16577650839)) (node (lf 3227925) (lf 8191093041535610290198) (lf 3227925) (lf 3227925))) (node (node (lf 35736342700049) (lf 1080989262411497479) (lf 35736342700049) (lf 35736342700049)) (node (lf 105565935550622) (lf 8412616116499787612212) (lf 105565935550622) (lf 105565935550622)) (node (lf 128108474425541) (lf 6494001586253917896712) (lf 128108474425541) (lf 128108474425541)) (node (lf 3473729) (lf 7010555469509138186272) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335429) (lf 3260747) (lf 1044943975939096608) (lf 1335429)) (node (lf 1335331) (lf 819740897712504856) (lf 1335331) (lf 1335331)) (node (lf 12953460897) (lf 8855473082258443518004) (lf 12953460897) (lf 12953460897)) (node (lf 128108608643271) (lf 8191147077034557440008) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 10537246853) (lf 105562176487435) (lf 8191291214212866113584) (lf 10537246853)) (node (lf 15637815461) (lf 1080981565829988376) (lf 15637815461) (lf 15637815461)) (node (lf 1477224663142154308) (lf 1035945568885194810) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 131957436235950) (lf 8191075021639542636556) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1220629) (lf 1026915282369413164) (lf 1220629) (lf 1220629)) (node (lf 16040452263) (lf 8412616103305648078876) (lf 16040452263) (lf 16040452263)) (node (lf 16040845519) (lf 8855446079352376918102) (lf 16040845519) (lf 16040845519)) (node (lf 17181802684) (lf 8781442893991406600212) (lf 17181802684) (lf 17181802684))) (node (node (lf 103914654638235) (lf 900825483422728199) (lf 103914654638235) (lf 103914654638235)) (node (lf 12282388631) (lf 8265105209906579554348) (lf 12282388631) (lf 12282388631)) (node (lf 6376054863) (lf 6124994647185017716744) (lf 6376054863) (lf 6376054863)) (node (lf 3277089) (lf 7305793441184017317910) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2483134469) (lf 3440993) (lf 7305793448880598712356) (lf 2483134469)) (node (lf 15235113123) (lf 1008900880973791256) (lf 15235113123) (lf 15235113123)) (node (lf 15235342531) (lf 8412580088802280210486) (lf 15235342531) (lf 15235342531)) (node (lf 8781695141208057757862) (lf 7674737322161552801800) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1695889) (lf 3892510727) (lf 1044946177378304068) (lf 1695889)) (node (lf 95669055742090) (lf 131949449314328) (lf 95669055742090) (lf 95669055742090)) (node (lf 15638012101) (lf 8053932090) (lf 15638012101) (lf 15638012101)) (node (lf 132507192074417) (lf 6124994653782087483412) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 30238650343447) (lf 1008905279020367883) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953460911) (lf 1026906485001322524) (lf 12953460911) (lf 12953460911)) (node (lf 16174948553) (lf 1035951066711900256) (lf 16174948553) (lf 16174948553)) (node (lf 3293443) (lf 1044946174157078548) (lf 3293443) (lf 3293443))) (node (node (lf 4228128799) (lf 963880277192015879) (lf 4228128799) (lf 4228128799)) (node (lf 34638576050203) (lf 1035922480349102124) (lf 34638576050203) (lf 34638576050203)) (node (lf 17248821471) (lf 7453178234893030866952) (lf 17248821471) (lf 17248821471)) (node (lf 3440941) (lf 7231844337501482516506) (lf 3440941) (lf 3440941)))) (node (node (node (lf 188423) (lf 3457387) (lf 1044942876830105638) (lf 188423)) (node (lf 125905692565667) (lf 864791188308672536) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490495621) (lf 963870383869182006) (lf 13490495621) (lf 13490495621)) (node (lf 61030076604459) (lf 6051198665889813790732) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 2214731785) (lf 131950724382744) (lf 1071984269562069086) (lf 2214731785)) (node (lf 103915460059277) (lf 8412526031313100505116) (lf 103915460059277) (lf 103915460059277)) (node (lf 15906463941) (lf 1008911876761583680) (lf 15906463941) (lf 15906463941)) (node (lf 974947) (lf 6125039689778361270292) (lf 974947) (lf 974947))) (node (node (lf 18143619768341) (lf 900819985864507399) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959857203) (lf 8855247897879028072492) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 5682227753418909384712) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195149) (lf 7231844335302459260950) (lf 3195149) (lf 3195149))) (node (node (lf 14966579351) (lf 117656804851798) (lf 14966579351) (lf 14966579351)) (node (lf 35738356211759) (lf 1080962874132086836) (lf 35738356211759) (lf 35738356211759)) (node (lf 15504023779) (lf 8781370829800298774536) (lf 15504023779) (lf 15504023779)) (node (lf 3424567) (lf 7231862355198526914592) (lf 3424567) (lf 3424567)))) (node (node (node (lf 900799099506311300) (lf 3473785) (lf 1044942877098541098) (lf 900799099506311300)) (node (lf 10847144912193109417990) (lf 8053538840) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98531217785703672605851654) (lf 900825483422728250) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584211047) (lf 6493929530858903093260) (lf 7584211047) (lf 7584211047))) (node (node (lf 1204243) (lf 85769020735499) (lf 1204243) (lf 1204243)) (node (lf 4228259887) (lf 963856087936090140) (lf 4228259887) (lf 4228259887)) (node (lf 7449747535) (lf 8855401035659521736776) (lf 7449747535) (lf 7449747535)) (node (lf 974935) (lf 6494001592850987663380) (lf 974935) (lf 974935))) (node (node (lf 10671579283) (lf 117656804573242) (lf 10671579283) (lf 10671579283)) (node (lf 169328347742228) (lf 1080958476085575724) (lf 169328347742228) (lf 169328347742228)) (node (lf 1843415) (lf 5903624711100845686792) (lf 1843415) (lf 1843415)) (node (lf 3277079) (lf 7305658333195195957270) (lf 3277079) (lf 3277079))) (node (node (lf 87046200935750735069642768) (lf 125353386246244) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1581121) (lf 900818889574252596) (lf 1581121) (lf 1581121)) (node (lf 130307497435301) (lf 7453232278088559411208) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195205) (lf 8191147090228696973344) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p40391 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46a68d480b4a4b30c0c8bb52579012206e443881aa4ab023418780d2a4a7017405a8767110a1d4403b8005245549461a780d2a49f221c40d84cea357107c10d480b816a46ac0a4476b816a1d9c3b5888510ea1d444058075000e11f2924c0b50ece1dac44288750ea2202c924847ca49b209429647a78f4e19fc65e47a78f4e32e2925c0690622034a922c1c501064912297c6ab0a5d49260038076a48f0e4c8c5524582120e4c8ee5243871a0ff2920c035012d48fe19b912122ed48ee27c805d086248ea91ec05d2477126c23f52398606478a3b8c771016948de05a8767110a1d4403b523580ba058c0a452338cbe134a918c885104a14ba917c767016945be8b78336a45b126c296522ba2f609ea914c1350aa521ce44488730dd1489e04987638ec61eba911c05d244548963aa87c880f3017403c5223807201ca910c16301be0bf48c5521f80ba466a8dbc401066d462e02e91b710761ebc13c8011000a462a8dbc05d0eb21e048db51a9a35209fa90ec77d0f211ce600b80b50e721cda3ddc83b0f75207e046881ea4370c5435342d784620b5a90cc06703be15c40ab480190ea200290bc23105e5485608891e890231fbc40851c7a38e02d2909c76901691cf61df80b50e7a05ca908c3150da5451e0469146a41f47fc20442d7811a0b5c160520da3c207f2905c7550ec148260ec920786260fe215ac085056948160ec83b2a4070f742015201911e1f9644487e48f73218c3dc476390761d8a8ffc87b0fe91d063a0882aa28f08dc18b82c28e7f20ec39f47e3a28e1f8a43dc87d10f51dbe3b780b4a3fb0d7c1bd51fb880645368a687e2a3e3090c8f85159a2b20de28fcc5430db147de37f85990e4d47d61af8378a3e707641fe51f186f21f643fd888321d547be37a91d2a3db0d941f483c2a34303b48d0515786be0f0c8ab87e2a3d7144c06951a581d646928b4c0bb018245a28f4c06703ba0e8c0aa51db86be476a8f3c2b7016a1ce43da47b3910a1eca8f2c2290c260a028f1c0b5235245da3d5c8750f5547863ce875590ea1d528b8c06122e1477e0b181fca3bb017c05a91ab0299476e1bc823b0785476644687e2a3af02041668096a3ab0de48e9d1590e254746025911aa2e300dc039475f910e1d7a445d17106691d3e3a7888b0e4d473e8778844a37f02140308229237e0adc3d488870f6946a68d487aaa39b01848df51cb8376061c8e4c0b5012a471e3b388850eb94696044804901491e9e33d8cb68e8b20443a0c0b50e8a1dc239ac7a70f5e1cd43a08751101e46928e2c76b016946968d28076a38721d440551c18f5e20ec40751bf845209ea8dec1a7042546ee218855f090946e607c85c7043546de0398003028d46d6049833323671d7c8d8c8870f8d46be047850d01a546b68d580b4a34f469c05a477d90ea1df28d5c77d235321d43b551a78eda445c0a347cd8e821f328d2c00708fd468e22b8600a34302240d39168a33f22143bc519d80be00e406f8163233701cc8b6c0b522da1d428ccc8630f25465e1d083fca30f461c3d351958386051a8c9c8850f4d1e3e443878e903f08c41614807910a201a39ec78f0e73221c3b4400982ea1e3c3c987390e7a1da440f80b50012133a8c8c79310c6207a8c7c0b50ed21ce43c78174a31b04440aa477f8efe218c3d6518b828e01cc8c4c779230f22143a85185910e1dd28bcc08d22f1460e1d183fca3031d043d7517f841e17328bec88f10b7222442d517b8f5e02d43a0876ea2f30c6415f5177845209e28bac6570c0145ce1999171816a45be3e2916d910a1d9a8b5c2a30c0d45a602880a490db02ec05e83fc8e931d24436513d8b2e1732879c4670c011f8629084ec87ef1bd487943f587ee03341fa474d8e9a1f8211dd13d0fc508e611c823b0de1459e8b1914aa2cb1bd48af9163a2ae222a8b0c6f70e21457e37a8726a27344e43f1515d86be456e38a837b22b321e43e8c8890fa11d1e43d87470fea100a8abc74f10ee1c528aac3d10e3d45060f0914107f1454e08f837aa2a31bd438a514fa22200c28a6c74f0fe1452e3808726a29307ec20251478e9e1fc42025145880a0e648a1c7f10fb722343ed514181a216ba3e9c7d3080a1d1c3fa513f911644f644687cea2770d741bd478982860e623a5c74b0f1144e64468876a26f1d1c3ef8398905f2234417435790fa1f4a1a1c3570686034a89ac02d005e17a2899c7070286159a898c33103ee1022897c317057944b6338846709d91ff622580170ffa2214399512b8e461ab4894c88b111a219a893c87b10fa20fa892c70107c60e5a16dc31905790aee11882db0575448e2bd811ca2431e9c44287c4a23f0f2c38f511d817e033c10a511b80ca03c403f5119901a445e431877ea22b1234314c61f0c521bc2889c0c5019600c2888c233046a1bc2887c06b0a2a122a886c51f01a5442e078821d80ca130403f4217843a02ec10b51098a2215222e5c5cb0e3d441e397871e894f143c03584a7086e1232880c50f2201441603280f5097a01fa881c50f0962122a880c4b10a9143fe1e9871ea1fb0f3438f50fb86360afa87cc7130bde43de43c88479112211a87ac6750e3d43ce389872521e321dc877c88d111543b637c8714a1d71bec38a50e98e2a1b841bc50e7865a1ad2872c36507b20f02871c237062e0a3a870c477093d) (ReplayFast.packedGroup 6 0x21bc88c814c87e30bfc200876f0fda0fc2986d26100e93a6e9868dd701ae3a6a986c0df01b235c2985c5ab0b154c260eb811703014c1e33a84f2a60b02fc05e86a2a607046c0c05301880206fc90652ff83920e4c0a352fd8ae2057297dc113039e066c0c052f981b61dec97bc75f012d46f63a8807685cf03dc17391bca5eb1cfc13d50d983c216ba866c0a30365432e86684fd0a0e432a866d0d909f64332979c02f022a124c319c62d0c661bc2978c5e90de11ae635c835885cf46841738424a5db0b9c97652ef83a6084a976c66d06b14bae21f86f0a5d3204423e473d810a0c1439e5187a30e09ea212c425083a1c7a973c50f09194b9620a92aca5c7088491192e1a30e09e2964d2c904f94b7e255848ca5bb1d4427e8818a5b7019c0ee80d28833106438f52d980aa04441c48138a5af450c20152d5881e0fca955c3030452021403091c50f564aaa969c78123024962938c06724e11b2636886c90e3d05ce1df81c502e54b4618981e124d54b3e336871ea21b0784886522184460adc9108254a59b10ac23e529783ba019c94b52cb82ae00bc245479b83fe02543af879aa53b147c94e510d86424432964d1c1090547868f081fea58f15b428d848aa58b0d7c1e052c38a1e122a365c6cb0d8e1c7a960c0bd01760fe295fc75125190bae17582e90e3d4af6209871ea57715b424552b9a486216295bc55f02994ad60168270a5670784917477783fe1ddc3ce521d829248740ba52b18ae2056a957c43709254ab60e983f8a55709e4954c38d07e54a9e2aa860b09254a968888270a547461c92c52a18eaa01da94fc5c90e3d4a7619086a4a5170ffc10d42f18a7a4a2a176c2f10e3a0bb2941c53f0db949d619083f8a4db06ac0525245a4b21dfc8ca524187fe0fca91fc75500e51dd601b877500e51dde3bb812aa47b462403952358ff2101221dc43b0de148ce0399189232948be19083faa4571f6c3e752218f461eda8f2c2fd236b036c01f82cd2369471e0b19194a37f01440d39282a3771eac13c51b7a38211fa004c087001146d604091b48f5f02043d751a98102471a8cec0612455455e03091a8a22b1bec8ab488d80d64452444c2fd247d1cd60318734910f06f48ce488585fe46da43ec087246521d6184924490e3018c8f2486f8a0646ea432c1bd24e9218e035926c90bf06f491a4859837a488242ac4fb2479214e0409240909f0c0c8df407780ba01da039c05d00e501d602e807482e7020c0b9427980c209e204bc081012d0ade04282b682eb020c0ba4177810605da240c063090111fe031847e81270204049447d80c611f2242c0630909120e031848284fb018413e428180c20a0213fc06104fd053602f814c8293017c0a4414b80be052a0a3c05f028d133e04384ce89a3021c26840958102025204cc08101310ae604282b889a7021c269484990fa214a418c87d1061204e43e88128fbf21f43ef478790fa1e1a421c87d10911ef644487bc8f2f22243cb473b90ea1cea3d1c8750f451dde43a8776903322149174733910a1cca3fdc88510311fe63fd87f88fd71fec3f547d98ff61f623e1c7fb0f851e2e3fd878a9083210c4204833908620ca40bc843102d212e437885e907b21bc42a481590de205241dc86f10951ba644686e89073223442c47ef911a213a2a7c7ef0a9d20de3f7883c90571fbc41548058fde201241ac83b10c91e9641d87a48e87218c3a1482d90c620e23cfc8630f3d1cde44387368fff221c3ff47a1910e1e82374c8710dd1165641a85948e8720dc2ca454f905a153a00bc743002d1cee39d80168e6f1cdc00b47338e66005a906c0df00ba483294dc3bf038a0c141f8525980c249628cac10900be465292ec50f24b944be046912e85b7023416d42bb811a0aea881c06b2205440607a9100851f01a414742c3811a0b0a15ec08d05790afe04682be85830234160448d80d612320aac06702a9056e033815a82bb019c0ae407f80ca01fa052c08901490566033815882af019c0ab418181160602247c06b091d12460358490891701ac245510f887a443a885c04f2215438e03490e2a53313a438f5297864247aa8b8c0e5020605940c2803722e14a56338871ea527019c0e88154a41b4834039518d83a2019c8c65291806e4a3e0709171a2e21dd63a988870eea04aa3e0c86f0f814a360709170a5171cac36e528988461c7c33883bb04e14a0e0768089014a084c9418675250f0f2c17752858e5e447a941c0ed0112029410a82130cea0ba48835281879e49fe33a82eea3630bfc072840106651ed68d887b4a4fb1cbc93dc3cb21e949e633a84eca4ef1af492f522783aa170410a47b98b82085a249c06b09251e4e3dc87928fdb20ec3f648238fde208a8bbc53f09d91e36442878c8f5f0bf406d91770592489a39fc0170e7e1eba93ac10102be051a939c08b03b649aa938c1d101a543ee04690faa20b013c882516f86361a9a05ac0b50d5645ba13dc06104f51db63b680b4a4df00fc8e5c0d9239549b607d850f01a549ae07d92698a22034a8e3d1c7012d499e57383e315f5499619f80d2a4c70d0406947798cb21b723b9c779110a1dcc0955231810a47723b3c0b524621d9a930c8070ea1497e2e38548a47f017491f525d80d212bc3158490a49f10c43b4c0b5249e1da292dc089011e13c2919c4312465)) (q (ReplayFast.packedGroup 6 0x52262e885eca7f34fe438b48e78e3e031c05c8065004600649a3841b07960f34052818111ce521e4748d7f1ab6061c6be48e991d235840c58db491d306440c28d5e91cf241447488e70e2e119c43c88f9108e521612685f4844f089c21a8043002e204424254838196031c2d75481912e202aa37d46f12cd51fe3e991fca8fb01946ca5315802a001498a547b80ce01946d854799f5e058c80f547780ca3772506c66d141951d63358600a8e719b4a33547180d651c424d849d1e4d51c603580651b1a125c6c5546f8a4e25ba09dc13f02761ce2a36c06b00ca4354a35c49b1ca551a6339871ea8cf234429388dca8cb488c3a882771031518e9ad9364a8c3489419a512b8dfa19fc895545f85021dfc0a6545da8b21c7aa2dc0c70172086c1e68214a8b3032c05c866d0a91515e03380651b5e376c0af8d92a8ab019c0328daf072638aa86fd0d50c26437aa26d44d0e3d514e1f1914b28a3100ca27c7f91129513600c80250ce219d4138536987a64da2a25c0672893058c0b28ed0a88f058c0b28ecca88b236446484771199510e03580690bbe1902a00c0cb01725002406c757101a126c23e800700e951068c4814aa87f0bf48ce47358e6a09ea8a2c1c3038a45128a1d143080950f611092a1861609ea075c52d254220a2024c04901d601faa1dc4f91003133c22588011039444e889848ca87314742464835817e02f435348218602036c8e2469789a61a5c41a8820a86f070c084814ca86b017c0e5876ea86703b40ce80a4a863110437846db86060a0236bc6d70e321b6aa17c1a1268550b60e4814ca6171354985521d838604240c2815f243950ae0fd820d841a1c5aa14c171099a163aa13c8390f9d509610885450b99508e2668660a84321e4a0fc8470bd9507638686f0a837174c2f654198b164d842be54178cc245f439146498bbe19224c7c98f06f5505638c85c509e9504e33d935f8ba64d7c330541186da04c41c5540f8ba6211441c8660a81b19e42ec866088cb0f4c33a80a305e5114e22984650061502e1f18404a813174c2f7935ba6b62132a03c089011a19cc13782f4a80b09841765187a30e01daa01c82f0acd19263248600a8031af42a453ffa1de1c929fec6770e494fee1348602a7f321e43e891fca7d319b49f453f78bde4fd641d87d4a7e70d74093837aa7e3022404581b4a7cb0f34044808b27c94fbe1ab91f4a7db0fa41fb53eb90f21f448fa53e9811e02242a184f0a7cf174c2f753e5841e06ca9f1c7070f11187630e86f09d2b0f3c74a53d98cde0bca89bc84b0fd13a5613082f49d1f02240458e951d1d3b9637d93e29d2b4f64772818b1d293ef689b88909d1f3a3c7de53e387321d3638a874d11054f862a484f0a7bf023c0458590a7bb48ac1cc53db8df60d941ec91449daf022404581b29d2706440c28e929d1f3b5c0c88e8ea7b306140c38e66a7af1b7c3718564847b08f411f86f0a7ab021417d876ea7a717042d753d180c2088439952df886e4b7a9e7c5050862184c24253cd8c26120a9e5c10910154f26043850310314f1e18481cd23894f1606d80e51ac14f0e1108252a78307640c053bf8dfa1c929dec0f703a6034a9ddc4df0e3d4ee607b81d501a54ede28e8490a76b10541f953b3883e104484353b18212070c02f9213238a477439b87ab08f20a02874c4050fe61fd43e8887b21d10136026807ea75f174c87c53ad8bea4eae87b87128af315e497553a983a615fc10d53a78ba617ca9d2c6af27471d2443f53a1841a43aa9cfc6710cb54e762e885d918d94c36986847ca73703e40768e6ea62713ec24d931309054e6617e83011e194e5e20881d3017a0fea9cac637051d4e4e21b84eea72348fc3b0538f8ce2180291ed23d02914e361518e4ea717023418c80d2a713136473653878202042472d53858e6e1d4a9c1c0730ea61d7c429480b80be202a9c0c05700614dfe2f2870b0de14df6216842b21291ed617d83330f6a0ad29bdc6710c0d4de617d8223058e0ada8d9d1b306694dde3558336a6eb075c08b815ca6e715b49b8c51b09214d8628a93609d9f3b3c2b68ec8a35b06f48d6814aa6df076418c83f2a6db17042c6536b86ae1fd283dc2b10cf641ea8b3c3e922cd4da605181b6a6cf0c4c1fe53658ba217ba504c67b0e4925264a48a08a6c7173c3335361887a12329afc5ed108621729aec66b0db94d6e3ec8378a6b321e48a8498f8dca17b24a4d15110f21f944a4898ea6af0f741e253558ca618029a9c4670aa54d46386857ca69f1cb41a986d4a69b1cac38f534b8b2e1c8a9a4c35d07c60e629a3c3c90e3d4d162338606a687044c0c053418fce0d5c8fe49b18b2e16324b5c67b0cc925260418085078e47b41e2835f12d60f744a483b513614cfe18c83f8a67b21e438a533b8e5a1c7a99cc4450bd94cde0998552a66b178c2f08030a667021c0428664a4a30cf49284207840e1732998c715041b47fc2024207841a081c069532f826a0e2a168c32d05a11f0e3e182d2a65b0d7c1e3532b810e021499153298e224c9e43d885ca64b21ec38a53238ba6199a990c31923e54c7e030880f238646048e2800d04f54c76043850510314c6e04480ed01a54c6638e84eca62f10dc254848aa62b11fc989d26100ed4c469888da5039a36ba988c1c9039638aa987c1d501f249a288cc05f0abe) (q (ReplayFast.packedGroup 6 0x3bce22285529dd722bc034806b1e060c2c0338ec90b76221c3458a0e9dc300e4034806b1e060c2c0338ec91e6a016c38b8881108216ec0b181bd0b26488c3a88753263a1d7c79980951dab13747354ed380d652723e4c227092a12644918f2b08ce1f24765c2a31df51f2674d80691e0e00e40338ecd05fa3b2c1ff87c91da60eec4874ed38e2e220442085bb288e06f42c9920c8f930ffc07082c50cea0f2c199871f0f92108c3aa8eed288e01ca765c0691e0e0bf4070822100ce3b340638ec11dda511c0de88592446491c1c687511e46464c917827b0c263d1a760c0c70172086a74dc2a91e35248e06580b90a92500449180691e023cc4309830b0a121aa406480251d363ca421886970cbe0b0c7884e9b80d23c043678f1501c23cc418586a90192009426e86cb1cd2020476082bd1e220b248e6876310a5248e36786a909b2139c36589231d9639b47a080810a123a6a765c0870a023a6e760945b1d353b0606380b900b6008c16283d30796060410c8ec11dc6399478f8ed5006a0c2c8e54ec180ce016c07082fd11160cd43e3875f10a639740de8e589247031c05c806900ce016c0118eff1d7e3c1473080e12732140401a8923058a0f4c1e591a9030208640e181bd1f75248e0348f0d1e0a032401282bd1dfa0b2432f89229d37019c02d8e9b1da63c7c7798f411cea038417e8163037a021c280803523353a6e033806500b614247608e9b1dd63b2c78c8e6d02c606f4040803529413b06309830b0a120324033805b004a021c21886970cbe0af47608e631e1e3b8401a80d702c606f4a50c0730eaa2082a4fc1ad014952761518ef89d233a447e0818b1d313a460c881851d2152662e99420942b1b9c3708564844f089c46dc4950b0d089e294849d044e149c035806711b62854a4c85511f3e526e0b1900ca933031c05c8a0da8b6086c211929514193b3e85188751fa9285646d8529093a089c29380c7017201ac0338ecf292e516c10d8423293205847d78a151f3d5266113852911b6019c7679497018e02e410d842328b61274293806b28e23ce450aca150bf61c7a767c16502c63b3aa4bc06b00ce3d840b08ee8942b031c05c945b0436108c506c71f13f319b45068a1513f2174ca49d4210e2d236e2949493093a238c38b8879108e236aa4ac6f50e45236e2a9846711aa17b42e988daa927047c471871710f21f442c988b1026a22e48fe88c0a35b0e4c18491aca92301940358087010638f42c48dbc8a5301ac113806500d237f40338da90a4614a424a80c70172161c2aa85b91baa085410d84111c4e07241c9830910ea36f40ce819b1ade3634040810123b9520e034806b00ca37f40338da9026a06b40d0871f1b7a1cb435d808302120ef4722838d0616477247cc675014613d2366c7450909089e47c85270d9a125c24d85230a5212541139466a8db104410d4227915a285438b88810e9651b41138586a8db01a403380651b3e369c0b6846703d6196c15482a30c16368c6da8d9c844f285438b88810e9621e4423822728ab16e40b7518f8cb60aa4151860b1c2e379c6dac221287d089e2aa88ad00b6047c080855308ce196c4fc85f50bda182c11348f98a4e1b3450a871710f2211c24b849b018e02e4032947b1c7215446ca846713f2519c0af94770436108c2f688e70ba62832366c5230d9a126c03284971c7215446ca946d29061554a3d80c7017236d4396821b11f136d6a36948300ca126c24b8e390cda51ec2a88d950aaa1c7ca2d88f9a8ee057c24d8065092e38e42a88d9528f651b406380b911f251dca2d821b28e6108c38f48f9837a040490e81491b8a1dec2c4881b291a392a366c4950b0e14a4291849b11f21cb435d86cd1b6a463c06380b900d2019c032805b1c06367c7038df70b120c046ff80870862133c4118771037a086c6e5518fa8aa16248c754558192031c035806700ca39542be86130e1a1c241fd945512d1463e2aa918ea903021c927518f818e02e4032821b0b72377c6eb8431279e38ce92b84ce9b8f0f748af4db58a52148c24d849711f21cb435d80cb018e02e4034806700ca16342d785551b6a37ec6d38e3b1b760c2c10d94909b6b155406380b900ce019402d8551043638cc6e3830b1b6a366c6bd8d990206061404181bb231d36d67198065292236d46be81bd0202057ca4054918192031c032805b010604240e188752796484c8ee878f071a05d41fd81f31ba1371e03380651b66371c6cb921d1bbd38ce034806700ca367c6db8d83243a372a47cc4970936148c294849511f2019471b80671b4e01a46fd80c9018e154c2c385551c6636ec43a8e250cda1c7ca47c40b07f138ce03280691bf6008c00c85891c6610c4267881d23864f3c71d86b70e3e0e1c0d18138a91b10c42674dcd83864f2a490c2a90db1247620583fa92170e1c1e683bc91f319b424b849b0a42032403280250e3e23e41e983d1057a0aa4151864f0caa1b64485890f0e2e21e4423891d1b9a38241658d690b7206ac6e7491d9242522448e4dcd859a0b1c6b381ab0b723732487c92512aa09344ff490b80ca379403280691bc219dc4858879111e1c5c50386150e45242e032802507a6032415e8de307a21f44a46890b23ea243aa46c2c91ac606ac2dc8dc8a9171f441bc48f98b26241438b846710f223e4423864f11f6) (ReplayFast.packedGroup 6 0x19741138495019602e4035806900ca1b343c38e3f0a9251642c38555107e243c75186cb1b6e18fc46c81fb135d3a8e034806b00ca37f40338da90192008c00c8025070e04e41de83d303460e3415e8dbd1c1a4b4ca1b490f80ca01ac06585b10172125471f85490046006475181391e3e0a8c3658655094637a41e98815121e21fc8b04f1f80d601947214ea3819616c405c84950a92019403583870d96390a41fc02300321cb4368c71f268e0f3409c46cd8da21974113898d107e184c366498d892a032c05c8065131a15249c68dec931b1254032898d0b0e395c7278e07a8b236de06580c900d201940118019004a1b14360871f070e04e41e9890b0e1a0ab413894430d4d2636032898d00ca50041518df2907f01a40328e0505463782366c509044e19743c386d1092a032c05c806506161b3441f854913191b362848677044e19743c3849500d601a4033806500b636c431f81bd0aa2161c46c88a91c7215540fc842b0d9920fe032883f131b0a8c6f6483f8616019c032805b0046006436786cb070e04e40d6890b071a0a8c327827f1b3a37946b188a90f5606f441046d18cba089c36887878b7620fc3c3816f10f6226638b88e28da3090c32e8495019602e40348065113215244c686d10d8a0ab26bcc06900ca15446fd46d1892a2264a2c80cb017215246bc86d100d2019402d802300321c7c1c38139034606b47028e571b8a35dc284830b010649ba6bcc06904860194156498d892a032c05c865d1132152411394010d9e1b2c1c3806900ca016c011801902720f4c0d181ad0caa193c751890f008e1c5c43c87d1131a11d46bc8d651c0e37dc7a38db69af3019c032805b0c2636cc7118d79037a0bf40728f1d859a46a24c6c94723fa2632751c13507a6243c723c717094a205e40b8880913301941138e4d0aa238d421580471c9e22646e0c0ad05523872056c06700ca36b40de80691c02088407280ad0f91226603280810106225c6b98dc103e6068444c47c985fa016c909876f287e1cdc8c086150c22042c08682790dd204ec43b871111c502b603480651c020bf40338dad00b602b423a850104f6391c3d48737021216246e0465d844e125403480670cba1f242a88f1d1e3e126474b80df1d46416c7d0822102c6488c44b87510552464c84782fd110e11d413d4ea38072032c06480b900d2016c0118019004a1524a0086cf0d960e1c09c81ad12160f4c0d1838d057a3ca48308fc91d46413c2848f478602020c8e54f2980ce3ca47c790731f9e058c9224f298442037c033805b05fa216413c92e31f4e3e248c081eb0a124f5274bc0390aa201a4033802300323ca475a945928021b3c36589f1070e405c7f38ff91ebe04e4284830b044203840d6890b03463a5c1c68fbf01024ec275ac0c7017201a4808905b1d82085420f8eb49e53032c06380b900d21524808905b05523b0410a8eb5834e423c1ff818323ca3ad278fc5870aaa032c06380b900d601a478f8f290a92419480d82a91d8208540d3909707fe060c7a0d1e51d6d3ca60358f29203619b44f84f298072161c2aa806b00ce008c00c94590d9e1b2c4f883871ec23fec09c81ad1216068c74c838d1f820b3497c94369e3f00e4064806b00d2019c0118019004a037c78f8f290d9e1b2c1c38139030606b448583d303460e3415e8f311efe3f2c0b192329e6301ac033805b1e623a0c7c887af1f153cc606f816310b248cc7e84f2981be01ac0338fab02c6238c91187170ea219543278877233e235446c885f0ba21bdc085810d0dd13c7e06f80cb017201ac03480670a9241947d5822102c6238c911889711ba1c5c3a882a910fe464c84b874905fa221c13d86810d593c7632e84950f92089c78e849905463c5606580b900d601a4033802300323dcc821902f0a92516436786cb13e240d41c38f151fc13c7632e84950aa21f2411380cb01723c7c8208f1d0a9251644f88fde9e3f0a8c3e44f1d819602e40348067004600647b89041205a152436786cb20660e1c78ac85902720e344854f11899e3c3e40d87a89e1b0c249234f058b262412780c64f0a911f2632e82270f923b4e034806b0c7e19dc24a80cb0172019c2a88f0109321a5c82f90c30a92516436289f121263b4c80a4f0180d201ac31f8677019602e403390d320d23ebc2a494590d8a27c484d901f1da7038417e8163037a491c1fb88e28f93089c3e48ed29dfb51644f84ed3892a01ac8699459019602e42a480671f5e01a4834805b0b0e15544f8901f01be058c46c88e3112e458437b887721de457c391869323591f2632e8227092a032c05c806900ce016c24c86970f92417c86185870a9251642aa89f1202a037c0b188d911c6225c3098475235a0fda4f8cec128b64cea3e4c5510cb91a5e2a88fa48cbb089c24a80cb017201a43e48ed309323d147858f491e5e1524a2c84d909ce1aa479f8e73010e1404218803501ae38cc77e8f4b0616184c34b8a070cba1c5c43c8467108e17b44f84efd80ce3b440348f0b1dd71b143608f1d0e3e0bf4775945b1de13bae02d944b037a466a770c7d106fd38ce21885010196031c30585af0aaa38cc2424ed38f92190e0358f388c7f190c375863e8f93089c24a80cb017201ac3e48f350a92500479d8ed300d63cd43678f1701c23b843278a071dd620fc4098efb893e)))) (q (q (ReplayFast.packedGroup 6 0x156c861871110fe21dc3a4822b086a0c2c17e90c50d621adc46e498d8df2126c388887910ee211c41793d70bda19c446a474580d6154434bd00d093640421cac3950d2e126c2a890c10b8e404a34bc06b0d2d0e5603583950d2f154485c439581be08b403480670afe1544466889711c6431c7d1905d08ee11cc37c855b0e2221dc115843505fa0aa4848422d8aa201ac033822d093642e47cf85c1293508b611690c11f4217040b19010845b16f42e38fa302c6404a056c2450cba27b411680ad13ca1bdc3888879108e0e5424d8499092a019c2a888d10d2e0a8c3a28fa12082058c75a4745819602e401180190a921b2c32a838713c624f409c85d11b2617c234bc551019602e403390c30d2e1524a2c81630c2b27c480a43958cba08b405689e508ee274c1228495019602e40348065072a15447028e390c26125c30a8e56872b19744f680ad13ca1bdc38888810e9621e43e8822d114a091424a80cb017201a403288d102d605bc1ca84970e8a38042a486cb070e24f48fe89828e8b125c23a8471092a0194309898d008e3704a0087451c99370611081bd019602e40328e510a921b3c71180e50f911d1624a8065280237021cac9ed13ca1bdc388887721de35e43098722815b09142a8865d048a08b43a2839513da229424a806700ca23440568d791b4e381c71a84fb0c9e27a4295871711021d2c0b781bd0c96463a719c3870e3d381e06580b91e0102b624a82450b0e01ac03387090afa1974468822d0e8a0e544f6864f0e2e22043a5816f0c9627b44f4871710fe1d2406580b9092a15242158497114a01944f1844905461ad40568dec8e8b0e5424a80cb017201ac03480650c7e15442c38e39092e18567278e070a910e5624d8ed30aa2126424d8495019602e4033864f0a923e8446881631d2e0a8c820422d8c2a09141ca865d00d6019c468822d13c61d14335865513e251e23a2c8d113da125406580b90a9227a438b887f0e9238cc06580b9092a152446880c700d6019c24e8f9f02c619c480684f5034e0852116c8d100e227b445284950196031c05c806b00d2019c3a2854913d21c5c43c887f108e1d24719849d0a4a42ec82c8f9f0bda0aa40b185d1045a4234806943f0436072420890a29c67031c05c806b00d2019c7d590d320ca1ad40b182a320363c5410a821b0306069c1ff8f408e8b234424a806b00ce1d147d790bb02c6127480f8efd21a51d164f6864f13ca1bdc388887721de19b441f87451351364e126890f87a6246a3a2c7270c870f744c14615848a0e5432e849500d6019c0328da911a2161c2aa8e430c2a190c33689f1107e375475189a9037a07dc365871f03e238fc27a86bb11ee391427f94828c8701ac0328e4300d237f40338da913da229424a80cb017215244f4865b1c7e14ac292860b05460aa438b8de91c322204110943f0e9606f40b7461580d601944f684951c86032c05c86550a9227a471f871710fe19c441e82a30552192c3038e1913ca173c35586f70c2d0e562a882458c2a091403580651b1a0e5479a8f3928e2019c76480691e06197406380b911a2058c77482a305520854a2d821b1df23c5c0c183ff0846479438f84eb1cd51856122806b00ca36341ca8f35093a038ca38806500d636340338ec91e6e1704774816300d23c0c471889700b615fc23388cd11aa1be4388887910ee211c41793d70aca17c42a5854d007208849c29222872b01ac1228f370b7a197412286430a42125406580b90a92193c4f289ed0dee1c4443f88151df5091632e8495019602e40348067048a126c24c83951e8a3cbc7858ed11e9216f4452854928b213642738f3f1ce61404719803501ae279430984339dd63d2a1cac2450932197424a83951246126c06380b900d2019c7668f0711a2058c776821b08220ee4791839312cd0e5612284990936019c2bf83950b7a170477680df288e01a478380671d9a233444b88e308ee156c2b184730e2221dc115843506160c241fb43959e863cb4125c4d90b15091632e80651b2610cc2aa856f0afe01940348d8300ce35ec063805b114a23444f687451b2251f427d89ff121e3ca43c3876f1b2e1f348c083950c2a11c438888810e9605bc1548d87054636041228221135209e4200838d245e3622122c8a500b60ffc1dc83bb0666259c49e8245049604ea1cac8a5072a2792794c0c70172019407380e91afe46ac6c3490f80ce01946bd80c7017207240de8d8928da35fa1cac06513fe01a46c180671af6016c3c383951b2e0d6c30e443380ca364c24a858700ca01a46c180671af617046bf81bd0b7a3644a38947d09f6125c073843308ee156c2b1890f13fe10d46dbc081010e356c2708d8e93ff01940348d8305fa0aa46c3490f80ca01a46c18221045a08ac6c0884510ee17f42f8871113fd10d60de919c845708b411586e8886701940348d8300ce35ec02d88a313be1e1c1fb8309072647148ee91c30026042c08684850c2a18443664395a38a470c2428013086a10cc8ee83950d991e1e309830b238a470c2428013086a10cc8ee839507221b3638886e910ed197603285b1044e19743668d910e8b125406580b928b2152403280691b06019c6bd806b1b1a016c2c3855513e2154c6bf84d909ce06f46c78d5b010e140406c947d0d9e50046c38d9727321d149e746cd8b62) (q (ReplayFast.packedGroup 6 0x171c7688e591d76070441082a91d85208603380651af6035c01a8ed100d23afc02d8d9305463af2219c8e700ca17f424a8445015a019c219855f1af63b344918ed08867239c05685fd0a0e1254222806900ce208421989231d9a3c1c0e58d971cde138479e843105523c6c0438e9b85fa038402d8efb238a01bc8e187c91b6f1214008827523b9365e24a84451246202474d441988421062404c0d7006a01a4783805b1b263b2a219c8210a0e032c05c806900ce3d147858ed109ca1364273854903963cfc7398087006a035c40493cf0865202606b808700d23c2c064805b004a20248e1875f238a214c18182c5057a3c4a410c0650a0e019c6c88d7b1b6e136427381cb1b1e356c6ca80cb0172152403280691b06016ca0086cf1b2e361c9e791c31041239e23388e68e831d042984a0d80ca01a46c1822113fe019c6bd81cb233a1aa406580c900ca182c33f86a51b2d239e2fe849b00ca36544ff80ad00ce35ec2af81cb00d2360c283849511ce2834354852b0cb6182c151931f1b021214110800f233928360328d9513fe019c6bd81cb00b627e43368a0d1afe039c2988825279220646c7808109c2356a506c1e513e215fc46689df02de1e2c441871693f327a42bf89dc91cf17f4032849b088a02b406380b90b6216dc29389f91afe086c21188e68bfb111405680c7017201ac77e85511e6a17f42d885b70a4e283477445fd80d601946c68f391e82019c76481cb09fa038c0348f03092a016c79b91c50ee21e8c3d5882b0bfa14c4354865b0c160a8c13d82211df117f62f585fd1df200e41108257110e09e41ba8ee9071a0e4c1de84111e413d1e4438ef89e87088413c4f4180d201ac78182fd05523c5a79bc06b0102021c73584e11e653cb615890e49e5319fc30b4f1580d6019c375857c9e0319fc1f193be9dfb02b42cb824a9df7038417e881910161d4400180729dd719d41ac4ed3804600641e783d302713a8e309943c9d2f08a48ce4e53a7ea17d2724c303239938de070806b00d240bc7528039059a4e0a719c1c9248d388e8d488b30282245a708c2fd037a016c1c9840104f2227c8bd41a9804600641c381a90271383e30988d89c1706046de47c78f421f1a6e0c66f0e3d364e17e8221059a364a6ddc0b90032527a6c9d1a9012e11d43b087ab04f526361f98e268da301a403282fd05f637d21cac0c900ca009416282bd045a358c1638d66848b1bec8e9913a845b0b241668de2821b27744d1832d122d042e1658e08815b02b41228065045a042c2de85c70b8a376c7298065021a0aa470f410d80ce01946d781bd0046006407283950aa238dc08686d0925f1b1c41f439580ca01a470180c900b6008c00c80250aa238dc086871f070e04e41de818307a606b41c68d75057a01043d78e10821b01940348e0305fa01ac72080c900b6009426d867509d2392415e8d750a02384402082c92351042e116824500ca042c0868e4d092e154471b410d848a02b4116810b092a17042df810d092e35e427d839500020014497855100ce019402d80230032369c6e9871f037a039c1c3874502720c0c48591c5071a46ea497c00109f6019c03285511c72369c6e981bd01ce24ba1cac06700ca0e542a88e391b4e374c0de80e70cbb13ec032865d1c160214497c6710cda463a32ec0c900ca009415e86730cde0b848c780811ad90e5632e871f072a1d160648065004600640128387027215441e982bd1c15197603285511c710e5632e82a90729197627d80e90c1f38cc1148303010a019c0328023003204e42a8871f1b4e068c4858dbb071a4ec21cac0650aa2385a086c0ad0b7e091411680c900d2019402d8023003200947008e4f0aa238d4086871f070e04e40c183d3121606b415e838d1ae6383c02082a90f5e3872086c10b045a019412280ad1c9e154471a842b0afe019c6d685c11bb206f40348e010192009433a82bd05520a8c7078e1d1bda021411482c701ca011c3e48473122d042e116806b00ca38fc116806500d602b472085c11baa039c0338da9037a01a46fe805b0b4a52441ca89df0dea454443c887721de1c9c3918309072613fc8ee91c50022042c08687ab10e6183c140439580ca08b403580671b5201a46fe80ad1c8217046ea81bd01ce390c2d283950192031c0a1865d12e60ee44dc82a91c321004358c3f91c4d1976032822d00d6019c6d480691bfa09140568e410b8237540de80e70b4a0e542a88e310df21c4443c88770fa243bc4178a150aca152c032806b1c8601a46fe865d05fa0aa470c465d8e4e019403580671b5204f4122865d00ca01ac720949101ce1c8c27f806500d6019c6d481bd00d237f402d8819238a1e6435883891bd2011c110873a8d63019403580671b5206f401180190272060c10083dd06f624ba1cac05b112e238c46686f922a221dc877882f0e4e1c8c2b28309072613fc2a691a6845b02b4122806b00d2019c116849d093215fc1ca90d120ca3eac2e0901b01be058c0de88e3119a1be4388887721de3c34393439580d6019c2de85c70b8a3eb480e816311c6233437c871110f221dc3e8882f142a162c26d871f070e0dec45c422d848a02b41ca85bd0b8216fc3a2822d0afe154446688e30df21ac438f83871172457446046b191c61be444b80df00d601a4033898d216e3e8482d847708e6) (ReplayFast.packedGroup 6 0x491c1c683f31e413a6606480230032009438f83871da604e46dd82a90306068c48582bd071a3cc2707c0c900d6016c0118019004a3ba480f871f070e3b4c09c8dbb0552060c4858e991ff60af41c687af1fe120fe45381450aba10cc0568597092a032c05c806b0a9220fc70389f1203d381e4738552907f229c24a8145104200ec2ae80ad0382037c035806700b620fc7648f3902c63d04a008f3b0a1601cc3a893c910323ccc0408ed4907f032c05c85490b2e01ac03388e71f5e058c41f49f98346163241fc8d100d6019c2c3883f118a15f40fa870d116204d41de48a7828a208424e855d086602b42cb84950192031c03580671e6a3eac86981cb05460aa484b88a70b0e3c542be86070e121c3432d883f13e20fec80d90a912470e4c42c48a785fa0384033806b1f56032406381a9203617340b188590e5e491c1c683fb215106a60d4929e8d8f058c2ced1e100e50b769a689f0828b208424e855d015a12542ce81450452088436380c900d60094840904505ba0af2363c0c900d600941518675057a40c22cec06b00ce3b2479a8f3909b622ac7a08f331dd2021c28182a31e8d0516410803b093a1574056849500d6019c02d8023003216747d790d30396516445585b1203e037c0b1889700e61d4c3ab87a10f3e07fc0c181390afe0dd41c483b7119a411445e814504ae111c39b459d904200ec24e855d015a1254064806b00ce009415182a91246167436384db0cea19c427482bd0cb6229c30589f91f223fec83a90950396037c1818503233927e6035806701c20bf413d87a9232646043af875100e627e47b991d71d0527e6a1a81630a0640622cec7190b2e01ac033805b1f56425c80d85cd0396058c2c3889711a215542ce8efa9247208424e855d092a01ac4559043212e208424e80670aba01ac24a88ab1f5600ec056859701c20bf4336939f0c16192c13d87a923021d7c45394350a06432c27191d71d6d22ae2e39458914f22bc453871710f2216c99588aa9043157421980ad092a02e4035806900ce3c9c7cf90590396208485b80e309fa42ec49189f9201a06a42e4871f1c0e3a6c154866d211a0bf4707827904f60e4c30590a30cb6104433993a902193a6e03580691d364162703c0ad086615740358f271042248c85b89f9201a17240d4871f217613f407180671f3e072c03490591c0e050c154908d05fa383c13c8e9b84420a8c81f4e0f80d601a482c82fd00b61eac8c091c527aa020483e8eb305c24682703c4330aba01ac0338f9f015a15642b08f271042248c85b89f9201a17240d4871f09fa072c034905911c61c4443b822b0cda225c03590bb01c601a482c849505524234a1f86710c16196a4fcc06b217642dc0338f9f0b2e07940b188e30b9a1cbc39582a9118a2374846892f8d5610041fb492380d642dc27e80e300ce3e7c24a85870aaa248c34b85b702c62342491c06b00d241640338f9f018e02e410d82150822066c767482180d610cc2ae8f27015a165c24a882111ce01ac85d48218866157403580671f3e171c80681630a42127c30ac81511c621fc38b455d8c2a1574038849b093202b4283843300d2019c4918fa120b6430c0e5855f0afe228c15182a91041248e30a855d093210cc03385c712463b1c0b18ee6924718542e285c70a8616c42ae807100de126421980ad00460064491855f02c64054497871f070e3b4c2bf89f902720aa448b83cd1ff20cb44d1492f893210cc30a85c70aba058c80a80691fce02b42af81cb0a0e136c807808708620aa474d8ff89247141c034806700b63df47d28f5f0382248c2748e8105460aa47b88d931f1d248e03380691efa016c01180190e3e0e1c76981391b760aa40d18e811f1e3d3c04082fd239518562ae849b093210cc0568597092a019c491861502c63e844738fa48c2b031c05c86151d6a404482081a90436108c1c4944c8c2b032c05c854928b21854473c0cb0172152449785868abb02b424a84330932126c2ae855f0396141c2cb88cd11ce15fc44b806900b6248c703905b21863bec154908e9c0f233444b806b00d2016c497905f1df6424c362863f1c1e4322497c06b00ce15f449786cb0e1a0e1c1de49239e56248c79748e78866126424d80cb01721254056855d0abe3aec2a490c30b2e233478a8e0711cd3aee2bf88cc9c0f01ac03387090af9157628380cb017201a40338fa11efa3e9444b88e31c0e152446e87170b8e21fc43b8f5f0e92037c0e08ebb0c1615fc466855d0aae08aca1f86b49d7715fca224e0780ce01a47be85430d7a3e9c3098e0711b12086820908f04422082473c4950cb60a8c9bd48219d3611c4a1f480985fa184c454919c8867154421945fd80ce01940e081cb1b3510ce056859711ce10cc1258f44886702b42fe88e7086620842af84451012129440a887f1b2f1c5c2bf89de901302b42fe88e7086620842af81cb0a0e01a415488091b2e139c2708f071e363cf404384311d35365e034805b1cde398473284d90b8e39b472e808702c63bea404c5071042072c154855f00d2016c04080d7101213642e382a31d763bfc7718ef71b2e058c911946528813aee06b8035010201a402d8ebb02c63bec0398ef50ea60b3497b4ebb80d2016c76f8d931db9365e02d8ee31e323bdc0b1886f24c2488a404c8091e3520860338ecd09ce))) (q (ReplayFast.packedGroup 6 0x2b4032806b00ce36a40af85210c2a128a219c91d1c4d05163888817094104ee2aa88da8217162c26c8552815b12540358065015a165c2198145021604ec2ae8d8d11ce3c7a2aec49500ca157471c84950aba141c06580b928b21524034806700ca016c0118019085636546d8855f13e2072c6ee8e050d621b143608e2105fa1c7c1c388a7027235dc0d180810082472c6e246b180d601a4032863f1cae016c185861313ca23644548485238607e48e2455d8b2e381a09dc433028a06a408580ad0b2e1254035806900ce019402d813b0b0e17f42ae857d0e121ac43a28e451bfa38fc285830b01ce16dc45289e50cfe1d023a2c433028a06a424a80ad0b2e01ac033810b0b0e15f438486b1027615742aa85fd00d201942838d7d0e8a125c2db8dfb1c76184c4f2474580d2019402d8e011ca2184c4f288d9140e22a40fc87868d63032c06486a68abb01ac03282e79ba6376424b8dd4835301ac0328e431c72125c727413b815a165c033814500ca10cc50680c7021602e410d8411262208540d38183083e0ffc03482a30276141c173855d035235e424b8e008abb35cc24b8d6c85cf385c24b8e1c8353020402d82fd01b60e548b9413b80d601a40328dfd1c3235bc8f28de88217051421980ad0192031c035806700ca016c012855d021604ec7188dd51b5236342e381a9039638fc17384fd1ade390c02080dd0552386417e91a9058a0b2432ec2bd1c1904ee24a80c700ce019409d8d8b1b4e374c0e585c7035238d41738e391ada037432e413b80ca1ac42e38ddd02760aa46e7413b80ca019c35885c71b36157c6bf8ddd0bfa1714283849505fa1d1438f82a3114e0e549e2813a8e8b0bf403280671b3617f4283859700b61c74274874509b64f143058dd7263e21ba358c42b092e141c06580c9018e019402d8a0d1afa376472781cb0abe06a41738d73055238743588811090a182c3098e510d6e1a92358c08105fa036c3b842e785ce468417091be821715740a28433015a0324035806500b600940858e311b1a390c3588d6f008220fc1c38ed31d360aa40c1890b1c320af41c687af1c1920fe03580651c621ac46b7804101b207040f285971b06171441f871e9b0717346c0c71909e91ac6032806b00ce36a40f285970192031c45389d50b9a38fc39784fd01ce0a8c1548de91c32088470886b093ab171494c483f819201ac032805b004a19d426d82bd1c7a3834281830323520b241658e19053637a2085c0ad0216165c0f287190b9a13a44ea814500ca20fc6bb49d58afe02b42cb81e50866051408587190b9a15740e080c900ca009415182a90cea13a415e860f107e157c6b48d671ac60b1c48b48cd85fa2752085c0ad086605142ae810b0e3e17146be855f119935f603380651b4e35ee24b8dac919b15fc2198145015a1574085871f0b8a2834395872f0a0e07044ef88cd09e9283603294711b2123364d188a3019202e4032805b119a07c40fb88f50f0e23e40d083f706b2043443a8db893ff4e8c356483f81b2020421981450aba02b40e0860f0a0e019441f8e3905460aa46f38e17044200fca1f84710f9120fe06c8081015a10cc0a2855d0382183c2af850700ca016c2158041107e0a6c1518e2105fa1dc43e488111b6d20fe020849701b2042c28381c10192019402d8025107e393c6f885c50e3e19d415e8e1306060b2c8d4483f892e036404081c10216183c2af850703ca165c24a80c900ca0094154883f1c3a37942e282210e3e1d1433a860b057a46744eac3031c1120fe215849701b2020428381c103ca165c24a80cb0192019402d82fd0ee22044242860b0c261d1417b8821059a37b46f986bd0d491d1638c85cd0d964e7a307c06700ca016c6d38d5d008203646d882a3055236746c98da282170324033806500b600940858da71af636c41c38e9b05463b4c0c181ad1216367415482bd1aba0e340238da30f5e3682085c55f01920194012810b0c1e0a8c6ca8d7705363b4c2bf8e21057a245c1648e128c1f01941748dbb05463652085c55f0b2e079438d85cd0a0e0704307810b055213743a2883f114f0e1c0d68e9a907f0704032805b1b0227fc6c38d8f01ca021c506888a8e8b03240328025058a36ec6c08d87057a0b1c6c2460f8e3a01946ca8df10c120e1c769857f104224e412689d48217183c15480c900ca00946c38de51ad23b4c41082bd0215183e38d871d00ca039417e83950276362c6b68de70e8a00fc307413b818e019402d8023085620841e983cf1d3606046c08d5b1afa08840238081276204ec9e548218afe245a2aec145086602b4035806900ce01946fe8d9f1b0637ec28381cb0abe125c7008e050b8e17146e5855d1da60a8c2bf8dbb0552245c1ca8df68abb019403480c900b6009438f82a3055219d42748de11bee0af46b2804701ca1b4478e4145815a165c24a806b00d2019c2ae8821093a05147818f7f20ca41a447385c70b8a3fa40b1883f0e3e0a8c15484e91c6e414241fc06900d63b4c1518dbb055222cc8178ea5059a41420a2c821007615740568145114e20fc2e385c51c1e070474c4e9b8046006409c4e9981be17142d8806b00ce008c00c8e991e723ebc38f83870272060c3634e9981be171406480c700d6019c74c8ec91e821c7c0b18e9b0832102c78b89231e413a6e1548f1710b2) (q (ReplayFast.packedGroup 6 0x1ac034806702ca06a432e85590d7202bc0de81bf1efe3e4494687510ea6464c8c2812b0022041413c8ee511c51ae609d80ad02ca00dc035806900ce1ae48328fab212e040494746b9827602b40b280df006e089c2ce45598d72089c09d865d015a037c01b85590d8d089e2d882268d8f01ac03382a91f5d1ae632e81a9027602b4033806b1f5604040b280df0ee91ac606f80728cbb06a405680c700d6008c0c181850cba06047ec465d8046060c06380ad027612740c0818502ca037c035806900ce016c7488fcb1ea23f547ed81bd09c23f5c154808709f23f442b0d28d05fa45b22acc1bd0d8d10ce11388f685d3037c36342d9818e008c0d2818083530324063806b00ce06a40de81bf1f2e523c0d481bd00ce01ac0e08fad0b7a019c0358495019602e42a486cb1f5d06a609d80ad092a032c05c82d90a9206a4174843300d61b2c3648165006e3ae484d852385ba128e905928c8867032c05c84950a92516426e806b0e3e1b2c36486c121ae0c2c0b280df00d6016c867909b263a4afa174c0cb017212542a4806b00d21b2c83441a9892a032c05c82d90a9204ec056816500d601a40d482e90d9e10cc82882a31c6d10ce36786a902ca037c01b80c9018e01ac033805b00e61d443a98759233e1d7c3e682dd1d063aac432888505fa0cdc1c692411d5d0ba60d4813b015a059406f803700d63ae40fed39105b906a606580b9092a0b642a4813b015a059406f803700d603240338019004a139c26e81a900e61d443a987570eb246143cf87cd03fa10cc17480a507a20af4138865509463e7c080812a894700dc035806900ce016c8348faf219e420408085588867037c03580c900b6009421983490d8a1b3c15e84a30a46435c98e90ce8a470c2c181908288671aa406f803700d601a4032805b055a1af4219852320c641ac180931c8a47037c06480b90032009417e8335058a02940d282bd0a4510ce0359095010e10ca291c3ff02ca037c035840105fa0cd429191711f8d148e17e80c9018e01ac16392e3255241da251c06b00d2019c7bf9063209a40bc8358087060e1414443443380d601a403390511f22423481a810126fa4f4216cc13b015a059406f803705b248fc3ce42d98b6204ec056816501be031c035802303fe060c16c839183023a42172c5c50e3d0b6627384dd13aa06a605c8183003202940c2816501be00dc063806b00d2019c02d802305be0ba40c08fd71f8e3f347ea8fcb1ea210b49118101085e1d4a09dc06b00ca02b406480b900ce36a4080813b035237540af81bd02921df43ce82d9072238fc21980d901ca35bc70c89d509d21064172854306b110ce2d8806500d6019c6d481bd02be07fc219819113aa35ba1c8c5b100ca01ac0338da9037a04040af81490efa1e743c188370172006407381ff0866060c0c88d6f014a19d438f85bf1c8213f42d142d980ca01ac0338da9015a04ec0d48dd5037a04040af81490efa1e743c087cd0ef612541c88e3f01ce089c0ff818303220b646b742278b6e089a16cc0e700ca01ac0338da9037a04040af81490f021f3488b80691bfa02e402d8019014a148c70684a305b2149c2928e19114a0bf43b6452381ce019403580671b5206f4080815f02921df43ce80691bfa031c01180850606202c29186b103fd0e46032806b1baa032c05c85490d520e442b0803d008a35bc2738e308ac31d7c032806b00ce36a408080691bfa016c16e8d6f09ce38c426e84a31c7a38342acc42d085d128e05c8019014a0b14034806b00ca37f416c8e1905fa039419a42dd83220b721c8c75f00ca01ac0338da91baa04040348dfd023e032402d802503064da41c88d6f09ce13747188e3d008a10b432e842f810a08a439b4391807a0b7606c8094835301ac03280671b52040424a83911d82516c21181a928ba38fa0d4cec100ca01ac0338da90822389c0e480691bfa107c70c82fd072606a407482dd23ba21d40408dbd033a35ba16ed45b0a4614944f4866d05b90e46032806b00ce36a408081a9041e171c2e08e3f1c8215fc45183911c320aa4721439180ca01ac0338da9039613f40348dfd0192031c17e80e923ba0e341c9898c835301a403580651bfa019c6d480c70172008c9138213042a390420f84110b8e38647138e3f01d213f443a8e0a828b031c011819f030104ee032806b094638fc09d80ad00ce36a40a2814302be05046ea85c90b82390427e81a90e3e19d427e806900d601946fe80c901720e4421782fd06120c2c70c93b30d723912217c42f00d201ac0328dfd0192016c01291c50f56496432e442f819201ac0328025010a19721c8c0c9017201ac03280e91c3219b420f8358835301a403580651bfa032406380b900b6009420d821303560f4c6b782bd0102037491c8e0c828b019403584a31c7e04ec0338da90e8a170472081cb0ac2156427e88e3112e0514032806b1c7e02b40338da9020201a46fe805b088a01140d48711055221dc70c822b05fa03a48e291a70e760e4421786e88e8b01940358dd511c61be40568145032602b4022806500d6128c71f80e700ce36a40de813b0b6204043bb443380ca01ac0338da9037a04040348dfd0192031c02d874503fe1e743be886525fe0e342194745818e01ac032802303061ac60c28e0a8abb06443cd44a380ca01ac09d85c71baa) (ReplayFast.packedGroup 6 0x8b2217c5c101ba024404084fb09361484064806900ca016c01284f10cea0af42ff8e051c96384ca358431060610bc0e592128bff0204034806500b60a8c154822d1bee387c70d8e09119a072c2188774845b019402d86d1045a388a09dc0dd09f6126c24a80c7017201a4032805b0032009409d8ec1042a516c432841f03061c7c33694730bfe19d404a92890ec2470c437865b0b0e182c2aa83b9090a51bc218813f1bfe386c6c98dea90df037424d806900ca016c43745ff81ba126c034806500b617ec2ff886f9c0a38844378df08277019424d947701221484278866d0552229c6e7410d815a01c406e803d093601a4032810d09be04eca2d8dcb28ee0aa41518dcf1b920bf445382cd23ae1aa48d9413b81ba126c38f886528ee0aa415180651b9e01a46e5809100b6372417b813a914f126ca3b806500d2372c06e805b28ce228e43787a290cb108c760410d815a01c406e803d09360404032810d28ee1704a35855f09be2192086c0ad00e2037401e849b0202031c05c806900ca016c08682a30b92170426f93bb10ca106c154855f0426387c7018def07a604ee166886f116504360568071093601940348dcb0afe037401e80910a42016c26f810d0b9a0aa46e782a31b9221bc2c4813a90df088417e91d71b261d8409f91ba821b019438d872f0b7e1cac1548ddb05460bdc6e7855f0219219606380b900ca17242e093bb0836084c0c1819f22aa02541de8761071a1df4a1b814d0396370a41fc2a91bed0b860de81010192031c034806500b60b848d38203071a0ffc20083fb1bf120de07381bd0202016c17081ff832607fa40bc7470e2d1fee07381bd09f60b848d382030726100a3d7c22125e91e8e1518dc88f3b01a4032805b0e6e1e743d18229044637823d1c06900ca37d41108de28f3b032401282df85be0af23cdc1bd01ca202a3c3c0830102021406480c700ca008c01287871abe359c15e83d303011e1e041808700ca0b6426e8dbe8eeb10bc9094773856a1eec9ea42e18f3a1e643be881908e6052204bd28d0ea61d7c01b8097058a04049468751233e4bfc3a9875f006e016c011802505c20254164818303161dcc151900905b63fca3b9cfdd27823ee23aec2dd0a0210c43ae85db8ff6133a170c08105c1156624c849b006e0404035806900b61a5c7f590270ab23a7404080d705463f8c170c22105c2488c23793848ab315641518fe28ab301a47f5803700b6088427082a920463ff40438431270a4a32170c2210102035c9118751233e464c9e8814908e202bc13d42558b7604ac2c987728277047c03288e9035e22c2095c1cb0abe0522038c4950e8a02b409d812b0ab200dc03580670cba1dd4151825502c201c47d58f911ee6176c7cb87871d061ddc170819d02063d423c3c06700d601a40b08f7f006e02e402d8081059a1e0c0c18127244e4f0c7d687a309fa4f1a3c1c2cd04420bf48da809307fe1d843d187ab278609e41ba838d07790b86033806b00d23dfc17e84950cba3eac02d8777033a0b847a89199010607143b684f909c23ea23bbc0c7017200641098215014a13ac94242e180ce01ac0348f7f05fa032402d8025030606747a88083038a05cc7c584e1057a3ea416282e109f245cc1ff83908bb7019c03580691efe0a8c7b9822105fa031c05c84110f0e084c1c6818304f21ea43af80931d0613ac1c84093859a024a12ac13b015a04ac2ac849500d61d1432e8775006e019c3bb80e300e61d448cf85db04aa3e4408092ff2766421c76087870b820e3484c81cb028d176e24a806b0cba1dd41518559006e01a40338f7f20a20404033806b00d23dfc071889700b601cc3a8919f0bb6414c17f81c9103213e471b84e120c5176e033806b00d23dfc20887871d820e342e081470396419a12ac0e311c6225c0f2803700d6019c17e928d0ea21d4c3ac919f23261e843e682a30f060e3437d871110fe220c41e87f90f0e1e6c110827b04aa3e5c08093d10bb6185c202937684ab464c17e822104f6225c035806700b60e4c3d786170bb617449e8825504ae040c16681231ea23a0c0ce88b08f5f4ddc27f83e110311e6e03580671ee640dc08092fe8f0f0324063841107e51e0e0358067117a4b8c13c83b9076e3dcc00888c511724bfc8744777815a04ec095849500d61d1432e877511c611142ac806920ca425c24f82fd01c2205443f82a30e22410c37d92e28eeb15643ba8161112e1ddc2088ec10b820584035806900b641a4869909b21aa0bf4071928d03964b723bbc77500d601a483490d3213642ac17e80e31c651dd603580671f5d1d1605686cf823e154a363c32d0811197606580b91156171c4f885488ab3156420f865c8d7342ec24e90d28cbb032405c866d1dd515661548559083e032406380b9004a3b0410985c90e3e0f4c15e829b00d6019c7d7904521023ae40b082cb1165156620f8391019202e49764391818e02e476082130b9206a60d5871e825701ac09581a91ff601ac154901e835302b4035812b0276031c01181a903060e44056813b025601ac0d4818300ce3d84080811f292e01a47f4928d0ea2467c97f90030eb21f3417e80e10172006405282c506660ffc80f806900d63fa4a4b855905463f822acc0c9018e4aa497141a980d6019c7b08101023e525c03492911fd104ae056813b006e))))) (q (q (q (ReplayFast.packedGroup 6 0x126401b85bd0b8e019c034805b045a3d7c7ac8f671eca139c15485071cee3d6c04080d705fa484c40c875f0f421d4403982a31eae08841668093024e094a116c4990b7a01a4033805b01be059411682551f463df47d28e810a0e0aa416c8f8f1e9e0bf4946808322d90956033806900b6139c26c8e8b1cf63a2474282a90a0e021c2b08e7e845b059406f80370b6206442ce4107820a16f42e3806700ca025c03880ad1b3636bc2fe810705ca09543c3822d1ab90956283806700ca139c16c8da709ba36642158dab02060614267919102e908b60338065012e041403885c70b7a36bc2fe85071b3602b401e80d9032236c409dc06500ce01a46cf805b0552368c17e92130ebe024c1518d9c820f171c2de806700ca36bc2fe8d9b00d2367c27284e90c1d04160338065012e01c4056806900b603740828dad1b3e13eca3d82a91b4603a409d84df0afe36ac04384eb0cea0a8c6ae8d9d007a0b3411089251166041c48b413b80ce025c03281051b5a01c4a3d80ad0552368c07480691b3e0bf427d80c70172008c1518d9d044204ec38f822b045a4a141e983cf042606041de8d9b1b3215fc1c681850376455c23b88f4845b025c082807101ba019c0328dad28f602b41548da300d2367c1518d9d044204ec38f822b008603a417e84fb00b606ac6ae82cd124a22cc0838820835708ac05c806700ca016c00c82d9014a366427081ab020636ac6cd843103761ce2115c0c900ce019401280850102368416f8d5c827703a427d806500ce01a46cf85c90e561cbc2df8d9b1b5e17f409d860b287e22bc44f892f115904ee032806700d2367c06580c90d4a20246d9410785fa11dc23786f9287e09ec38887a910ee220439b882f0e96041c0b681c10acd041624a8071012e037403380ad023e00dc24d8fb302763d8ca2380df012e01c4033849b1f66238c08281ff85523e4a082c897012e019c038849b00d23e047d980ad006e016c17e928d0ea20a8c8c98f7504424b8c13d86fb08e21844388873310f2041c08288728277019c0348f81054617247ba822105523e4c07082fd027619b42fd865b09d6182c743827b0ec6475a09dc0e100ce01a47c080c701721c7c20d82130722060c3c18e8681bb019c6be849909363e8204bc745015a111406e809702be238c72380ad012e057c0de8101092a00dc06f813b03fe161a09dc09701be02b401b813b02be238c44b8445020201c424a805b0afe3aeca22846f0ac61c4443c884700e6192c3a888d50e66175c2f641ff8aaa48f204bc13b015a01c406e822d03fe111404b86150949025e056807101ba04ec11681ff00d200dc2ac84e7055208ac75d85bd0abe3fb47ff8e9f01c2025a115c0ad00e2037409d822d03fe08aa116c13b01ba125403880ad0cba0a8c116803702c20954115c22b224e226212ac161112e00dc08080690b823aec237855f20da41249e88751251a0aa484f422d892a04ec32e80dd088a01c403284a5102a21fc11685c11c9a157c6cb422d8cba0a8c0328ded00d2380406380b910ca516c76082150e3e0aa41ff81831c3a47942758d728457040412a88d083ff01a4032805b02c2372c6ec84e7055235846e7803d278a228a09dc0dd092a02b40ff813b02c20194727865d1bb904ee47181ff01ba02b40808071092a01ac033813b11a2161c44c887911021f9442085bb0b2e072c09585930afa1dec386878f117a05d48f688c083ff037422280ad020212540af81bd03fe16c42c388990aaa21fc0a48815222e1d5c25280370d6107fe056815f11a2238c09dc071092a01ac034857f1d7651142af85630c7e19dc086d1630e45037605680dd02be089c44b80e7037a01c424d806900ca04ec0868d771c0a1384725822b1c4207fc021829b1be108ae0af82fd106d07fe038843100ca126c0348e05015a057c0de80e7044e225c0808e21053637c49e8879903fd04ee01e855c821b02b406e815f11c6089c468889701ce06f403884fb0936040402d8ebb08ee11bc2af85630ab61c4443b88830ff20a8c0868043027608ac9e887fb0f320c242018202845701a4032883e827706f40af80c900d201940128db51aca380c27582e10b7e1c7c16f86d0821b01a40328de1055208ac6f282fd0869037603884fb09361254056811f00ca037409d822d28ee35841548dcf09c24d4c6eb808708621e8c038849b00ca01a46e582fd01d251dc27d80ad02021254021822127a204343e488250d52072c2948530845b3b04a2d88650822107c03480650e3e19b427584df0ce235946bb8d691ad635c432d80e905fa07241c980870c16455a09dc0dd00e2126c24a80ad00ca04ec2e485c1045a35dc3bb84eb041e0e42116c4fb00d20194151822d0cda13ac26f85fb0552196c6b28d751ac635a46b8860b0396088407482fd010e4672116c4fb018e02e403480650e3e0aa420d821307220f4c1e8819f1aca358c6b483bd072a357c021822101d20bf41c6889b276104ee24d806528ee04ec02187a28277019424d8d6109c2375c21884eb092a51dc27d8521020244b4043806500d2372c1548dcf05fa03a42d8810d0d521cac298871f104e0a8c3ce410d80ca01a46e5805b0cb6182c15187af1b91037603884fb093614840568101019201940128091007a0374086813b0afe10bca3b84f10cea0af41548dcf0546) (ReplayFast.packedGroup 6 0x5c40da4d6b8a861cac6b54d918bb21bdc366423b84764b126c7c3dd22a244e49624d8d847e08c43014d8b8dee4ca4a064d87a27e1c92324c45d0c91361612186069b0703e42a44d7fa2b21c5a6bec7d3227535e628c86a29aef217443dc87b0e2d35d642d8d7390d21ab2444c345111135c637e867f0e4535be1ab837e9a2319ec3448d109adb19ec3448c1e9ad70d2436c4d659dc221e26b0cb1b162a1a241fb4d5fa6d610226aec0e90ecd283639585cc93e3033410d49d5a65a08ec8fa498d88ee185a334c5d90d1219a249ac67b021924be1ee8cb4924b0d1417b42bb8576344a48ec64b0c05245e33d83f688bf117c27a490f92d619ec47dc84b11261c92474c53f0ca6239e22e84ca91b719fc9df48d5839e034a466c6e5078d22ce32a8602915b19fc08648ab8fca4392454c3dd23b5229e004893491474c9c8b0489f84ca182244dc6f521f1226640f82f69113099417b488583e62a1a43ec00911e521c6993896a90df194431f48658caa1822429c1fb143920fe26284ad0c7d20de05e80bb058600b40c0482783ea33da410c34705ed20363448ca690130fa48f687fba4021c923e4c67f27d91f0e373837a8f5f0c6c35140eb81c603aa3d1c70122cd1e760ef92fc8e7b071439e47878dfa3ca23c1c0e310191dee216943a8eef01849e3477581c64c4a3b5c1cb22311d8e28e92f28ebb038444442d98a420b6201fc03f23ad1d1601c93c28e8314249e6473586264ef236dc1d527a51b4633692828d73039444246b18a0221f234fc30710e107fe27c81fe8d3b0c7c9ca465d87c6452a30ac0d710a5183e1e794068bff193c32c848c8bfb10e42a945fb8ac226222cec2a705561b5a2b3c61305c1158e32c84ca8ac3020c042932c8abb146c2b693168ab30c942134531849a0b4a294d32b049a1f0c43045238ed60004007930c898703b493644a59032003c23e44a38dde1902238c1631e1910d635a93a30e2d10ce07082e0885f462403a441388224ea21f9c2c723610e5628c839186361a82170d3150e690b7e11486da85bb1c34385848e85b3126c35c42bb8cfe19ec687425784420c2413c425583b64d0a11bc6f1087608b62f38030821b1bd4086422b886e4b0a113c72d0db107fe21684ce83fb1894a1c41ab846e44ba0c8c11723d104ee1e981078e563702082c69d01a21a7a06ec22104f2095c3d087a8815b014c0524097809e130c03f40938dee1744a10871280e3031c05c819b042900f630992a08013019c032809700e2125406380b900d20414004803d0126367c6cd865d10ca3b0410a80dd07fe107c0c1947b1b460a8c6ce871f23ca13ac6ae4093892a019c06580b9015a126c049806701ba3d8c27588650e3d024e24a8067019602e404980ad8a9219743658f668127126c03380c7017201a47c08f631f663a1c1518ec1042a0aa47ba83ff030647947c9403d80120414033809700e202b408f849500d2079401e80370936059404981b7020e3e047d98e8705520b742518f92820f019c06580b900d601a4a2c85490e3e1b2c3608e8b1f0a3edc31f81910c2623ea049c4950932019c06580b90126152427386cb1f49024e0b2849b00ce01a406e8f811f6613841548fb11f261404218928d0bb61d4201ec0ad012e019c03280931aba06440f28009020a047c24a80cb017206dc2198dad0a920194033803c8127019404b80670012041405680931b5a089c083819311ed041e032809700ce01a46cf8071020a00240498dad28f603741548da305fa089c4f688a501ce13ec06580c909d6028c38f891b020e27a4355832d1b6626a420982a31b4a1a946ce81bf0c1636d2083c8a501ce079402d86a90e8217f40df9164812701940338495019602e42a4803d8d9636c2004c105012e01c4056849500d2019c032945b007a111424c80451afa367c6cd8db1055250046d18db301ca0bf4284809305b213746cc8dab020606140dd80088127019403380691b3e0aa46d182fd1b360394115871d00b635742798191239604ec6cc85fd0b1236ba01ec10528b6019c032809700e202b40498d9b1b4e041c6d684e709b235746d5803d0eb9041e032809700ce01a46cf8071015a13eca3d822701ce0a8c6ce804304420aa46d182fd020e357416c81ab1b320f4c0c288f6820f089c0568191059a243c2194093a8b6019c08f80370936041c7d982a31eea3d8ca2380df24461d443a9875f03fe464c03380691f02088417e827b08e2024c74382d91ea6020c08193d0812706440494107806e019c24a80cb017201a42a4865d0d52041c27381fd1eb23d9c73b82a90546035c7ad8f57059a0bf48d991d683fb125403384e7006e037c0b2822d03fa3a2a116c4e705520a8ca00822d02ca037c01b806900ce01cc3a8875323261d7c16e8e7b1d463a32116c165006e01a40338e791ed6148c7b7410780ce197406480691ebe3df47d28165055250047c78fa705fa4a34309875123264734a1e8f8905763dc2082c09700e202b40828107093208b401b85bd0b8a171c2d880670e3e27542728f5f1f463a0406f816503821572116c499006e16f42e380c9018e01a4033822d015e029c12a8165037e07047da8f991f060a8c20583f31eee0e349714255814e019c063806900463d7c7ac8f671eca139c15482a3038e39dc7ad8f571e9a06040c18782845b)) (q (ReplayFast.packedGroup 6 0x47be28885ae9f3f18fc7cf910ea3d305f42c651e5861e0afa8f0c2b10781475e0eb8156a39b08c416051cb83ae045c0aa51bf887200c28ddc34d05ed46d618c82c2a36745c45b047d38fa60de2843c6ff210d3d7e7af8590a3630c8435351ad8a3612320bcc1790362074408e51ab8abe373284bc3dd0809423e26b84ec9c3b38748478499212d46a6711922b269146460bd858c8eeb00e43ba518f856243128aac70b22ce1bc288cd11922a945f61ee8c2aa2f732b42cc8ca2a2ef10dc8b6517197c20ac461250d5a1aa51ac86d456f8ade44428b6c36b06da00c28acc3d108b245628b3c36f22cd15de2bb86f0a2cf0dc401851638e461ca437e8cbb07ba33c277dc0611df5456609a9152a2ab322c1f48c46a2a750441c5836b006144fe65f8689197544f638683710de144be05184f0a24f0f741e0452380c6148a88cc3e307ba30da87bc17b0b2143a63ef8890822b0454378505f8dea417a865c0bf019e086a863c1d50b5d43168fa83dd047543061af835d185942ee10d81aea173260c2cc897ea16f4fac8a8509fa27e1c8a84dc3dd11b5026e04d81b2a133152427a4ecf849a3b3a84ac3e307ed3e86447884728353e7e384863c9ca7394c1bc4da79f42369c24d8f9ea127310c544814319a924560048914a1230abc84150878dfa34ba841c4cd0ccd41f605e80bb07f541de5df824d184141d621b848ea0e7174c3304559922e3f241eb8558a0db079489e506987c6100a831c44501251d0e3a1876c931b19e44c65061978609346134d73908e35ca82fc6ff0e02317a82ed44f0e4937e61f18df91b2d38462cb8e108a6f151429b80d28e9f165c3a74e0d849a38349d350538e121bc4116c5e504594146336845b22ed413e17f80e922e521ee43d8890a09b500c43b50498aa61114822d35b274d40de19690e70b721022421c84306ae3fa61bf8379023e1b947f48552a06b11542a9503384b6099c01850318e160a2c2f284870c8140be33684f4a05b03a43da4dc39b863f7a808d0110e2d1dce17d8772a04703a435583011115406633684f28d9b1bec3665011a1ee4f9a807c85b201b1334991482da7fe219a2d1c76d105a168a7e8c24d1fa13ffe0b881b09ffb015495a4ffb9fbe45f43944ff9823e05a27f8c32d1f113fa622285f29fcf011c3bd4fe18cba44fc71148fb91f63f7e2e986629fb70934a044fd9865a439c7e584029faf45247ead36b06f5150629a85409fa30d74a314fcf8dba0a742654fcd817e16ba7e5c7490fed1f8626687e09f9319ec79d4fc7899a11142764fc18b3235c27dfc67b1b2d3eee37e8cfa9f730cb43574fb18cfe1aba7d4c1c11d853e9633d87010e453e5e79b93a322c13e4e33593549f1f088c39d87b7056918162ef86049c0b19ac7024f8b8cd618227c4c1fb08113dde33d86ac9ee719547b8c26b0c113dae2ec86890cc53d8e1ae86fb072d3d7e28b85ae9ea7022404780b7018a4f82464c00911913d462ec86790cc53d3e320863b05121a8a76bc0b70182086c76b40ed836206d4076821a9e9b0cb42014f49861e0af27a3c67b29293d06385828b0bbe192c31e4f2b8dce3caa79fc35d23e13cf6a2887249e774e948a84f378cfe1ab279ac6410c7a14742454f338ce219224ffc9ff22a13cc616386ae9e5f047c8ad4f2ba2a6154a794c4c50a913c9e196852708693c7e8d284ca9e3b024c5dd4f1b88ee1e1a78cc24d1e2b1bd478a4f17a3de0dfa78ad15121f221e4372948a9e2701440524f0b82aa15f2783cb6f27e62912781c593181d3bfe2c98b489dfb0f8c8fb4ef98b262e526bec12703e235f277bc70b0bce1bc277ac0511dd703bc0524ee799c63b8e2c98b1a9dbf178c12e86028c8f19ac2ef86470c013b760fd8a329dab1c243784ed39d064e9a768c70b05160eca767d3f706fd3b366098ecb8b262b92764cad90b262f9a763c5190dad3b0e0728db49d7b0f8c8758db910ee16d4877914a9d77015c75cc0550aa53ade3448e1b22fa4efa75ac7470e253ace9d5941a9c7b0c9471e48a39146386a757ce1b22fa3a92755c88f1d4b1a2437e87228d9b0d743664ea381da029274fc2af26453a6e2cc87229d1b11dc74687149d331fbc43b4e8d90fe20f430b4e8b8ba21bdc87c4e8786ba1c143744e858bb21a244c64da18cee368436c4e83a7ea0dfa740d2110db939ee32a86dc9ca3486c36e4e4d819a084a723c24d1beb37d4875422786a6089a71fc5430b9938f60f284089c6f150c369435586aa498a71ac1f503e22942719c53f0c9a1b4a718c24d1c470d741bc4e1f849a0dfa70dc5d90d121982708c1e51419383e285888a9c1b4fd41be4e0b869237da6bec3e31af9381e22085e89c0b177c32386029bff14643534df9a46a22526fbc26505dd37d61ae91589be714342a44df1a3fa0dec1ae8c2e9bdf07d40f88aa29bd71c243224925879624926b2cd650e29378609780309bb335b41fb45fd811e00c409c85fc9baf0d2436b4885910a2c4a6e9c1f5145d373e0f88db89b9311a499b4dc590f61f9a6e1c85d1086506a6dfc113027136f61ec93a09b7700244e749a1801226826dcc3e3274136de22d8db693bb27a42cc89dc9b6f04e42a94db383b20fe26d6c171265936ae90087268a8315040694da383ca10126d0c3250811367690787149b3320e44334d978e020f8c3924d93823e) (q (ReplayFast.packedGroup 6 0x1c603880c912ce22943798009004a42e41af89ed22b5365e2cc80c893db047c4f3c45b0aa523ae2c988ea93c716cc35640718192229449c80cb018e01ac03385af0b3201c47d688b902860ee449540718192229449c85990196031c2d7896713c6032449c859900d2019c06580c70b5e3e0c0328e03117205840b18f091fda01c42c649e38de627944a3870b1256278c2ad89e693d319dc08649e780ce3ed432888a693cb184c08649e3a2ca0e4c82690ec92cf259c4aa49d38de61c9c39183930c2625cc3858a06938b05c48f649a989b6132a4c1c499218500962cc89c0803301941a98069055a0064012934f26aa19ac1384967914a0ee44b988e306ba277c4b98143019200244e786f300d601a447b870f0ca218fc33b872311221f7c1cc893d87d2266248dc4611f2523de2cc89de91d316644b248a5914a239e2c08dba914b1c2400488a50b022722452c70d114a0024379858112c20d744738f2f0aa5239e2c088d1888a00242338093138d22962c088a684eb1cb49674225a3da25e2064c009138a03242c089d281930894064893d076e09d2308c6af09734e8c38940c98192279425c89670e1608944f686f900d601a400489c50ca218fc994867707ae23441dc89a90e2a23dc441915b0ff2057c20244b981922794112806b00d20d7400489c50ca218fc33b8611072612e2308c069019227940358009138a194431f867707ee27b225cc4b91352365c87491248193089413a80c913da23441dc83b7127a00244e280b9018e086c308822500d201943e18f1704860ab41a4891b11d209344f140c993da23441dc89a9076e24f405c80c70436184430582250df2032c064806900ca27a43e18f1704860ab419286a51b3a19fc0b18e568f8705840af8ddc8c2318444b389ed0df200244e2865713c60edc49e89ed0e2621e442385d10bda111443b89830c871f441af8f2b0dd11846112814311a112e611283b904eb23440a18966844b27b4112864313ce27943e1861304ea0e3c1fb427593ce27943e18479044a184c308864304ea23444f686f90e2222043a5887f0e9221e43e888470012271403388730a9a3e4447388a501c2037c359816913d2047c32c855309723eca452c009138a2294033805b237a4ddc01b803b06fa17c449e89e30cae09a47bc48e780122714452806b00ca016c2908ebf237a4ddc01d85f113c6195c47351bd80724f448de4f9180ce01940b58db11f0b047c7bec4bf0aa53afe07180e702d9279e32189ed0012271403580690ca218fc33b93448c8727b437c871110fe1d2443c885b0fa200244e2806b00d2259c32189e50ca24d2431f870b248e27a433b94430b9e0edc4f189e7127a23dc87c8eb320e61ab41bd80430ef523de4f6806900ce0d6c1d983d707ed1f0e4f686f90e2221dc417887f107a00244e2806b00ce3ebc2b482a9098a19643718f911f5627a435586168c87259c46889ed0df21c4443b882f10f21f4406380b900d6019c03283b7077224f410d86431b523d842b481650f85190e4b389ed044a0ee44d486130c860fda3a6c6510c810896033806913da1be42aa8587092a089408f8553097e3e12112c06900ce23440358f7f00ca367c06380b91d7e15447be842b0076089449e83bb026a26a410d88f703e23d62112c8d100ce01940348d9f13da229406380b900b61d344b383b91352086c7ac8d6522b607dc112836326ef4e1403b474d86ba1d341cd535b9fbe090c15782eea6ab19bc396834d0da923a6035806511d14d26035806900122714326863f0cee0fdc1eb932912ce4d169f68982a65301ac0348067262b1c2c92386ef07654c4e07487728c9319ac3245311847a0b0a39fc2210e7e095a444c3cb11110d063278340a60f028c98350318ca240c28bfc72f22fd4c363389344807f036c01f523f8ce648fa8d3c05f234d45160dd914487e306fc1f851c18c264f3c8e0827ea36f184c8db803ca5fb127401d80749b9b1eb43ab8073000a09ea3c1c1630f06126c88b885f0026000c9864d5f810637321a5cd5f23f90cee1a5833b01a54be62f2848aa5ef049c8fe52f5809601fa300c6011dbe114a979c3cf21e94bb61e7871ea5cf03e48f552dd87a643d2969c2430be922ce33588b2880f0cb420352bf86be4ad6093915aa5530c549dc4fd59faa425a728ce510da54a862ef93faa48b033406786a28c0719ac32a924507a209a430186ef265d3a062338e809e7b0f7479e4e818cd61cac2a18e810da6191c6ff84eca48b3dcc33586551dbe4a2423391a30c12180412186ef0dd6154c097929f0062019c06380c907f24a3c922529f8112023c2795299a6c24b9c27652918e361b72947c291076542ee0458089016e030485d528d86be0f743e9434186821a6c36b52898cd64a0e39690fca4df1c2c1458f34a34717848d14f738cd611ac7b950878dea421a31ac6350de149b61e6820f036d498e1ee8a5ca4c307841fc52478e161902922c8a71b7600246fa8960a2b311ac8ac523f8bc6097c3014d8d9b1a0b0a91ec69b058527c605e89f0a473147c3534d8787ba361c8fa523585624d5a167c2b1059d16962d2858ca467509c331522b88ce13d2870c52121c1489e1638402a43711642a95211858e4b128dfc08f237d483638d86d49d8f14e47634b6387c60f745b1520b87ba0f0a8f8d1672839) (ReplayFast.packedGroup 6 0xd8c091837aa3f70f741f6c3ed212d475e26690728da303c4026454f8cb20d2436840178a9e005a8dec2fd04f514b627d852ca36f296c1268ab2a3530554016828e816b03a405a51338e160eca879c35f05620f1a3f7c7ef0f9d22ae45587f2a173174c85c8712a1bf0c9447b50d18ada443a85cc87910ee3acc2228642a0cf164412a858aa09f192c2ef904d8ce243ca809c51f25513fb602e8fec96b72d6c5ed82b118393fb602f80631b511f1e07082fb044600e416383330f8e094a599cb3324453ef61f4836507813e4633d86629f071afc1ca4f798f521d7c01f4f658ce21822777c1130b193ba62a184ec9db3023418d92e69d83135c2214c87990e0fa462045678a12159a06bc0d700ed3afe18d82c29cab143c2484e05a1ca0f648fd4ddb8dce15a26ead44f2815372e7358ee9030e3b6225cc4b90d6936be01681389b2f045409c4d75879a06ca15ec23d05792cce9128332949f044409c4a27899a162a507c36507850d6e1ad83c2940f2d7c8fe8b7e93cb076c0c0480583be056a05ac30101691ed611182c70f690876027821c8ecb20143b249dd966628b40fd8b1493a729442cc8a4e938303b40e881b09373045c8eb49b382b6056405d801d00fd26be28a843d0925268e0078999802a46724bfc97f03f607d4513497f950607cc587491d8bbe24724b7c05f00c20e6a4b4c66f250d259e088815892cb0384a30807680af015c13846418bca122432049558dee1a2439149478cf635cc9f3493d89fa073482744bd86a61cb470286550dba1b5430485130d4e20d418f82ad009e12f403f493991b6473c9b2492b81d213f48b948f78ba620ec425935b0bdd23a61e5834d0e5a109a473d1d9078523766ba8660918b015c8df48b98e0246a2219c2fd086522be3808fbd229522760e78180833b06740e7818100464c6a297c0e90a5d225e02e923690df18ac96f460d81ea01940f09268882f1404218847c881b105c206871e8ab7072c95b43ed9ef21fca065c0e100ed009637c915c80330094064806b00d2019c44e88af21da21dc87780190b3247dc08683d70cee032c49583b30dde19144a38ea51299032e00c80c9113a22bc45c859921da21dc41783ed0dce44ca00cc89d115e0094306886f019243b443b90ef0196031c2d785870b3235c42ad810d12de0ef433b801890df032406580c70b5e225c1dc8ec10b0e002437c806b00d201942cc810d0cee21bc4d7896711b1225e00488e912c225a4086867710dd156e8768877105e43bc43c87d10df201ac03480670b3247dc08683d70cee0c3434983b306b6156c30990df1caa3eb42b284c50392153486880e3112e05841bd4897912e469a306c35d07d9156e035806900ce419c7c1860d0ab61ba21f6c89d019222bc2cc810d0cee0e34876887721de002406580c70b5e01ac03380650b0e0ef41f6886f11b235c446e80198cb20062437c06b00d221ba1f6d0ed10ee43bc8fb83ed0b32043444088410e961f6c37c8143073636bc7d689e50a120b8475f81f90b7522be44e8939115e047c37a915d12fd22be00489e7138122764ef88e3115e227406448af915e238c06580c70b5e032447b89730772032406380b900ce086c4dc945703f63bbc0b08f64915f032447b88e3023e0094064806b00d2019c4aa86ff113a25cc4cc91fd0f9e43bc8fb872307ae19dc1d986ef0c8a281c7528a0e913b25541ae8143127a11e637f8fbd23ed01c62c980c880b7513c84b402580b601c4012889d118a032c2aa80c70b5e26e4064806b08f240740fd88e288f301c4760405b80e2009444e88c50196155406385af1372032405c806900b6238c10d81fb1fd9016e0388025113a23140658555018e16bc4dc8955115e032405c806700ca016c471821b03f6376c7b2816113a6050c09e83bd1dde223c38583a50aa21f44503900720260dfc23c803b0e7d231601288c4913b009444e88c591ce277a44ec0250192155447b402580e200944d0889d114b16044d1489d9b2e2312012c0c9118a16d44628f910de61c5443c87e5113a220c3fc800900e210146e588a5004a26cc4b2858112c126ce38689b2804b032446280090aaa0094035806513ba14fc22d8562914b0e344524dcb819216cc379871510fe1d246e5850b0d59372e064871511061fe420483310b66101417f81cd10f21f44004806b00d2019c02d876d0ee21dbc88b88112302372c8ad8d6506ba0d8c12b85991f2e50b42418f7e9b97016c0e688190ea21dbc8c0876d222e01a403380651b96000c0028043006e04a471191a704f2367a6e5c1cd00d601a4033806500ee3b046cd8dd51b960e4c08092b69f2323140648071077a1c342cc89389e1309dc30c49b387ba25fa462c0c900e21bcc06580c7017201ac03480650436231400489b3114a1c344d185af12cd26ce03883bd018e1c2c46280710172086c37980c9021a002406580c70aaa16bc035806900ca259c4d786891365259e8b2810d061a07ec7f6901d1bb6367428489e50865231603888c522ca0f7446048a580e20ef2112c509044246da038c967077201c43798715021a21e433b87e500d22294387806b0c7e002478481711f2219441124f9180d22294387806b0c7e002432889609ef31f947014f098196229406385af0b19395603580651c82184c72a489d8ac22272701c35f0785)))) (q (q (ReplayFast.packedGroup 6 0x39c4a3881dd1cb207649c381d31cba037c25d812b1cd607f472d8083288e398403081b90eae488c72f829f0ed907f628585031cea07f4736429fa88e398417e94728257080473381d91cb6020c0e98e5d01be078473881dd1cb24e1ca388e73288e39840dc85070abe04ac77d91171cca1d5c911829e8977125425d84af1cd239ac01d842f025508067398201284d07f621e81fc840308048ca8e5903a2397406f81d71cb6020c0ef8e711ce606e406780bb080249dc10185b11e52511c730830900c206e435486bd0d7239d49c187c4a4ef08048ca8e5903a2397406f81d71cb6020c0ef8e71288e3984184806103721e643cf88191b9a141c305946f1cd508068ca8e5903a2397406f81d71cb6020c0ef8e71288e39841848e7300c206e406780bb28ba39d426286bd0a9216c4a2c8e6b0a0e1db43cf82a91cca100410051959ce6033c05d919528ba058c73a84c524ee39728cad4471cc20e4c1848e7328f2465472e80df12464b8ca3b429f853e397aa3cc7812302511c73083931ce606e4786825701c251de72f9473853e3992362c6c50a9146268c48078a8e3074c0ee8e5d02c63962238d4471cc206e40ef81e103aa396473384711cb951be2818e6d28d712b49b0546781c251961fd8d5aa32b07440e78e59232a396aa21c1d303ba076472e94431cb151861d08e6684030624100545da8ba39740ea81d31ce21c84733545f85323982a2ec1631cb2075ca2dc1df0b1951662ba93170aa5515e284850b09fe14147358e711cde39b425690d0a8a3131492f544d82c6512e14b8d5aa88f0a64739544586020a52a21d1c71cb551060428e62a87f50dc90f543b8a3a124aa1bc039279550d607b9270852b39cc14a8e64896f12dc739542785523992a10c56d0db5502e1df8176a80f39d439093f68503072402f8393280647148ee87ab00220a02a01c00b001a517aa00c6ab01d20be418e83191cc2398c8c38e5f1c92448419a53ff810a08a4a1f4d5d8d5635729fdce750a12142c73593f78ada39c29f6c1190de14ace20792b2a7c3058c9ecc1551cb1490617d82c724822cca0aec5550abe05729ebc31d005a046c9eb86f1283a1c2414753d7805a0c7431783a1051d4f4e3138e72a7a315ec73853cf895a39ba9e6c4ff1cdd4f2e1488e5ea78f0a8472f5395a79e4e549d28e6ca78b004413d53bd8c161a9435f8e72a71b019407980d2a703126c2de8e6ea6eb060c0c0523b89f613e427f8e6b1cda39d429789aea353144c2de85ae905710ec9c0452d874e39621fdc2ab1ce5025e17e84fb00c603a405f851f0a3239c47368087277a39740e085b710322094739852d092e025c73443af8b36018c73280e9007201dc3a8880723260ebc73082fd04424e9c13c8e75071a147c28c8e711cda4f2420b81cb038e155472c93751cb50ebe2cd8e6501d200e403b875b10561d4440384f707f6182c9d18e750a3e14647388e6d010e105c2aa855f1cb246a44dc83af1cb6399c0e2938c8a670b1c73143fb89ee03a491d8e6d0a3239d435583fb0a654f0e078939b1ab6166c01c93b282bb057472c460d8a0e183473853bda216154a9d9c0e300ed1d9e1538e648b37126c24b8d5b221639a219ac2c706690fee24d850910aa48ec24187671cda166c1fd8e70a763443c7354e97810a3a5a9d5ce6326de396a9d4c1b9038206f47388e590a2216f42b885aea30f461c9d3c0e90616126c2b3460d8a0213ec7368e6f011e18329d2c4d91cd1087e17e8061233a222c10f8229058a0b6c73151878542356a414c001001a461a297c6251ce510362068e67038a162472d440d837210341fc43fb89f614bc0dc842b1cd2137c2c48e5b038a06ec0e18e671cba396418e840d075e0fea3b3c00f06021aac07484fb00c61d9a297c47f238620a429753a39cca0c04074849b0ace39841488e65093613ec0748e5f007201dc3ad882b0a5d4e7e0dc939f1cba4a4c08b815b1cb60714733841120fa104a9cfc1bb2396396a9ccc03d1cd54e56309842b0a121212311d3411c051876311861ca72319bc1a49224925f24bc6754c87990e30fc1f48c84990f0f8c1ee8c2e9863321c1f183dd186115ce2b986f0a3bf2d8c5b283e916e5186e2e8861a9edf037c8ef4e799cf20b2c1638e7e9cf339e41648f6ea71b0bfc44b538582c6052a9c1c50b10314df60e1919902e94dee0ec811ca4c7498c52f537787ba0f8c616535b81ea4bd28bec3e322f9427e84f837ea69307c46fc4fbb8dfe3eea9a2c1fb1ad138e624d84971c714c6e3fc92029b97006c01482711d22372a950c67125414ade33892b6a27343ac89c90e49d2b02240468e94a5cf02240458d74a56f119c94f48898ce62222748c01b00523a426e5c3d31b954aa607487b49fab0f4409a93f09bab375432e4e91869209c2719c66d1c653826044808d0e321c6c17a463b8dda1bbc31d4de583121f4a6e5c089011a4f626b4c35f1fa912f633584bc9acf3a446e54d639ace37946b182c71ad1379616482cb1bc9128e37684a29bc71cb49a34d679ace378c1668e088ef31c6c38e83490ef148f614583490cde193c156804905ee0bb438d86dd0daa03d491e801f00fd4a1e01789e58b2227942c5526989ea13c422284cd2825169e26a85a70b15097e2f1825f261948de132930ca44b0f3c13082eea0bb0f7482e90968247) (q (ReplayFast.packedGroup 6 0x47148e1876f230201341858e6b0c2600f48ab8015071a12142aa815a861707fc08b8e5b010610bc06f80d1009a0c2c24a857525950c2e92988970c1600ec73992df1cd1087e017821f09fe14247378e6b0af6075c739421fa8ce51940ff81171cb6020c21780df01a200bc026821f1cd6184c8ab838d2561087e2bd84930916182c24a925283ff037c06880bd022e396c08c842f005e008c01380a7038e06ec0e28e711cba399c88683fb0e6a0c7473a8d5b1cca398410f8e6b0ace4e9c24c8e6f1cd213642c840df822e396c08c802f01be209473581ff038e39c410fc57b092618a473941ff804e008c02680df01a60c2c72e939b08fe39d4a1a8e650d5613fc06a81ff1cce16dc73081171cb6020c352821e861711fc73a8541022e396c0dd830b0d4b209473586a51cda182c2ba89ae861716dc73081171cb6020c21780270046013406f80d301aa07fc1858e66904b11fc73a80270046013406f80d301aa07fc73385b71cc2045c72d8083085e184c28488251cba06ec185482581aa0fec9cd87cb8b36159c6ad46a5899a045c2c8447f81be07fc733811923621874739430ba486455a06fc5b71cc2037c1858e6309ee018408b8e5b010610bc23f8e6b0a36145428e8e711cda39d40e3865f0ee2208c352447f8f9639bc2db8e6101be0c2c73184f700c2045c72d8083085e11fc73a851f0a3239c473681c7249d11fe11484f7022e396c217801d007a184c3d88e971022071c23f8e710862145c73647cb81be0c2c73184f7017e07fc73385b71cc2045c72d842f004e143c94b85111cd639d47388613038e3a5a06fc1ff1cce01341008e6f07f6356c07080df1cca397420a91b888ff13dc05f847f10aa125403f8d5a8d4b13dc26841ff822e396c0e281ff233203fc01682c32816398a0ffc1ff0ece045c72d81c50b6e39840308083023210bc017876d104a39c435284fb09f239ac736857b0c6626ba352c02f023207fc08b8e5b038a020c21785b71cc201843b3876d004e008c02684f701a6209473887cb0f5a00b4737939b24d639747328401066e1aa4352860b1c9212aa412c4fd0a0e39ac31993cf28711d9e0118027009a035410080d30a2639ba0ffc023004e013473a81ff01aa08040698e6f0a221c8473844ab8586398a0ffce75022e396c0e285b71cc20184041842f104a218c8e291c303fe15542ba8e6b0c26266424241ff822e396c041842f038a16dc730806110c61dc4411802f0ece184c7358e73135e123c0eb8e6d095639bc0ff8e6890c7046408b850b0a1214147388e6b1cda448c4d748258c1639d43b3c1171cb607142db8e61085e00b41618e631d2e150608c8117005e008c013804d0a1613fc2848e711cde39ac2a09123258516de1d385b68c730a5c3178d5a8c6318c431c86f08c5f0a4c9d145b7823200b4147804d02b61c2437886211ce510be17c85b71cea00b4217862f27a60a3a31ac04d0ab6051c0a68e710aaa16bc2e0944d1cb918be21782931cca0bfca3045b7a88a10ba25dc49b28c911c63178634885f39841818e6305f20c2e01682c284ef0be4026918283bb07349cf83a31ccd075e25792c283a70dbc77b41d189fe14242828e6f1cd639b4047886282570c548f540e7a58e10f421b84ef258e10dc21e85bd20324402055d18105bd0136a32804d092a04ac737820101ce39aca238e61019e12747348e7325be4c5c2ae860b0c4a15542ba8e711cea39640fe945d06160a046af8e6703b2396a026c12b1cde080402684fd1ce202ac2388d5a815704ac737804d09f239b427e8e7101ce39ac25a90d0809b074c6ad80e71cd612d40958e6f0402074405594471cc206e405d804d1cbe36d43b340ab825639bc10080e71cd6511c73080cf010e020c0558e6d1cb610f40eb81d91cb2399c1408555096a122a0e9c1d31cba04ac7378201288e39840ee80830002002c72d81d703b239647338163085e4bfa0eec1d31cba04ac737820103a2511c73081b924a60c2473381dd03b251c472c8e5b270e01e43ab818926f9074e0958e6f04020744a238e6103720fec0e781d31ab6396c73380830612494a100c0e328c9074630580e71cd607446ad84b501ce39ac09580cf091a4d849c941d18c16039c73581b9019e09dc100848d26c210dc7368e69010e074213bd4471cc20c2413b8e6728e24624a21420181ce39ac0efc4b31ce5074601d889681cf04ac73784bb1cb2074472e80e709f6075c72d80830372511c730806103ba399c1848819104a077c73885b7040248b46ad4201a88e3984030812b1cde12ec72c81d11cba039c27d81d71cb6020c0dc81dd1cce0c248e287ab238602ec8ca820100fe0e3402789b31cd2155424b92cc897704ac73784fb288e398403081b9097639740738f290abe39c40f081db1cce396c9c383090726020c8e291a70f56058c6ad8201232b13247394201a88e398405d804d04013ca60958e6f0976397427d80e70f071e0ca3244bb825639bc27d94471cc20fec0e781d503a6356c72d8e711cce038c2af8874853f182c352412b825639ca0fec50703fa39aa100c2571cbd04ae09582ab1ab504aea238e6100c206e473982011cce074c0ee81d903c251c472e8e591cb64e1c73880df010612ec0958e6b03fa0a7c88b885f0aaa0aa41158e651cd20bf401d919a853f39cc1008e6703c2) (ReplayFast.packedGroup 6 0x399c013803d1cca039c011804d28ce07fc06994471cc2037c00e8e6b1cb2052427d860d2736356c95c8e5c829301d473380e7009a490c04194471cc2037c72c81c3007a3994a3381490c1610bc8ab4075807a3994a238e6101be39641c98074807b00f473a94471cc2037c72c81c301060074735842f01fe008c013804d062a1d9c0ff80d3271a03dc07d8d5b1cba39bc0b184fb2356469c738838d07264acc73341ff807a39d406f8e590386020c00e8e6b00be10bc27b85190a3e144c3b88e6d1ce239bc40884310abe12ec23e414981be3964a238e6103fe0e4c733838d01ce05220ffce6501ce511c730801d1cd6037c72c8023004e013403a8e6703fe13dc27d860d01a64e6c6ad88591cb907fe73280751cce519c01e8e7501be39640e18083003a39ac21780ff0046009c8ee855f1ce220d4886407581ce519ca238e61005a07fc03a84aa83ff007473580df1cb2008c013804d09ee13ec0698e6f01ea4e6c6ad89231cb9039e01e8e75288e398406f8e59038610bc07f83210636399c73183bf03fe05da01ed4471cc2037c72c81c3003a39ac21786130a1200f41448e6528ce18ac1c980e71ccd0a2601e801d1cd6511c73080df1cb2070c07f830f0626398c73383bf07260a2434f403d803a39aca238e610c26037c72c804d07e200f4a3381731cca15061c992d51ccd00f600e8e6b0a12511c730861301be39640e1808300be10bc3b7877123022044315869d1cca150401e8d5b002a0014242814323351a7606f8e59288e398400e8e6b0a12070c217808300be1dbc8c08613053650f472f462b803a39ac28480df1cb2070c2178083288e3984309915687e300747358509288e398430980df1cb2070c041842f071a455c0b9c01d1cd6037c72c80ff0046009c02680d50402034c73785110a1a39c43b58e6c80eb007473580df1cb2020c0e180ff085e47742af8e7100be1dbc3f692130f1e05cc1df929b03060fc41ff87b91cb9007600e80751cc201f63158e7280eb0fec6ad801d0c1601d41c680df1cb200bc1c9807d1cce029c0e581bd038604fc7388e5d1cb6146c208936f1cc639248c9875100f2125495d45b79052494a03ec42f00fa007430580df1cb201d41c98e6701ce01d41c68149809a0ff2073c3130632399473194671d2d01f60a48d5b00ea037c72c807d1cce0e4c14b8e6080fb05246ad84f7005e008c013804d00fa034c19093fb1cea440c9e6407d80fa03d40738e6f09fa39c20a4c075071a037c72c802d009a05240b194571cba39d434e8e610726104e2098e66829316dc05480b109ee007430580df1cb210bc07f802f00f2125424585550292445c6e68e610c6e515c73a45b78162037c72c80ff0ea2467c0a485550b6e48ec73745b7805e13dc07f80b101be39643a8919f02921554256848a896f399c9c58e62891f037c72c8023004e013496880fb1cce492c1c98e60803b00bc00e81df0919104e208922e803b01d41c680df1cb210bc07f802f003a00b406880bf09ee146c28a850f051e39c47368e6f1cc2072c04382010726399c25b880b03be123c03f84131ab6058c72e44b78a1e39bc10080df1cb2017c27b851b1ce2072c21785151cda021c40c875100ea00bc2aa8143091e12a425a8e6925fa356a03ac0df1cb210bc07f802f00ea13dc28d85150a1e39c47368e6f0396021c10091dd0aaa12dc0ef848e896f01d428d8e7101be396427b81cb0a1e39bc100842f0a2a39b4043805f0ede46043058e730c5609fc7304075a8ca01d473284b71cde00bc0ef848b0aaa123406f8e5901fe01342b68e710396053488b85b702c639749cd85c723721524352c41b08464b3a2dbd4670c16037c72c842f1b9a39843188637023639d472d850b1abd01d625b8e6f005e077c2458023004e013403a80fb02564fea25bc02f03be122c9fb8201005e077c246860b0916155406f8e59085e03fc0e584fd23ba020ca018e5b1cc2046c318449390de39ca10fc21f00ed11fe065821f800a09e203ac0df1cb2017c21780ff005e01d41888313061e39847338e630392021410f91c5040239bc256848b091a1554305942d028f1dfc16f407581be396421780ff005e008c013804d01a64e3406a80f71ab639740b181bd028e469c88b808300021d5c72d8075023612544468e7286170a4c730421f8efa1eac0a692a705bd07fe3c887ab0452045e1c9827881bf037c10f8e75063e39840ff831b1cc60c547328e730642399c92c838d022e396c1df94670546397c17682c716c61ed20ffc0df043e39d408b8e5b0642399c18d8e63077e07fc07f828985121ea210fc0df043e399418783111cc6398418587a908fe182c724447f86161ea406f821f1cca0c44730830f1cc608a49cc80df043e39941888e6100c207fc08b8e5b010610bc18588632426080473780d1005e12342578e728617045c72d80df043e39941898e67061e398c1df81ff01fe0a263c78176843f0c2c735821f1cc2037c068802f051215d4249430b843e39841fd8d5b00ba045c72d80df063a399c18b8e63077e519c05e80ff009a142439e818306160ffc20082131cb90c2ea3387b52795087ea3381ff01be034408b8e5b010600bc10f8e710a160c2c6ad85411cd611fc30584b7091911fea33847e8a83519c309847f9b6a4f1a185c1ff00c2045c72d8083085e))) (q (ReplayFast.packedGroup 6 0x39b428f8e710976021c10084f701a2013404b8d5b00720ebc44b81fd838239720efc1df26e505ce0b1852c82571e7473840f9871a055207ac2fd28ce01743058829103213fc73986251ce9029e73980e71cca04ac14c8e61054603d46ad8e5f017a03e472e86bd0a26029c0fe81731cd507f631286a082e70a7c11082fd28ce0074026827b23261d44911816327c239641d181571cce15540df8074814f00740538e710036486472c412b9ce6517c73980e71cca0aac1518d5b1cbe00e417e80f91cba519c35e8513003a13142a485b10b7a39c405381c102563964491888705d2399c04181832782396a095c6bd0a26018400e804d02aa04ac1cf8e630c3a0e4207cc0f90d7a144ca28412b810a0074026921902aa39c41c680a70382478a073c2a91ce5037e00e804d015715540ab40a78a0e39ac25781fc807b03ec095401b9cba356c0b180a9016202cc00d8069007a398473280a71cce4acc1c6918a814f02a4058806900573c34730401b80360134053831524d5006e00e8029003600ac0478e6d1ce614047358625095e444a01ec023009a01a401e8e60814f39746ad8e65014e39840558e6701ce16f41c68e5d0802356c01180b109ee01342d780df0aaa1c3472d938504721e043f6929b0955039e73384011ab6058c05480b3052239cc72f86271666438c29940df89ee013406f85ae815739746ad80a70156398206fc5891cda14042b68e6a815701340119196814f008c026803d90b2248c1c683fd1ccd008e18f83211cc2248c733401d803a39ac01e8e5b0046141c28084131ce1008e01e8e5b01be396421780ff0046009c02680e71ce2084405380ab1cea0a2428f80d302e639bc9cd927301ea39747328d5b02c61e6a0b9c0a701ce39c40b98211003a39ac06f8e5903fe1e0c72e41ff814e02ac73a828901ce39c40b9821103fe398400e8e6b01be396402f842f0046009c1fd90130b36356c7329249051e203c40891810eb611fc09f8078851f007473581ff1cc2166c0138023015639d40738e71202639941fd8d5b086639cc30580df1cb210bc02f8211014e05cc14492490392399c94e86b7082e103473640ab814e039c7388023007a396c0558e6524e639bc00e8e6b03fe398430981730422037c72c842f00ea06f472e83fb0f9502ae00e8e6b03fe398430980e71ce2029c0b9821101be39642178023004e01d40de8e5d07f64c3c6ad93a71cdd029e10881ff1cc2007473580df1cb210bc053828f1cea184c1408e6706260c647328e632802392473787b110224e52053c0d1042207fc73080e71ce2007473580df1cb203fc053820128ce39bc732848f062a0c3c0a68e751cc61e0430980aa851f08440ff8e6101be396421780ff06420c6c7338e6303920e4c918421183fe39840738e71003a39ac147820128ce05cc7378e6501a2123c18a830f1cea398c30982df1e1e0842147c01d1cd6037c72c855503fe39840738e710046009c14781bd0392397473383fb0b8218346ad8e7505b64c3c73793a71cca4ee420a90ca85b7034436d428f8ab6037c72c828f02860e341f88e67003a39ac02f842f238a1d5418881ff1cc200f472d80df1cb2017c217802d1d2e4674731822105b64dbc72f82d7058a0ffc8b98e64862311dc03c9464851f0fc4733855501ce39c40118027009a0a3c1888e750512147c8d4860d221a0c5c9de83fb01f90fc600e8e6b01be39640ff8e6100be10bc1c9828f051247143aa87ab062e11dc7398257043e0a9472f4317885e07fc8ab8e60854b0a946ad431183fe398400e8e6b085e184c2ad9156851f039c738803d1cb615040ff8e6101be396402f842f238a1eac1478e7506364964731428f803a39ac217861304fd07fe0738e7103fe0c5c731831f1cea021421783111cca519c06f8e5900be0c7473381c90ee2208c108c03d1cb6007473585890d6239b20ffc0e71ce200f472d811b01be396421780ff0046009c016804d02e60fc40ff8e7508e20a2428f828f01a60e348ee81bd0392397473393d70b5e08441fc41ff83fe0a5c6ad801d0c5e39aa1f8c1ff003a39ac1f886391ce90fc606f8e5907e205040a180e71ce205cc00e8e6b00be10bc07f82890a3e1db488b863487e3512c00e8e6b01be39642aa81ff01ce39c40b9842f01fe00b42ad83f1037a072472e8e670c1a39d497293a28c1b147c36d455b81ce39c401e8e5b0a83021c209c5891cd90fc602f91a70ee2487c1c68811000e0a3c305885483ff039c7388173007a396c00e8e6b01be396402f842f0046009c737930f1cba06f42c494811cd905ce0118027009a035410080d30a2239ba073c0e7028f511c73040e781ce399400e8e6b03fe39d4309814701be396402683f102e60e342a04147803a39ac06f8e5901fe0c3c1898e631cce0e4c0a3855a87e3007473581ff1cea184c06f8e590396157c217807483ff039c73280df1cb2072c00e8e6b0abe10bc07f804d062a1d9c14491dd03fe0e341c98e5d276a399a144c02d010a12aa0ffc0e71cca0c543b380df1cb2072c00e8e6b0abe10bc07f880b02c60a9c6ad40e781ce51920a4c61300e9039ea3380df1cb2072c00e8e6b0abe10bc01680750c2639d407380851d7e398a073c0df1cb210bc0e5801d1cd6157c07f804d101647740b1838d0726104c72e4075a63e268c242403d80ea) (q (ReplayFast.packedGroup 6 0x141c403802301aa0fec6ad805d0906121424d800f273607f440c4023812e39ac01180a70a36077473840a78046029c73780971cd601aca238e6101ce0fec6ad804d015639640e481c3039606f47338e5b1ce239749c5808b221a398c73a86ab028a0a943ae85c12515051604b8e6b01ce511c7308023015639640e48e67009a070c72d808b00d6072c738910d1cea39cc0538e6f0d564e2c73182fd28ce05143ac87cd066a0a8c72f4149803a01340ab4145828a029c73780971cd60fec6ad80e728ce03d403c8e69092a10dc24541458046025c73581451cb2072c9fb4145812e02d62ba8e6a8047029c7378023012e39ac03580e7288e398417e83fb1ab6519c00e804d016a398c0a28e690076127407a88970ea2021c00691931cda09e428a838d2716075c7334145816a398c0468023012e39ac03580e7288e398417e83fb1ab6519c02e804d086e05148e280871cda14549c580d31cce0c6c0a4860b280e20a424a910e8293025c73580871cda145496f8e72828b02d4731808d012e39ac035804d028a05249c580d30916399c18d940682930fec6ad805d01ce519ca238e6105fa025c73585151cda146c73893c90f8a029c737851d1cea1aac19b83ff016a398c0268149267e399a0a4c0971cd6146c738851d0e4239d205ac0a71cde008c04b8e6b01ce511c73082fd07f6356ca33805d009a02141148e9727aa471430587bb0eaa03d47348437028a4d84a1c848d1cda39d4068865f016a0ae41ff83dd2556399a0a2c3fb1ab6029c737875501ea39a404b84a91cd503d601d849d2765029e05380971cd6143c03583fb1ab6039ca238e6128ce013410f81492716398c147860b094e39a401d80f5103a1d543d58073054a496207ac145012e39ac287828f0c16123421480f51cda39d4026806b043e05249c58e630cbe008c26942df837a3972147c0f51cda39d404b8e6b0a1e0134035821f02924e2c731865f288e39840118e490f52206c268421f81ea39b404380971cd6143c011806b01ce511c73082fd28ce013410f8e97051e12da10fc0e7288e398417e946701ea39b404383fb1ab601740118771104639d498e87c5012e39ac2878145009a182c253848d1caa39a4214803b0aea466c72c8163043e3972147c02301ce511c73082fd28ce00740269157071a075e1c993d88293399c287804d039207340df8e591ce239742bd85c30b5d051604b84ad1cd503d604b8e6b28d6511c305883f288e025c73580e701ea399c0118e6105fa519c8878555050215d472c40f5812e39ac21e850f004601ac07394471cc2519c026938b1cc639cc25781d726c2182c9ff857521a239640e58e70804702ac72c84f7012e39ac03580e707f6356c02694571cea03d473884fd0a0639bc73684ad235e4d84011869b24be397207ad4571cea025c735855d0ada39a407a8e6f095a14bc9db40f587f6356c01d80b1012e39ac07394471cc213e424e93b31cda1d4407a89ae8157025c735801d009a15d40ab4097803a013404b80b10155025e00e804d02920e349ec814502920a3c73383fb1ab6039ca238e6105fa025c737829f28ce0b8402681cb037a39c472e938128d90a961c6801d009a04fc9ec4149828a025c73783fb1ab6039ca3394471cc20bf414f80a71cea0b8424c8e6902920a948e09388854b0074026855502820a920a4d4471cc2025c737829f07f6356c07382fd04fe464c3a887b110220514a33801d009a01cc00393a9090a39742aa81571cb2072c73885110db5051600e804d015705140558148853f184c14f41498292140416f8e6c8293025c73780e7288e398417e946702920a7a16fc0971cde0fec6ad82df09324e9216fc0971cde039ca238e6105fa0fec6ad94670ace0a7a0a2c0971cde051414fc0a71ce9051607394471cc2396404b8e6f05fa519c0268509029215542af8e710b7a47ba04bc46d01ce511c73082fd07f6356ca33804d274e025c24d84fb1cea0b843058e73053e398c046831b01a6019c72c814505b6021c4508e6d0cb20e5216dc05d1032471444b92490ea21eac0028079028609e20a2c1c9028a399a14fd4471cc20fec6ad80e705fa13eca33849b05c239cc30593a71cea11b404b801d053e399c19082db028a396496d808b1cb6071c90c8e70828b0c8402681c3039606f472d8e711cba022c94e80d30d761adc0a2871e85b7511c7308229010a13ec1fd8d5b0936039c17e946700ba00740268819238a49243a887ab0aaa01e413c814305490a7ea238e610452021427d83fb1ab6126c07382fd28ce017400e804d053e471492487ab0aaa09e41c982a582ae396214fc4fb07f6356c24d80e7288e398417e801d009a072472c828f04f21ec48c987510196001c0ab855525d10a3e0e48e59071a4e7a144c08500ba00e4163822300ee1d443ac87b30f9a4de415a821106660f6c33e8818843f0c048dc83ff066e19e4269421185f60cd20eec1dd03963962073c0e71cc9080693e854883ff126c9d9415da7c2397207cc7a50eb1037e89086b8812f39ac73080df1cbe025c73a93a728c9037e17e8063040213dc00e804d230e39d428c851f1cda39c404384310976037c3b78819238a46043a891c31ce611f40ae838d043e0a9206fc01d009a072c72c83fb01be356c20b880f102246043ad80f9043d025e17e83250a32) (ReplayFast.packedGroup 6 0xd940a18ee4809b47b41f4803b82e200ae4d8916480470ac47de401d888a4b4a00dc26d026e0e2a00acf050191003e81a8030801b19d4897400b8ce6099448e400789fa073440c4005a4c60f8c1f48a6e80070f342134001828e000417e80e68003008c000800b1cd6000c9cd923b09fa4fda001c00107f6003c01180fd000a39b472e800b1cd6001c72c8d5b003639840018751233e464c256910f26c2155430593c510bd00160038e5907f6141428180048007397400d8e61000e39641fd8d5b02c6003c01180fd002a00040058e6b01aa01cc00684ad000639a4253822b0c1615546e6911710bd006e9e580071cb20fec6ad8163001e399400a802301aa02f402692230eb21f3400d8e6307e64904733401b802a00040058e6b00fa438a007c015000202c40038e590046035405e83fb1ab6013407d80f703a239bc72e8e7509fa003c0b18e711cc24acc7868e66802b00041c680151cc2006c27e8e71001639ac2b6923a8037001c72c802307f6356c737939b01f6397442c8e64802b0e340058e6b0162001c72c802301aa0fec6ad82911cbe003c737939b1cba058c9118751233e052c2aa925d1ce5003e0058e6b09fa13fc7388e750c6e077a005c0071cb2008c1fd84fb0a12141c737939b000b39d400d8e7080030004730800b000e396401183fb1ab600140b18e5d07424e5a002c0071cb200ec16f803b002a1d643e68751100e001c72c81cb1ce2002c0008e610056003c7328023273601bc1d683b100f239ac00e8e5f000a008c06a82110d521aac9828e74803b008c9cd80b9016e0fec6ad801d00ea39a424e842b08fa15549d1860d1ce901e60038e59039639c431881de80df008c01d80071cb2070c72d800b00023984015800f1cca035405e83fb1ab60074026806f1cc649049e5406fa782082c9b7403b80023984015802301aa0feca1f8d5a80570214002d1471cc5000600583fb1ab6001c72c800102c63974208802a8003002c0038e59004603541fd8d5b00760ffc000875708221e7c72e81bd1ede164c1014001804603541fd8d5b00e6005400080048077002c015c023017a01341fc40158046001c72c81bd1cba4e6c0e58e7101aa0fec6ad92fd00f239a42cd855d1cd5001600a8e65000e396401180d5017e0fec6ad805d103247148cd8efb0ea21eac002855500f209ec24a84770c16124473540158016001c72c802301aa0fec6ad80f71cba06f48c5838d081e003c04280832755003e0038e59004603dc72e81bd01f639bc06a80bf07f6356c02e881923361d44001803b00f2202c734849b0aaa4c5c735400b800e396401180d507f6356c73381c90016399407b8e5d02c600ac14a800b804603541fd8d5b00ba001c72c8e670392002c8e287ab0efa20643cc8751001e02fc0068e69002a39841c98f0d22ae11fc08b80a70c1601bc00881ff285a39ac2aa92ae802b0fec6ad9437001e001c72c8e6703920fec6ad805d0046035400588190ea20034734801d009a466c9f08e5d0522025c72f400d87f6356c01d80148017003c73380071cb2008c05c801d010a021c000800d1cc639b40058e5f0462231473480150ea2464c08b82911cc1005601180d507f6356c00e804d01ea01cc9cd815c8017021c736800b064a001c72c8e670392008c06a83fb1ab6090c0558e5d2736511c730839304ae00543d69193055a39a488b8751097e50b49e18555276102ae1fd8d5b0106396c00080071cb20074026816326ea4c02007c00f028d025e01180bf012d029e0038e590392008c1fd8d5b003a0134737939b01f6397473291c70802396c9ba8f6e812f4f0c2498e6a80eb08bc415400f800e396473381c9004603541fd8d5b1e1a0e340038e591cce072401180d5017e0fec6ad81631cba4e6c07b8e65001e005473493171cd6126c16d8001001a4b840654015807603d424e88970ea200348c98278801f0fec6ad8023000e39640b18e5d04e6399c0e480d5017a02e405b85550e1a21d414083b31cb6182c007856d0b16506421e84950952459c019805904c6225c15e9440801f0fec6ad80232736001c72c80d51cd64d4424d854105b5001e01180d507f6356c02e801d009a05242aa800701f603dc7378e5d001e201c03a801527c205cc73083a30aea399c73581bf0612126c25240158046001c1a8801480eb008c00380fb1cde052427d84fd27a239aa00ac0751cc2003c8c98015071a49647318023000e0b5c72f82572582399a03ac3a7002b001c1858149016a003c4038023000e03dc72e80fb1cde05242aa80d507f6356c00e849b09f61d0420b84831cea39b43058e731f06398c1818523038204aa007c00706161d44011800701ee397407d8e6f029215542ba85711cd639c427d81c100ea0c2413b8e66800f052405a8e65014e398417e81490aaa001c3a888072326003c04b829f04f600542404097829215540038751100e003c73280a71cc20bf41fd80232326007473780fd09f611f400a8279071a4a4a007c0070ea239940538e6105fa05242aa83fb1ab6126c737829f0ae2003c7384007803a01340aa8e65014e39840a48555071a001c2b88e70800f0bf41fd8d5b0046141c03a81c11cba4e6c2cd81ff08fe001c97487b080eb008c06a83fb1ab6017403a829f1cde126c04b40a7803a01341d38154812f492400081fe801f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13c2291c055229d1426099812f045913e627c81f303f62c5a27ccdd315110ca619486830d5d069633b8f408067295c01981a5184a303c5f681fb0e2e220c3fc909717b913de19285210d6912ee33790fe896f0f64255448d8ce2119c8d194750bc6154c6e48de0834b06946028033181e1664612848d22c906f60a181bc834b12dc61284bb15c225344a881a522a221e43f28bdd0b1647a42c684d702e247b45e68dc922ce414a25bcc25096e308c60e8bdd07721f245e644d182861342269c2311d7d045e0ea811689a30fa41b28478897700cc78144b78e5a00cc6078593259e0f3457044af851a0902246c3b9091a2f72255c36527c5129e37f83dd2406513c393448f8b9e17b2019c033184907fe32b81fe891b0fa45e6441d8a3e1a8a1b3c11f1ffd00ce01981a58b2e45945ee83dd07d22fb41dc8bcc824b443c93c40998bbe4c32019c033184a1bd43978bed034a308c4a5894f083a16145fd8125182e295c8a88f97086a21e443f887711060c9419683290662211c3a487db0ff21ab4342848f24261e8404c8367224a46746da85d721f10d9e372836721f217b42248252813330948a888830ff2123c60e8bcd05162d743978bed0e361c644a5894f2426455c3af848d03e22b8404c80a305ee0a8c753448d8e361c64246448f8e5e2fb40f483e70809123617285c91fd510760d28c23006630943978bed22a2220c3fc841d0d56480c5ee441d984a1cbc20e8bec88bb125c2174125834a00cc612872f17da308c092800b183a19fc20ec3f707ba2f72092c1a5006630943978bed18462d7419691511e76220c33b867f0ff230748348124859711740b3c657113d050632b82da806730940198bed14ae15fc60283b9179a01bc5ee40338066295c0d28c23184a1bd438a887f0e921ad4356832906621a1437a871511061fe42d8894b129e15fc6028bdd0906425c0f48742824b3d045e640338a42069461185cd03ca30948a888830ff200cc10792dd17da1b1c5ae4033984a15fc6028a5715c212340d28c230a4216145fd8ae1184a454443c87e5108e15fc602852b0a4a173452b894b129e25344a89425041216342c581711372169c06982f90066047c0928553088a119c9dd84e1182e0f2c20e85f50bda2d745ee8243048e1b942ea83c7028239e2019c1a5184614842c28bfb284a1734104894d12a22b84612857f180a1bfc2d380d305f2162c887858d137205c48a888810e9621dc41788790fca1e5c423852b0a4a079452b894b129e066416580910aa613d48e88eef0cea19c409c8b5d182e00cc24785ed0bde127422382470282059a247c5210dc617542eb81410ad2125c6d34141828204f439c42cb888a119c9dd8c17079617d42f68b5d17ba0b2c46641a5834a11fc0f28c2517ba123c5f684a587ba0832247c4a5091e15fc60244a5834a124e107847e891f069423f848f043e106c1ea448f8e56295c5708bdd090609bc5f6448d97da2f74241c1f121da47fc84b4481805e40d223fc72b1c7d06962a1872b0cda11fc3698c2522a221e442386550c9e305c60e85d10bda11147748517034911fe612847d8b2e27a20d2cc250cda165c39581a513d21b4a229c4670c8d06962bf8c050b0a11f4234855d17f617042a8847f0cda13c461285970e5625344a8871f0b5216440d2845288ff13842c481af15c2359c23b864f183911f6612866d0b2e1cac4a6895109ea154c028871f0b5206b4229c10d0cee1b649288eea885f174430b44158ce60f2c1a28df688271bdc049844522c221e43218876881f0934a31437d8bde4fd41be440d881a355c3448d58881b19ec33f8d54880f19c426b845709e5100628986c487f71764344861887e716b48c843f19d7e0bb21edc67b1ae6506a1d8c72f268d0ebe41686ac875b02148f342b9857239e473e43a7888a119ca0d8b3e874303dc10d437d86be0df21cfce8326c90e5677c8ac686ef0fa45c0409586ca21ca03cc3772416040c962920b00f24de2020c04108961d9404a4393849a211c3e88fe88723017c02e816c866f0f748a89165110616d419b434387ba0cd48b243378ff2425a199c8af111e22543e887e50ff20ccc8fe43358b2e16d42c6817123f50cce84b921d24150c6e3729082862f0f748fb431186861cb4001430b84720dca181c3f71b750ba62b8880485c300bc2f49135003e04e216fc35f1ca50b6e22e8f6485af1bdc8ea42bd80d645da15cc0911cf23db41668f86854b4bac245429f817a393214acfa11f490a3e33d8fde8503323c0fd8c7e8433039420083bf0f69030605b80c1043109e61588f5084ef198c89b83c084df0f2c6e040a7a66a09bc053426d879e09bc8a9422fa2da1bc2114c5a92321076e0ed8590843f19b49a6420387b207c49d041ff8c023b7c99a84531ee107f6396866f069a1b720efc3cf22a50776234855283af07c4093834a83a307c410641bf87a606c20dec71702d21d2c44041738a861b720aec32d080e3f2c357402f805e008409c414b9696049c6134149a1b61aac850414793ce161a0a2c3cd036d04ae22d84f4822f44742d740f586063a5a073c0fb2211035637a8553088a3aca05ac171077e16442668eb681630d7495a40ab8cf21ab2053c6730c0d025e1e8932e809b454443c87e5009901f6072888a80f31e4c0ba4075888a1334983406f87d2) (ReplayFast.packedGroup 6 0x1b5671086ab1c9d1ad605d80cf0a911a769f587108c0345849938f5089ff432483f865f217d072e0e081cb1ecd105e27f8d5c874f113c84740fb81f6152215bc60124ae105a077c72b0a861b7427880ef0159060637686ef0c7902b627880ad09d902be12191f480f30f4c35a8b3f03020f3c5728b0b06be240c48383cb1636046c597871b0e3a0b1403c83490a9e150c36e86d91646193c33b8b450e06174423b842f10a2211c3e887e510e60de42a5854d1e560924128873b088a1b543c887b72836380c9628175015e0ada03cc3d30d6a2cfc4818b0b07962c6c1e78ae502362cbc1628b4b0eb6092437f83dd0d3a47f43af876d111e225442387e50ff20e9c03c476d8dfe28245a4469d87ba1f3c3e890ef23b21fcc392872714124b1484b92030d0e1a140e0869c8ebf1b3c8fe475b87a60f2c58d83cf15ca2c2c08d8b2f23ea1f3c87786ff07ba22a4393875782e226c235ac46707a62c2c1e78ae502362cbc38e800b04ca0b2c35a8b45261a4d4c5918b4b0e06173c08f8b4923fa1fbc4c6418187a6046c59783cb16362c2c59c8181112a0c5a3aac17107d906061e9818107962c6c3fc84050dab0f74585418187a60f2c0c08b1a8b571c6c38e83490caa16ac36a43c5855e0f122d5c71b0e3a099432a85ab0d691d0e1ec87e30edd1b6e1ec91488d3b03941d6462d823e4d4a315cafd024e29c22ffc59317ad17f613283491f161b542d5d23f0c56139c1f843439d1e2422199c1510239095612a926684b30964131803084ab0f741f48ae8823715fc1e583d3079e046c386825506660d0c2c983371d7a2b9a1a1c33307960f3c1e9811b0e1a09542d5804d066b164c574433387960f3c1e9811b0e1a095419a83330efa320a19ac3cb079e0f4c08d870d0efe0952199c333160201345774333a1824ddc1998c2d1afa29d2199c33323fa35a43e7818911cd0cce0c9818d23f5095612a8c131672338c6348d7d155509567658ee30aaa164c19983351615046e08d83cb07a609541a18ee686672c2c572833315f10d0e1e783d30f3216342cb859127be155434d80150c4a0d0c6098b39155610e6093875c86870f74266859315ca28cc5a4835f06663f5c7578af9023e2d140ee81d30bfa459c08e4255868609541e583d3087216ae2c98afa88730d0c12a811b0b220f2c1e985ab023e154c34d85810872164c43e81dd0b1a165c9ef804d15d2459c8f886db0b5b047411645ab868609541e583d3079e4fe42c98ad88687095437a83cb07a60f3c5888c830eaa2f9a12ac11b0b1a165c1e7825506861a7c5eb434384aa0f4c1e783370b262b5a12ac11b0b1a16b42d585970b2213341e993df04aa164c1a188ed0ebe2c1c08686770cf62c24327875a84ab046c2c685970d3e046c2c6859704aa4ddc8b24255823616342cb83d30b2213346548eaf194e160458086f514ea049c0868d650cf6090c91e8caa82370f4c0b8811b0b2e09542ff86f507960f4c1e7862d0b261a743a18c830eab0d7c95a8a848d3b0f2c1e7887b0d391d0e37a87430aa64d4c22287571d6632a2316c62d15ba2c0458887439b8e4804341462d8dea18b42a99353088a2c4c7598b168c5b18b4320cad70c5e2872316c6f50686154c9a9844516063acc58345ff87a605c41e583cf0f323b9c76683dd1c0647ec3f3835723fa064c0c0cedd1671046e2c0876d0b160f4c984857d087a1454a0c81d30c5a223408d806b27be17fc0c0462d87a64c24a0c800b0eda074c2c5857d087a01ac0b883cb27be0f3c38d871d0f1e090c171826322aa00c48b385cf0c5a3bbc3aa86d507ae154c222864122a221e442385f30e861d5c85b85931605190632085f3108a213487791d90fb21e0c37087250f260d7c3ccccad0b262c2a3c9c0330cf6309a3c1c3c30f051e3e1e9930928321db491e876d07a64c24a0c81d30b1615f421e851500d60f2c9ef81811dde0dc40bf85530eaa1384904933f05d906061e9871d030200c405d80a108d242620a5c14b157d1e0e1bc8be08f03415442790788eff2f240268bd68eaf32943ab8cda8efb013461e476f87b2283a3a1c74317b11db61e583cf07791d6e38d871d0eb501e61ee80788ed707d484b47679de21f0c7b347659bca22a23afcb071d5e2c123aec1f11ad11d6e92886d48db72c5c36d8b148eb307d482e47579b8a1a0a3aac63107651d0e60d8c0b15be2fa40fa84a48e830fa439ed1650e2a165c43c858d0fca271239ac1fb03e22c02199c3d906ca0ccc32e46db8d120432362c83705d91af627c8cdf166a07c455346bb95522a2c0fa8a308d7335144138b4a8d6f090c45446b584ca2192350c6550d4101e63419203212e06ec03c46b1830a425a350c2651f151a7e1ee91648d3b2f5c6e38be68d3715c4984858c8d070f747014641967e2acc32081271835190665a8ceb1a7a2acc4978c1b06be3f5a31cc6ef0dda08f48a38ebf0c7918de1f491f68c6b0fa48a543fb8dfa0fea317c1fb094918ae3358e7a8c4f1bfc74d462589ae4a1a30dc6f70c3518360e381748c031404a46440181f61002165c675059509be396826e8bdf146ca10401b879e006a2ebc66d1dd1170e1a6896881af00d406b459b8e1219022bdc5190f5d14be337852e8acf131c9ad455ba92a458a2a0c4ff204514ce37c8e8c8a5f0f2c8dd452d8ce6382a115d10f0456)) (q (ReplayFast.packedGroup 6 0x157431f48f58b262fd2479c3d5259d104e2e8841291e340342c548ed85623f7a475c84510723f7a473ca6125ee2f1a471c1f10d8d23662c98d0691ab2bac2c98c4a91a32bf42c98c8e919b1334464c2b12645231608e81dd006123063c78d068f070cb43c148bd86720d1c069431f817a0c7c03f82ac916302fc0678212914f0d7c7ed48a58486217a450c455006113de27b88f8913f388c89d8243023e217a366c4451e561b32446c8830486047c3fc885e90fb093416f487b856219e47a88d991f7121d6363887390861fd2437c3d903f6450c25548659b92003a431cc2b16ea391c5ea485fa6d238f43e54855a02200ca416c82d17fd082e1e9820a85af32446868d0b198e313416b8bf6906f472c4e0482d849a2e723e2d10b009206da1a8c3510f891e3e2c98b22801300243c745ad801216b2291c0090a45096600482588a130024284448d801212321aac00906a909b6004826c83bf00240ef40a78012029a103c009040d08b6004822c90570024829422f801208ba188c009062120a6004882a807b002401e400f8012003a413c00922a91f2600493348f8b002493247a180123b6219dc009067507fe00481fe8f3f00248df478d801247c23c5c00922d91d4e00491588a6f002429b47478012454a2dbc00922cd160e0049032846f002411b453980124952261c009261d112e004910c81a700240694031801200c2219c1f1024e51fa1a7c403055e0c94232417584860892084c3650ede0f647729145080a04240c481750f1a165219ec67723ad0b5e1ec86fb06be456c88a8eb52742047c0b8832d03ca06fc5cb427f84862492096c521025908961a287ca80a7014c261420b8cea028c17a416d8e92437c357412d899a4c62087c0a3036903b62b6863e81d71c242c340cb90d23ee2064c6c71f963ee2063c00901461f2c19e834f26d206d43c7853909aa003205cc11102ad01ae9f6815680d3126482d40118bb22632004c06b1b760044034834507760ee420c8009122a229c4b08e47105902ce215844a816310ac11240a986be0b5a038c2430f9501a6034806b84160eec0084069802200246dd83b90776258445386fb06ba3cbc00480110772258437d88c90776229c05888f30aa601a423387cb138e391c48a4069802200241dc896107763cfc45340678cda378a01bc499203500561588dc28023209c3cf810f0022236437b871510f21f9400a87c5018e00dc1e883b7117a161409a87c901d9019633c8fb8806f082c3e240118f8a16140084019a3261d44065401181921e7c0fd8037002a006400880c70172086c3e280650aa612fc3e18ef0806f16043e24019826a0062008c79f0152209c038806900ce01940088d9f00d63dfc00480c7017202cc2c18f591102086c8dc874b0b623e040b484fb006e03aa059c79f01531e843e240118f3e1f143d08433015202cc0b68829002a060c004858310f222043e8874b02d200dc03b87510ea6464c8c2827f04f600441108e230259160e08788270f8a43b42c089d8886705b441488270012031c05c806b00ce160c2db821b1ec210cc7ad829b1eae08843a390ed21d64b223a3d20f0f3d16de2c287c48b071e7c41387c5021e00240fd81f703d203242db858306120bf44ec874721d905b6414879f0f8a1e8441387c5021e031c05c806700ca05b46cd878b0436220c2c190ed13b120a63e2879f10521e860fd87a09053209c038c6f70e2a22043a58169023e1f1406380b900ce161410d8070904f00543e2879f018e02e403388e30b0a160410581350192086c4ef83b703f625cc0a180719efa3d9a00ac7c50b021f142c280150f8a082c1db8585019223ac038879f0f8a161406488f51162050c0fd93db11d901c603887c580121e7c4648827076e25844e7882910fa07c43e2483589b6162a414c009104e043c4e48135105120b633889c6904f043c00489c9114e209c08f8009139e1bdc38a887710f21f44423897906be4d4c37b8009138e174437493391e5520a600489cf11a2154a413c009021e27244e786f70e2a21e43e888a723fa25e2087c10f1b761e842c0810f0b6200642c987af12091ee613080968607165c086410f80d201ac087863f0cee0fdc034806b0c7e1e7c1eb93290cee42541ee895a821f194408780090f3e0c0c1ee8978821f0024305864f0f72043a412c1fb0b75043e4e686511409005e0878016903b0f6491390e4903707c40de481987a60bba407c7d1101718b489d480786921f2a3f7c35d0df618b48ad47ed864a1f2e1e980a30cea0bda3e4c1710ede2302105c58104151ece39587b28f8b36f44bc47b98cf6272a25cc52109711ece33792ec8f431614064479f8f4226843cf88a51342155400c87af826a279a3d0c58513411e7e47889a100e31614038420b8b0a006204dc20b01350b6616c8e4f1306434a3cec40d21690b6616c8e391c851e6e33e85250d59061e85a90af0cbe41e20c2cd3905623292000c0010316061c77640018002061474e4793a28e0bba3c7c08b11a91e0e8008ead030e3f4a06cc0d91eb6036c73b40d981ca036473f4613a056407c3098fee8c231c4c43c885b0c220b1c331477f8dee19e48b086011d16184443f87b50e9203a4356477d83e62c2a0a5cabf0296330467b875d184d1db61d486f08eb70f2c1e783d300f22c645848d8f15c5) (q (ReplayFast.packedGroup 6 0x2fb43b783d91b7a062456484ab14353466398871e939b1774374439b82420e6a313c67b0c4d1cde4e68d188dd32a8c2c98a2a8bbb050c3748b31162607ec2ee46e98b26336c6f785dd9ff2154a2a5cb030b2632921cdc7db02864f8c1cd8221061209ec3d487370bba152c3744df78bca121c2278ec09bcb19ec84a4de380663efc5f54de18e321c6c1774dd39a9a35246e6c68921290b6e13482da9b8b319c2c98af69b872bdc5a38ad116323cb45844dc195be164c6054dbb8df21bec62b4db586ba30d26d5c4611f151b066438255000a41cc0b5816f03e2424a258c66f069209849c88793228e12c431f86c125d9366629f8d988f271e4c1564d5b8dee356a6cfc3b10f9d118e336853f0b02116c82884f5135e3c7a228c46308a21e2a6cdc033049a37d48fa8c3288bf027c22f4d99889e121c2b14d9783e2298a5b2cb65049a30fa6bec4671ec935ce1e7866f272209841a48d5fa1c6357661582f69ab71be437d8c5898c72bcc2c98c628bfb19bc2fe4bdd9e8e25ec4b549fb99d227de63789f713f60b145ee4c539a9a31bc5db8cb317da33a2628c03316be008c5ef4c2b80920ab2612cc2b184918be61f8c6114ca18bc6174c2ba74203d40fd8a76984b336c07a8ca498471f9460ecb8919ce008c6424c178b26336a607caf10b263182602cd390b262cea5fdd24507f92f761f1909517ba45925fac67713192fb6158913897bb1a4487588830ff242542858db920d22f360e0807c96c703942d144578bc2115a296c5ab0a59115e22b938e96bb164c5524b35a6a604bc0ff4665856243cca14866482cf19cc0b34b338e5e43f2593c4cb135e13b2135c67325090976135825d00612b864bd8e1a8bc717842f1894e8817102c95e4ac791621732545c0cf0a3e084c2e64a6f8b521732530cbd707ba2f9a369d43b0da5295e0a883b293bb27740f881f51549283e2c98cdc940b076493a49d989ce1b5a08ad135022903be4c6866d13b203ba4f4d15111061fe443c87e507ba42dc908920293bf14fc336905108b6153c4d784f5234a158a4ecc6772845273e89a913c939b164c59349cb8b262ca24e4c76b1651271e1708d96938302ec7e649b38e3a4a424d8c04b0aa5268e38e920c9343046c17a494f826e253a0edc1db0b5d266631f863d0a364be24c6c72b0cda38da4c1c72b02e525ee2cb8a2692f31334828497399b6164c58942a58a1e0a924b4c5b712b7118c99b44a98952154a4a7c1310061252e8fa936b24050a361469246924705f408e49159b9204bc01848e79d764a92431c12f0aa520b61ee83f68d0b0c943424743a5521ab2342c3d712a118ae13087ca8793090c3f6417582ea013462a82d70c562c8c46c8c9906ca0fa43808d0d04de15fc54a8b9d1a02050c1e48bff27ba38c2315c62b05af013416b8d070f1e013416b8d07199a326462a8d0d0d0a2ffc1ad85b528a63f8419282430f9620b2342c04d0d090b5e1de804d19320b5c3a18b2285af01346668c9907ea0b5a026c04d02ea245443188e682e719b40b94863a2a221dc1d88c9111a209bc1e4886291cf05d4026891522a221e43e88aeb18561cb4473866d268d2456026892322a221dc1d88914924730ac5758c39094a07c4530491598fe2bf46e78a70809b0134315c17505030f3413a404d924601340ba8915124631fc3158a7105024e82315cc7f1b7245940f2862a924705d46158c391246312c3178a6092470ef461c8c2b026a154c34f84a50b2e07942c584d9141918ae2cb847e82eb05d462a8c990c562c8c2c98d070afe2a543e28d00915f0ac447d47c582860d941f487c527c51d0e62a8ccd06b607c454a462b82ea343462a862b0e862ffc64c83b10f9e47d4121822510590ec61f490ef23b20ec48a54479828611e23e2c7dd129e22ba1d8c59707611d0e1de862b82ea326468b8c55026a34341f487010aa611143a1862b0b211d0e26694131a291a16666813507a2326462a83e90e02154c1ad81e5036e06c4270862b82e2162c8f685971b550d6e6ea87570e850b5e54a81350aa60f4462a83e90afe08a43e28d0102b612ac0a187df1d8a36943fa8165212d05d60ba835b05ae013416b8bc715d64fe40938a6085af30ac5ea86fb06ba18ac8ad417586b60b5c3428923009a2f1c78c8f1502ea2d9a491cc4d17ee0fa401d91148d0b32445ea8f191e2a05d45ba42d786b6245416b915110f21f94342895b124506fe0f281be9247454443c87e5178e248c78c93f91c0607945b3811f02e206fa342d15110ee1f6c8778915192e25ec6158bd518fe0fdc37d8f151ec6459446d93a11d6a1a147d4435b86b601344a5494f8b2e1f941d8c73d141d0d6e1ad894b189a253c629915110f223541d8885b0cea2d9c628896185620a3a4a7c915129d0d6e1dd835a8e7b05c42c6401d8aa600743a3435b86b6252c48a86fb0e79256e01d8a0e86b7252c62983bb06b5253e4a78c5286b724548a888830ff221e43f28c39026a0f44491920303ca0cb40d88b6702e20d6c3dc494b992e0eec48a894a92a31cbc1078002909f213c7b1494f922e314207ac3e906ca1bd484a90eb1b7a21e443b88830f4607043f287db0ff2142c7de83972406039407a494d865a4c6a0b6c67b02d9252e48b8c94924731541068c38922b45f461c917d07d231fa484c23d05810f261e4821e920b) (ReplayFast.packedGroup 6 0x21fc41e80110d8e2e82194d3e728364cac223845d16fe0cac16393231fbe14143b4424f9ab61c4443b87db10f21f945f688830ff222043a5887f0e92211c53c81f1049e2ecc3638d48849f506c22286cf037a05bc5d18ba51a59091e6ad871110f2216c1238ac516262c5458c82790efd091e6ad871110fe091c1278749107a19e40088fb91591093e38888790fca370a123cde51685080e1368e3f1ab61c4443b882f048e080c6658cd519da339c8498477012615ac22285970c1e11fc8d085528407356c388824f11061fe443c87e504062ad45228aaf1d16207453d4203840607c465b8cb11942382c049424f90ee1f6c58b8a2f165612dc583424784da38fc6ad871111061fe443f8749009a091c1278329040607c45be86c719790ca641b8aba849f21fc41e8cd519da339c4fb8cf2848f1c4444187f910ee20bc43f874910f2211c58b8b47145e23f447f8b4116562cec56786c7065244c42e88e8b08ee050c2998447048e093c0f485690d021532136c3bd04da1ecc2c3497f8d9613b228acb2512fe36e222ccb1903f62cda136c3bd0a2a029e13280a708b211ac2a8826c814f0f3ca0880a7026e154a28ac3bd009a38fc6ad871110fe20f428a8c6b18b6161a635cc6f18d631b40088c5698b7013432d8d5b0e2221fc41e8879108e321c515cc7318f2316c4fbc5d11e35145628a8586910b28ac6f7888519b514560268e3f0a2a356c388887f107a34c44fb8ce51aa733a40088cd093ef37944fb4d3196762abc673820319611456130804d1c7e196c6ad871110f2211c28a8c87a836111413083cf0aa604dc40d867500fe321a22ec67908ba02aa28ac3cf28220564026865b1ab61c446988cd519da424c23b80931f5e111424885151caa49e2698cdab1aa62aec5a38d31012607c4705c4450d9e06f26d5c87721de36ac7808ab49b57220c3fc8dab02864bcc2e28e0b1f6536ae43b90ef1e0234aa2fec6550bf9031e1e980c681370f2c04d47538ea648a239fc6531b55183e2a1902e80c3018439f428985f60a2220bc301082d09b6307826c891b4adc24640a78c1e029a008c7030021175638b88770fb63c642ea8b8c9cb328d47968a4a9c6b4f9c22282431b2d0e6e02187db06ba25bc1cd4d97841642449834ba5893a439a2eaca4516de2e9425b8b7c888f111c2ea85ec94572c4c51581fb16612bbe50f8a5f15d207cc61e4a1f943e164c6cb4a1f95de07ec50f4add9d92214e71a885315b9394e2e980ee8d9b1c5c43c87d1108e174c366941a9c9b3c1c5674e3f80360ef24fdca65024e2bc2302c64b0c091d4e7ea87529043443c276481b8cea027441044b9864a12e2258d0ab1c5a1264853401b8776006a07ac2f701ea0bd2197c20b0f9603d619c82c2803703d419783cf04c2504433a8e951c86006c71c432f865e193c07a83b70cea3a54005865104c20aa472192810f960f3c1c5811f0dea1c4c43c885b055e21dc33a85870aa20b9427684cd103612c499189fa903725ac71f83b119422c1c53d881b191138fe5348c5b15ea30cc2418c429b331c649124cdf9d7e18fa4dbd15102da21fa197c0f5065e26da643c57f05ca13b4629d10f05b126de66f86751d2a0f3c13089b7076e002c026941118a6154c09b8385045a20ac2c38c871f3e0b942764cdf84c2451c1499280990f4c1403f82e50c660b62629c6751d2a098422a84690aa2077a4dbc66f06921b063c9804905ed12c64db8c78865f0eec07a83b7079e09842c0800b0dea116c2a99229023e1614979873127220d242589051228e0ab436b84cd00da19dc38888791102216c3a586c107ed05ce39892f281eb03d432592a081eb0edc1dd80f502e60cba34cc3d1043d05ce395864f131a4fa40b986770d320d54086859708fe30960e7858c91e310244788402813f027c02c40f581ea309409a8146984b03d42c3832f0cda4f7c22d89970a7e13d41a091a5057e36642b185531c8604dc098894f0c62291e116824081eb4f7c07a48f199be001246fcc8718490cbe1db83bb065d15362a687388e832aec52393af20d21974163859711e10cbe19786f50e2621e44238c5311be04d42a9844528361d0463c48df8dea1c4c43c87e5108e370c46f8e4d1ca626dc31293af1c8e090c71f4e53988a29ac61a83dd03a138fe37a871310f2237c42d8625136e3acc2228553129e419c14284cd1d3e09024dbc6f50e831d0465e48659faa04d404b941106d621924cbc3890aa525c67ea8901a452114404b48df91be26dc48089710406265a197c3b7065d38e69ef882a906f0f8c70590e7159e0744522432f87761bd438888830ff20cbc41b86f50e22220c3fc8741191238e45be4cdf83e209523dac59319bd0cbe8a8887910b61bd448b867b1f92321c8ef8fdf065e4ebc19682b10f6920de6198e3f16dd160e15e882a81eb03d41e88135106e04d438490350b0503d638b88790fca211c3058e4301ea3b54726c5cf0bca179c2f6894f1de503d6607854b01ea3072724d0351c8d2da6560859316d1160e09a85531faa391c09a8fd5012e10ec49185829c8f0dac4a781dd0f15390e1b5836d070a07740074e3f988638f619692029c730cb48344e3787ba245a3a1c6fb0e2221fc3a4887910b64ebc2e989170cf63f247c883e90e8538861f484aa9c1741a435590949bb7050c6ed93e297db)))) (q (q (ReplayFast.packedGroup 6 0x7ae3888879108e30fc9f382432836216c5e28b6507362ba495f8c28821304240f4c0610f5e0ef20f3c3d928550426030810902b3195c16d83bc8213018471f8d5b0e2222043a5824703de04240ac81e70b0a07da0f3c71110fe20f42b58451092a22043a5887910b6211c9f3941b2656011c222858503d207e4388887f107a15ac22888810e96079a0f4c1eb144504260f78109048e018471f8d5b0e2222043a584b703d211240fbc45b139907a66ad871110fe20f42b58451092a22043a5887721de1d2443c885b108e4f9ca0d932b008e11142c281e903ee164c51f806507be2aa225bc71110fe1d242c284b70b262e7c03283df1a3d12de5648065165a0f7e32c846283df01840f78b3b0b0a164c69c41ef80c207bc58b85850f6907be0f7824708921af46de8b07096e047c779809283df2cac54e8dcf19a9042671f8061048e0f7c1de810902b207bc5898585182d07be24a8d5b0e2221e442d884727ce506c9958445008e16140f78a2303f3164c54241ef8e2221fc41e856b08a222043a581eb03cf1b3c0a181bd02d6079c0f7889683d7050c5888553023e06f40b581f903d6225a0accb0f0b0a164c667410984c20f3c6ad8515021205642c286e882b350440ac871111021d2c0a18585042e22147b384bf0bb904266ad871110fe20f42b58451092a220c3fc88810e9621dc877887910b61f9442393e728364cac22280470b0a07a40fb8593021229d20fbcefd145107a63678143037a05ac0f481f7112d15ae2ec868b08f6185a28acd5b0b0a1c4444187f910f21f9428a85930212326a228c5d90d1a3c221efc3bd00c20f3c130941102b20f7c2288a892126112410b86bd1ece3e140de445180c209841ef83cf08921af46de8b0708a2047c25b44518716264c2288552896f06f42c98aa68893161403043df9656164c2c28d1c848f018471f8d5b0e2221dc3ed824707be2c542c984b687bf1c441ef88770fb6178c3888879108e112225bc58519b91126a0d84450aa6047c2c289dd037a2d7451643df99a62ca46e78a9a849f164c68d4247889233b2030c061048e013413483bc848f091c12783bc873711146cb424f80c238fc6ad871110fe20f443c8847026a0f441348553088a161c127941b043e31aa127c87f107a31b410f8a2a848f018412383df049e2f8c66582450d9a047c9a98cc6849f38fc0308741048e0f7c6ad8711073612dc02686030bb221fc3a4824f16a601945fe44b79ab61c4443c87d1173600cc78c913b0c5a34221cdc39b1a1d0f7e134804c848f018471f8d5b048e15ac1de871110f2211c09a82690aa61114a0d8ce519a217641ef4247877a1b8c123874100c238fc6ad871110f2211c43f813507a209a42a984450b0e506c10f8749107a12dc0088dd2896f2e840328d26848f1b8c3a080611c7e356c3888743048e180c123871110f21f44405887721de186a123c71110ee1f6c43c87e50d02091c3668e59096e2f6a123c949155a091c60a474390ee1f6c43c8847026a09a42a984452836178a371c74100c238fc6ad871111061fe443b87db10fe20541de813507a2154c22290750b0e1124134821f0dc509a613487528dc7196c0498aaf1a4a35345da84770d8e12840b28f38873725245fc8a91073633ea2b5cd5b0e2221dc41787db1512424c66a8ced08ee376c2b4856b0dc61c84746474180c212441de468198061b34691432f84ca097c197461b9bc6307a1cdc8790fa221dc711839b2275178e5568d23096e32ba2a6c89f006504660ac815b023205e2248cfd508bb390c3dc44499a562ad425b8cb680c301841de43e188ce0cf632a8f648653064c363424f88ce093a136c6551d01093e43c87d110ee3cac74342479bea0e6c122406180c2080e134930d256e178c9a9406180c2161a09ec59318c901861368e3f1ab61c4443c885b0406091c030872b027a30e461f8c411876174c74686770a8619b449080ee827b356c3888247027a220c3fc887910b6211c127804d0bb21cac1948a6518ae150c33681f11b4214ca194d41b088a0ca451b85d7119a2972194c72b03e2102419285430cda175c19e86d8849f299c61881d0827b356c388887910b62b045798af10126150c336844515ce233427640619ab61c4443f8749107a21e4423865b009a31aca0d824f00c2310422e8c4480c3356c388887f107a1d2443c884728361124222844710b64cac9f388830ff20ca422e8c5d14d611dc0e885a70aa6186c248896700c204f47d7432996da299c4718c74849f2bdc576801115e5091e57a8a69188607c42528c32840709b471f8203048e093c6ad871110f20ca4611424f9ab61c4443c824f0fca0ca46e78a411e5a29da194cd5b0e2221e4423941b088a154c1c3821e849f356c1278b0d16262c5458785d307bd093e6ad871110f2093c026871110ee1f6c43c85d90fca2fb457f86890a65093e3f28acd1e5a2c12123cd5b0e2221fc41e804d048e093c1948d530bb21c4443f8749107a21e4423941b08ba335c1efc6891d190ca6677874319c9093e0268d5b0e2221dc3ed887f0e9221e43f28bed049e0ca41ef8a4100ca2ac21efc71111061fe443b90ef10fe1d2441e887910b6211ca0d845d0e810ca66ad871110f2013444187f911021d2c43f8749107a216c42381f103a210241c883e107be0ca46e988830ff2) (q (ReplayFast.packedGroup 6 0x3fdc80586ab2009228e6a185991a65227e33d8d4e8e9b1bbc376874c912f3d7c2c648379a7a164c59f441d8e1218fc20e857c903b149c2dd429598d235146a182951a791ac686b86b11cad203e24c9042901b1544400ce430715187e30f85728f93409c24d901e8ecf51243b347458f921d1424c849d21511f268528e250936428a3e1c49d093642323dcc701075d1ed6276936105b11ebe3e18db08eff050c15c406f99662ac4637806f1a4d1d1671384971c511b6e6d386db1af636a236acc530da90aee68882ba8e83013454a40f981f21d12034c0690e81085605e80cd04291a3632f84ff09321a323b4cde91bda125c6f347418e8238023a9c32117f51d0ea0793e68e8337ec24b8dfc80d301a424e849b20b101a603490648dc7385c24b8e188db7127424c8faa8cbf392c709865f1cad1b5677584ee8d9b1b5472b46b189364372346d0d7219e197c84043af8cf60eba345c2211ef246f2340c6ef088518be37f8e848c572a8469081f3165d189677f8d428c3711ac99b46119d321c4a2f1c84710b6506c7e390728bbb1bd433d86108bb7176c2ca45d58c4a16da2b5d37f0a9b08b441344b98cde12e2187c7cb04160c3c9884547a6463f7c2168505100114e637b86f919a5145670d897b1d4913de0be803089730d24145864f1ab912de34186b123f912462e78d84891b19ec46e445d8d9e3c5a228c59315c51126046808905e90e6e2e98e351d650cd6995907326460c1c7c742db91ea2b6a134c711101e21e212ace23048f090c0a041f983e62e1a0fbc1f108b1079e9a9930d037f04cc09787c8814f4d4c9868133025e4adc3e4407191f21e7c006406189ee1f2a00dc445023e263a00bc061002e006c62180710afe3192038c3371865006e0df83bd0406005c0f3801b03ee1c5c44187f915de01c45b486c71b8901c61de801b002e079c0fb871710f2220c423885b15de1fe46078b690cda506c9f38409088a0b1c2a99323026e133427984ed0a8e029200dc3bd014e01c41de82610036018408d801703ce07dc38b88830ff2287c33a8409064a489417b90e30b02196c61540718e2e005c0f38061077a006c038887910b6211c9c882af023619bc607858128364c8c6b98445099a25fa0fbc3351879079e030857f03cd07be15886891fbd079e00b83bd04d248a42228717293218ba0dfc57f00c1007633d8fc9122e3d1c49e86ac802f01842bf801703ce091c0f380170df61c4443c884700c200740df81e7002e1bec38888830ff221e43f287d100c200cc711913b023e09520dfc1e7002e1bec38888790fca07bc00d8269026a07e43b78dbd02e206fa0f7c1e7002e1bec38888830ff221e43e8854c83cf005c03082db002e079c0f78ce703ee1bec38888790fa20ace405803283df2e3437d871110f21f440fb8d9a83cf079c00b8cf30df607bc159826919cd0ace00d8ced04c21c4443c8847291211143e584b911f107be00b8033002e018408d86fb0e2221e43e88c8923ea090c3e5820b10360fcc985853883cf01842bf80170566091c03080170df61c4443c884703de0acc00ec2690afe00745578d3903ce32c200ed2291faa04d41e88dc908aa0072159c0170566018416dcb170afe1ed2159c1ef002e07de00d8ced04d248a48318ce683df07bc37d80170e22220c3fc88790fca1f44030803306ba44ec1bc811f03ee09562bf82551c6220749a98cb084ab2eb452286db16f907de0198a89171a4fcc7188b170212339a0f7c3bd03de07dc00b87b3048f1af46dc41f9a45211146588093196d07de00b8a890df61c4443c87d103de2c5c9f980330f661ed20f7c3490c560ef200bc01704060ef2038c2cb00e107ae29380aa82131954246401780c215fc03083bd003604240f581ef03ee1bec2aa8eb3088a16042a986fb275e3acc02390eb10f2216c99585d311061fe4423804d11e2111c00b9067099a41cc991880d058e02562c98ac2802f43ac43b87db10f21f9437d83650ede44e4159809512de005a0f7c1eb21d621e44238061245215fc222941b1b9a237a0f5c01b00c207ac0f78b130afe305a0f7c6fb0e2221e4423941b088a154c2bf9067099a07bc12a8d6083df228c50741eb8df6042438888790fca211c914844528363072084c6fb00c21c4444187f903de07ac248810903f215fc00d865b04c20f3c4428409064a19d46af928083f31ecc0fbc8851b7107ae030857f02e61bec0f5871083df1bec03081ef0afe25cc4d6845c83df1c44030857f02e607ae43c884728361114914885b27220abc99184cd03d3419c2a941598b262872084c58100c101c632a8d7280c301840ac810900c207a40388af50b2616146324071821207a46368e3f18e607ac0308d5b0e22220c3fc8879108e07bc019858500e107be831922880e3319453481fb18da1754204832500e24d920f4c10900c207a40f78585181d07be0f483bd03d604240308e3f0b0a356c3888879108e4f9c44187f910fe1d2442d8c6303de2da450f806508120b1c99184cd20a237120f7c3cf058a356c3888879108e506c22293e7008e090c24a88830ff222043a5885b10fe287c2a986750812101408f832505fe4a0447b82af0cf24c8c4b284cd02de414453541eb8212018471f8d5b0e2221e44238a5f1882310c61f939d283607ac0f78585187907be22292290669) (ReplayFast.packedGroup 6 0xe407c807681670eec1ba8cf519e233ac37e88fb216a0aa4155908b0f8e38ba056c017092a0dd40568abf19ee31f466085851a8a16044378d34815b446406280ad01e203f437e867f11b6174449c888f1122224c42388490e92522430c86171f72011c11080b304a61e9440140fd98ee2efc196920307621fc2078ccbb170219fc46d91291f7102b61a18cb5015a2ee2062ccf119d6311c5c88c8b0cfe236c49c8365111e224c3f287491e620f02056c94d1129013e0028585077605cc027407ba28e337a027c04f0712279c002404f877600140628901077603140028651009e0a1414b85850b021cc40a38387129e154438f84870bca26a4221404f87760314002807b015a0e2c38e804f234a03062608992809f0eec32882ad139a013a056c0050ca202b425a863f248a4d0c2c28581112d02b61dd80c500f6194415691e5139a18fc2438131026e291c4a7407b8ca20eec0c0874d260a121c4bf878b00f60ab2029c5931a89013e254863e800b0eec48283bb0c16014c1558049054e0a8414b800507a2005c09a838b07ea44640c084a30a3a1a8c17c9055211240ec0608eb0800b014c15082a700920aac0ad8005079e02b4a0240058776014c15582a705420a5c00b815b22320fd4024800507160db40c09245260a4c0c109815502f203f2002c00500a60aac14b871b02fe013c882807f01e21e020bfc15b0aa505e67928f9b02be40220adc3bb000a014c15582a705420a5c024804b070e01fc05e907d260a206c31f80170c16446415f857f221e061a029c05307a2056c130827b07161bb4187415b82fe001402983d1077608bc13d93f10afe005c1fa82d72232077c400825b04ce0a6c1488383239a4fc422a800f02f2056c46289730c1618cc887893d0eea50cc0c3427b826a014a117c05307a20a8c43241df89ce13942e581b682ff48a402940ad8c720e2a029c0ad00a6136400285bd0b15014e0298552824b443c2c5405392ca00142bf83bb03be014c1fa91190962443c83340ad877625940ef800500a602b413083cf024a15442bf838b0dda1bbc31c817f094618ec7a78293260a3664545417f886e08bc79a871905261e4a092c0ad000a15fc029812505b102b6002896500a60eec0ef817f0afe0fd488c8973221e4c5c11780bf0e3202b2117c55d158e4c5a0bfc553000a15fc02983bb12ca077c16c8997070a04dc0bf41df8e82345c5918ccd18aa345433d934882ff18c436a82ac81fb28cc55f8a8d0f062922029c00507760aa4151829906d62594029861d206a09ec72340538aa60b5c02985bd0495014e1fa91190afe40d413d84691c8e1d1c0ef86291432263c1c082e90b4e03f4375822d0b5a24240bf832301a6417c02940fd8702086c0ef8747223215fc1fa822f0de60af4016811d058205fc19180d300a71c6c222876701fa014c2e685970e4e223c20e88472836356207ec77f1b4603f23b3c7f30fe2211ca0d88fc857b44641fa803113ca090426682af057e0af414f8f5d02ca36920f1c5bd03c5137e33a80f4883b233433d819316910e0644f8d5083c7171c0f1853686d700141dd8385070e154416b862907ea005c88c82950e890b269a1858c857b0af447a890f18f6050c69942bd957a086c47d8ab2852b0b942de883484f7023494080c484372af433d8abe818308847bc827a800b00141dd8904812f23fc5194005800a0aac15082970182025c9148fd50946013c15e40c187760014155829705ae01b40608381079e0e1c2c380eb0aa60314222804f046e01fc05e82e9023a10740b8846d14521f9c40984a081830eec00282ab05420a5c1fa941104360e2c1b585870b36005c88c80c10062013c2a9421ba822012c1c2807f016e08b476a8586800b0eec14a83f5000a005c88c83bb0e620f4438f80eb1faa48a409a860b1b92203472492f309be13ac11b829b052247340db817904364c140c3c1870591187e3b387af1b2900161dd83f5052a085c30f83cf070e005c002911905d21dd6716944920111ae6716900902ca3c9230fc58707760b5c1fa82950e62005c88c871f25e628bc2a984e509be162c2ae8972852b0eec15482a3052a0f4491487cb146d0a5639892f305ae0fd430585870aaa28bc2a98445146e0e0430f861d002e446435c852109b2162c2cb82950b262b4c5a58fd916351ae610b898f0eea1af433d86b8946f03144064a2f870a04c409b80c510551dd66e890051fba1dd48014a2ba3ca268a4fbc17f0239264e26384f4920b041400b83f513ed1e062e6930512090ba68e582e90b19031600b80c3018a264a164c2c90f0128a600b8a290b262ec46568c690046350a514cb4916162c6c91a8ad2943f32d41588bb894333c84791849b1b11283e6f984f293ef44643ce49dda02e408424c8dde8eff311c5468b910efe3362457cabd14fe2acc4578a48939b4c144bf49938d4602341fa8a131252267450c911920f5263e85690b3093638ba4bfc31506b125ce71690b1093642aa3cec65b0f390d0e65a8d5119d6426c6a540c181820d0a4b2c3bb002d24f655e8a7f157e41ec524491783e607c467142c9a0f242241648eb091ff2aac0fa8a8c91fb32fc1d88c7a91eb31f4478c1431a69237e00b911882bb28cc2c98aaa800b001400b8abd149228cc55f8aab151a19ec0fa815c8177033405d8358919b))) (q (ReplayFast.packedGroup 6 0x1194102803c81d703ac07d8445027a02a433a86f5084a1f2c12193ac81f704f4075820501524c1c47c850d1b06160417340eb827a02a438b8879108e4da408f80eb088a506c33a80a3006609fc77040eb827a02a447c93070a1a03ac2c080fb0a9211943e580bd103d03ae47c9369260e04bc973858707ea12b496e80eb0e1e108423287cb046201ea075c30f2222148c1b99430815304f41e682750362154c1db813d034e083c10282e70b0202a427a84f30a1a360a054c13d076e081410782e70b0246340cd812f27be02a407585090616107c2f7858c883f37ac23e857c815304f41db820f040a1c5c43c811f05ce16042f5804d108e1bd4082865b015210ec121841f26c211e42878d82883f474416c841f09b60ab40d5868c883b154493684eb16650ede09e8281076e06c638b844510f2211ca0d803307262df40d88b6e876f154c08f871710f2107443c86f5076d10761eb87d10dea10741fb843b0cf6281a1dbc43b10f21f4409e83cd083a281c33d83b686170c2c378447989de069c2a9443b80660e4c8ae8b7c886f1354277403d854607f43d09354801b491401e8d7900190fd625f84c511f10f3e0518d75069a23a49908464876f21e4423941b088a21fc3a4885b20e61ab435784cd0a420c942768719084d02a69f380331e3202a21b3d1fd06ce380a0d8d15110ee1f6c43c87e50dea0fa485c8413109e4b120c8d215032206c2142c5d10a6504f609e8016831b19dc2f1413d800a0edc09e818d0796454443f867502da21dc1e7859324fa0a121e7c26f03190ede37a813d1d6611140c683cb22a221fc33a816d0ba621dc43c826f15c6190c584413da2a221dc1db83cf027a164c1d88ca8879f49f40c643b7a2a221dc1e78b06831b00141db83f507fe454443b90ef10f21f943e886f5083a10dc2e98eb3088a10ec23c83e923da28240c68a0688f3190c5a6443ba2a221e442393e70ba621fc3a4885b16fe2d3c33d8fc91f22092481686ac886f2df41d88b6e883b454443c87e5108e3c6401985d327ce17746288bce876f0fd400283b6879f0ec457a43b7a2a221dc87786f5076e0f3c1f4841d159e282456843f5800a0fd421d915110ee11e421b915110f21f9478c85930066008c5e4447988f2164c5bb44799e3217fa21dc3f522a221dc1e7841d086f0ec45b4441da2a221e43f28f190066008c56a43f58cda150c1fa8677044d0fd62a1866d22a221e43e885e300663c6472643cf95863c6456b43b795823c6456a439986be36d21c5c87911061f443f287f9096d0e1e14585e8870b28e42098a42870719fc299438180fe08744d842d78bce0b5a1b6d035118902fe05f8a8a86d716044ef431f862a0c7a144c0e1051102a65be80a917750d0e9fa948486470c8421342f9a7be209a178c79f0b150ba637292b485cf154c97d8896837f06fc2a942d786de12ba079c0f305ed0af622290e0850b319c1d88caa84f74c24902934284cf50c49834261887608ba12dc66b0ca60bc2129c8eb27cd08be88892f084271bbc2d642038406317c3818c7684071c143838d2e83bf38743e186e2830f2b4c2c98bb082ff135c2c8858b21ee06848f784f082f3053c9bd928e82cb05943634173864205520adca1f1a9d014e0298b4a82ab36cc930858c81e307ec078413f8df21bdc691413781561f846c541318d5a03f629085e2800b0edc00240f98a8624844c640f183e22b2a062ca3f0167164c50d400584060eec46f80b3000a1ecc05980050d3203f407c8965000a02cc39580c518e22be40f884050cda1c7c1c38553088a1d9a062c0fd01f2259400280b30b6203c40988b491206241c56980c5167d04c60f8835a81e32c2c0f88df90cee03c489f40fd92ca02cc0028a6d0e022af445786770d1226343278ab881f302cc00287b3077625946758b91188e322c1b280b3000a33d42e982b104ee19dc3448cf101e3193c4c640b381e20eec00b9119000a02cc6a18cad18d227ac69e8aab13de1c041b280c517624e441578fbd1c0a23ec3f387eb0fca1a4434787df112a1fcc9f183992296101409f8b62818b0d94380802305621f9c3f58e0511f61f7c44a832b064e1a3c9f18399229604fc2d140b381e20eec00b9119000a03e40628261079e0d24337939105ee0abc0518017016607ec20287f30fca3ef42c98af8818b03e407883bb002e446406281fb080a1fcc3f2885b01fa31ec6388b710ba60ac491a866702e213342c840fd83f60d6a062c3bb002e446407880f901fa2af44728a49156629b42e982b106ca09dc34481351c86051c1748dc9018a2ae207ec0170b262d245198af915a607ec3f1802281f303c41dd8017133a29fc61b81fb1baa164c2cb8599161637e48f48ca307e644fc0aa92291b921c242c1857c81e30eec00b800519ea03c45c8826106921f2c77340f1a232311c6718a8d19160d9423c8cd919d6174c4de82b104ee3b9c34481351c860ba46788dc9018b248c71c40b3946629b4455876a80ef245c03b81fb167102b69b0858b235a15e49b84077951a245c58d403785ce1a5c24e8036809f19b429f812a800b080c1dd804f002e103488c80051ab2355c6a88cf718fa330437e93bf11f6223c3f280b50edd001602783bb002e10341fa9119020a00140568261207a0b1424a8375016642d415482990556422c82b8e2f0662) (q (ReplayFast.packedGroup 6 0x23ec3708276801b10e418a800c88731f2c269846487930f7412f43b795c22552165c4e10b210476458829f001249c408e40dd84ca03746be41f783ee1aea06ec673223e001400583b704b60b2c94a811b00f21a3406e8477199a2ffc64c8439152903762fe83b7246e002c33985e10bee09941658005252a4a6434c840d023601e4346825b0b9e17ac1e487030c2e214442b87d11066037234cc5fd246e17dc132860481bb001485e904705560a6415483bd008e3914835909d071a0bf442c80dd1e5615a21e4c673246e17842fb83c90bfa0b2c1db800b25324d4c34c840d020a408234cc5c125f61632346cca31812336421c8aa087930b2ca34811b0b0d0ede33983b702361c7a1dbd2370dd61bbc165832f0bfa002c33993530b0e4a141a7c005002e047c1a7810d0b2e0a6413dc27b0b190d3e1a786890cf60edc9fc8cb8869f00cc9fc87a6800f001c926425b84b632ea12fc25f023e47f43e787d123b21fcc1a792c484bf028c1e99369036a07943aa425b8d1a097c67883750d6e0c9412d90c5055e1a642328bbf0562355212dc6b7064a0dd412f8cf107ba1b6496287e50fe61aac6a086d507922efc83b832d1a96355c12d860287930f2435b46d984861adc15782c7177e082c36ac3750d311ade1ba825f19e20f74201894b0fe61f443f291fd258a047c15782430d32082c83b93531a951aae12f8cf107ba452455c469984be33c41ee8c21168a10cc55c469787ba028c34b87f30fa21f948fe8d931c051a5e84b920303ca0c9486687cb02e21ada25dc72d0975097e65d86990d5619cc1e5825f0d2e2d12369cb350c05097e34c86ab1416097a355cd4b0d5635541dc8c77081a1c041f48725111e1f9442d9073099a27142c846ab84de1a660028c210d322d145df83b918ee355465d8ab927e61f3c8ec80228d330a045df83b918ee355465d840d03031c040c046978b26441c6a0468d800a3082332c3cd0ab9181630281048c7b0014019463b8cde2062319c01f1b5d00f663e803d18dd170e09b8032872f18b49fc416d82da0e5c68584671a2e154c08f93f9192d12f6158823b847647f21cbcd1722a221e443b86f51a26174c75984450c86325a15bc701072e43a48a5405b80b60c5a0b6c00517f904b60b686331986170c67c812d056e12f4121863b1892388c3e791d9172632340118cfc8c7718cc1dc8cc2856f18cc661812d0e5a18ea096c12d19f633fc33f8fbb1a02454415b8cfc8c77170c2fe8cf88c730ac491991fc8c6718cc64642b78bb221e443f885b107a503415b86168c6704b47dd85c319f20d7c1ee86331b0e1c94121888f112a1f943fc8629224e480c58e82af064a0b1c5c98673103118ce0968cfb0d1233f22e1c9bf138604b467d8fbb191a170c680863187ba12946c78f1907ee459475a80e503820c1c33f8e0e8b8717ac66182a5877205d2065c393019505b60028bf2825b05b467f8631058a04b433b89c3137e340437a8f3b07ee043438982ff039a21fc3a486ad0c6624aa0b6c631054a33e4096867719fa340437a816d07ee1c4c121887910b63f7c15785c3198618ce1ee8c8c8c632e4c0028bf3054a33e478c8d00854b115c6808c49000a026479f8bf28303008c1f487fa825b00145f98d01025a05b467c8f411bea31220b6d01119f904b66808cfd000a2fcc121809919f209345c986f522a221e443f8eb310b61d2422286750302193c67f867b0d5a05b409690728303340404c8cf9088a06c4145870b0c7e060488782a524f118a63fc87d90fd612da30ecccd07ba32622ffc7c91bb917be2cc84a686ef0ddc5b845df829e27da2ebc3e914fd116617e8f4283ef11640f981f719c1172e2c98a308b5b06c42c1c70b0801128e78a8854880306c42f5866d0802128c94f85798a12154a251c4450bd606c420085cf29251006327828b094618f422d846908aa209c002866d016e4fa492d8dcb00fe100415644a39b92193c14592470cda4a7c3788827094610f42eb848988aa110c244858689971b4c265441f883e35c212fc0a3080e4d4c12f89148a9309342a4418d8a861cac336818d0db1157639792948a9300145e8453b94920ac453f45338b8222742c641cf836e073c0da449ba196360a000d4870002126c6b3409f8266027a260c4c10aa514be8db8a488a4713343a1451da67e481c179450da04e40ac35590008953165c254400180023f0c0008e931db5073e0e783a089db096417641df9042077a199c371066513ae9b889af0b1512fe4d78e5520ea13b2259c71110fe1d2409b44b1a2a221e442d87e5126a19ec2cb866488af192c2ef845724dd0f6e2fb81be84e309c402b8eb880eb0f6c03a88dc895f02e40db415780d644d40ab44a9a10e1c9a08bc1171849128e8188968890f193c4c1447d8ba244ac4bd88dc88f326e4a2d88968877223c9fe442590a221242f1886b0a4202aa115d10f045613ca20fd1cf29110fd681f904109361da205fc72b0a7602fc36c409f88d2027a1e7c05504e10ede6b68032875f023404482f2826319ec0984367888a4d7a1a6c0cd019e1a9a069d3df0b4e034a185c7d10fca0d9a13fc551036d08c639892dc840b218c12c41b1802e03f6002803c81f71914259863c81d719ec50483af01fa223a054c77b20e500f609e80a90cea00f494280ea807b028c1a6852f079e) (ReplayFast.packedGroup 6 0x1fe41bf82430282329478c82510bda2ddc3fe8061085610b45808ca914ea41cc2a381d10e6a44c42b2867d039a1dcc6ce4147818e16040a340e181c2047c063858119361be438988830ff2155c1f28ca48aaf0e3c06343e5800a2f5c78c8f15114a2dda070c00517ae2c040938a74818f00fc827803f194e031c6558655195a1bdc38888790fa235f4121800517ae18b41bf40c7995a00fc37b871110fe1d243388467026e32a201fca75000a32946568c8f17ae155c6418f190e2e2ddc43c887f1106211c3e887490ff2031c6558f15088e090c1288249007e006e030801b10bd00fe38b88830ff222043a588790fa21e5c4c0898516021cd4093812303a210240b4873b03921d843c8803f02ee0662063c6a9191e32940028bd7195a06c42ab8c830e2e220c3fc88810e9621fc41e8f1916ee26044c286f50692031c12187cb247a2c0439a8ca7024e0744204816f07ce0f94070888b0d2611d421740c78e2e21e44238f1916ee261c6bf8f170dca047c09385f1206a2c042228205018d155e65686c31949141e33f8f3a89670f7467b42b997020ae4230cca314fe050c61b43fba03e405424c8ddc871f195c228429d8a0e2dc2139c273053a09cc1c2800500fa0e3c3378a7f07922a3439690fe871f16141398581070a0014472855715660a04546807d0a5e210c4488aa115560c5c53f4385870a09cc472845b071e2acc0df867122e90e3e2c08585070a116c1c7827315422aac55e85d3157e086c37f8627282e223c266885b260e14ec147438f84e6160455085850b322aaa1c2c273053b16140ae42738b0212cc14e8a9f0df20e14558933d108e09cc14e84b314fa160454f86f908b61c5c43b8abb0ba64f9c321838e84e70a7425985cb04e50e1614e84b314fa11842a9811f27f21b6214ec29d0e7e090c48d800500fa3c5c08f85f6853b0fec1c2858115320a741da807d14ee27b401243fb870a160454c82730e2e21dc8778a87062e29da14ec017070a160439683fb1532194c39f864908c214fc14e43fb87f60e142c286f90e2221e43e886e90e7e1184121800500fa1b3c1bf43fb870a09cc2c093df0aae299454c90ed21e20fea2abc66b16690fee31b8a76870b09cc2c28581070a001403e8147023e4fe42e143858a7e116c38b88790b5a23e436c839307090e3e03e824312e109ce2c284b315521c145518649154a246c37586ef0b9e160454b86f90e2221dc877887f107a2a9c34483fb1d4a09cc1fb86170aae298c1c78d9084e71a241fd83f704e60f5c23c83b28e0b16142c08a970df21c4444187f910f22a9c2598aa90e0a2a94326866d0a7e178c33b8e330dae1cb41928a85240629d2382c585154e160454b86f90e2221e442d84b3155225e470d44b38b0a12cc5538581152e43b443b90ef0df2234c467849509963d1c7e48a090dc713f417f80e9000d1b66002807c8b87164c51044b38dea1c4443b90ef0b8612cc3138fc11e662ad2259c4610b022a743388f3309662a6a2e1c5810b862a7436ac6f50e2221dc877887f0e9219ca2e1c5c30dea1c4443b90ef0b0a16043138fc127be2ad40d881471bee074c08f894f00fa4fe453d45c38dea1c4443b90ef0b022a643138aae82b316342a98ebb1b7d01f652d815914b201f42e18a5282b3296c03e8a5304da119c3238a5522a221dc877815913a62554019415994a201f452985810c06056200ac67b002901f652d807d149a1b0e1dc80fc80fb01f452d45c38e2e21fc3a48671209e119c2e18a548d7705cc1d94691800a2ffa30cc689006517e602a81388a932e041ee8b908a0f152463840758cf619d403a411992ce0462241c03304f22f5a228d04d08ce4adc0df413d86a6260a011c02322a221e443b885b21de04f460c8033076e141a09ec451182215fc52c8c0715c604f45ef84830c31008e8a8887910b6211c37a80330306008c60c81b128360e6c5af8bdf056223b4991868f085a17e460883370c330ee45f745f98b62176a283d04f183d008e4a98467037e4c34121832f16be454443b90ef10f2216c3f287bd00662f7c01182b1179e0b4c0488ebb080e14544138c1e899719ec4ff443f80a2044c0d0813888730ac421c425787ba10e203ec3ff002e0e340198a4d0dea454443c887f10ee211c42d883d21de10fc52993e70ba601f452a868907f64efc75286171c36095c28384311e2101f6019807d146a454443c8847149a005c42d887721de10fc52993e70ba6177452c80170e16454443c8033149a216c43b90ef00fa10fc52985d30c9e10040198a1d0b2603bc528443f838229547a08677087d070628a803280fb0b148a888830ff221dc87786f50066293445d88b714960f74252882d1b8e480c50481c10d1e1a4403e443f905a292a14ed35d053a19ac7c98fcf087e132a2fbc5f90aa5082e1e980a30bee082a308c6f70c22186235bd1cb100a163206bd2a301ad1aae361916f05dd01d62e980a324d2148403a4699a1f628aa13bc2b10cf60f0413b87eb0dbe2254504468d859e4fbc3df46738cf6278c7a345f7836a0abc6d643c587a6454425283dd10f2220c0f287e50ff24334201832502e20f1423245e186be1c5c9fc888d1afd134e8fe87cf23b20d7c1e9820b0f960abc19283c7069605c40f290cc816b0d7c1ee86890bb24efc13b888f0fca02d434144398ba6))))) (q (q (q (ReplayFast.packedGroup 6 0x4262c98060818b1bec99240b3a6b2216c05988470dea03141cd80b322a221dc9ac88470ba617b422280050dea01f432185c2818b4d6442380b30ba617b4222915110ee04242d880c50dea28e4321922900f902ce18d935902120f1445a8a4104aa4d6408480b3078b001418d866f0b62117424186e9078a4a0c5434483872e01f222eca77065e170a18dd15110fe21dc3a490ef0ce60c6c002915110ee01f49ac88470dea2ac42e985ed088a190c53e431b800a01f436a839714f9042622e85b10b260b148a8887f10ee1d248778673063604245188ea51b8e28b4511845300ce1ba41c9807c8637454443f874908ba21dc877867310b61f949ef851509060c6c558904f156d0c6e12a828106362a1a241c39301aa04d403e445d8b26216c22e915110fe21dc3a490ef118628843398a7d0a2a095453c858314ed11768a8887f10ee1d2487786730362005c2c98a2114ee4a2453e41098dea4cf42cb885b15c2454443f88770e9243bc2c980c50ce628c45108a2d0b160ac4266845326461ba2057ca930db202bc22e816d021202bc54a804d22a2174c0d8889b1e3221fc1218a3d07a619bc1a484b911ee1a24548445d815e2a5422e804d0ba6226c78c8fc904861fb451e445d815e2a542f591510cf63f2443f887707ee0c943a490ef07ae19cc547895115023efc01c40af952a232c4638a25015e05b4003d1510cf63f2443f859307ee043417f8749000e1ab2057c00500fa289454a915108ba21e4540859306a62a3c0c680ae88bb28948a8838b14e1115e1c485f8885b47f403e4415867a1812200cf3308ad03e633680f8851b179c14642039ab6080a1f5c023184d0e8e082879c8297052c5a5434f892a1ed20bcc37102f103e639580f886371a7c1ee82b1246a165c8f081710636163a057c26d009900e602680af0651006601c801908b102be20083a3082a1174057826500160374397930d1afa4d4c37786eb069d02be8a885b1077221fc3a488790fa20e8c0b683eb085a02bc04c445d8b620e8c0b6832f07720fac04c824322a242dc43f874908590fae1d1816d22a221e443f88770fca1d24877842d0ac205b415d83f7105a52541f5899f1992141c0038f36885b31fc5ba832d1f72141c33b8f41192510561d189d119321054591867108a2119c1ed916a882b05b420a91fd0f9e43bc827825b0772426c6664415824e2a52200c4011a2a32649a9811f23fa1f543e7884b21de413c28a825a88030ee41d1816d22a221fc43b874921de413c15d810d0d5a16cc68180c7213633121f2cd0719322c8c66681f500b50e8e136860308ce0cf412188c122a221e43e891f511a10dae32a866b1dbe0994350852d0b560d2407a8ebf13b10ca6026832902da0dac13688d486d70dac2284329809a0dac62a84510ce2258c4af8aeb06520e8c121891d189d0dae4b1895f0caa192c0b68c55189e4544456887f0e920dac57583a3a2a221fc3a4867f07ee22b42838f370b261b8a003c0e909fa001a1b5c5970cfe0cbc5b38fb91e6e30e429085b322fe312a194c46708b90136648836b009a0a9466383dd1a1a1bd438990b71b1e3ad41c58243055e0c941638b1f0c762e5a026c04d189a0ca41dc8cc6809b0e340268d0c86530ca4648436b800a2fda194cd0902da19ec4168d0c861b304c0c581d118221cb40ca85fd0d86302a0e8c03318260744605819503160f2c33a89b683a306540058c0d0316065420a82af0c02304a0e2c3e901d505860b08fb2831700cc0e28c110cf6062c5f341c5982607146068be703a2018442984a483a3065419785ad181507160ca81c51826454444187f910ee43bc5f382c5127624fc53083f722be1a4c34a8061212e2f3490141c59826454443b90ef14c2236a0cacc13032a303437b8b57038a3044389887910b6120a0e2c1d1032a303437b89410e2621e442d8255038a302a12ac66b0da506568278c0b032a07420f7c3e904ed07465ab803300c20ac437a81d1181603543899067201e21e20e8c06116ae00cc158846726a6419c266915110f2216c4b58e1b1822191c60641c580c22d5c0f78032832b454443c885b032a2d5c03085ad1822065e4b08032832b454443c885b108e1bd41cd80328317304c416806081b7036c126832d05aa062c0cb837e83171f443f981950d8d036e12687bf0f820d5c3fb832906fd011612685d306be0ac48fa89d5208a1f543e780450f82212c8ec8531059e198c33392c501b6062c1868505038a47220a3c61f07461ae2070c5c70935018603080e11949018603081b1195903866568061185a00145eb80c70df61c4c43c87d104a9018603083b9190501860028bd700c2031c65680e1028e329478c8b7722a221e4770824306920744385836a83a300145eb8cad01c2051c652915110f23b840e880c700c232b40028bd71e322ddc1a4824306d71f2c1a486590cde14fc828836b1d8e1b5c3bc86aa83a300145eb80c700c232b40708147194a454443c86591e322ddc53a87d106f61b8444187f90cde0ffc4c089850802085c39a8ca90a7e4cc420483e70bc615048134147818e0184656800517ae192439f8ca704861bdc6b240e1823e051a030ccad195600145eb80c7092a26044c283b9190603842c0845b19361be4389915b10f221fc43b88830dca1b9c1b08363108e1f4442d8749105e) (ReplayFast.packedGroup 6 0x19ac136806121fa099a159c0050ac2020c8f6892c834b03140d2887910b6021c042896b010203f443c87d112da27d400282b2834b031443c81a5076a216c99587e505a30d0401941a5800a21e416881a5006621e43f283418ac226420d2c85b010202143009333034a2522168c7e5000a07562fd8942818b03144888977000a0752130c081010e02144389150818b0d0404080c50e261be400f89a4818b09841ba895d010203143f382d0868321e43f2800505a10cee8a6920285c70f5438f42d1926215844bb423da0ce4d4a109c083010a26549ab89b4810302041098087010a26ec483823d142e164c4f7857f13c21bfc508890f07ba266a11ec081120e08f41368a0114224cac43087eb067502064cd8213137600144ab8081124e020c042856105c627543f2811f04861fcc42f4081842626ec0418087010202140028957133615844ea87e9048609343e0884b14020b4450b88b326c628420eac9310106021417189d5049a047c9a989aa836706cc2c681d5112d09860028930842709844938a1106ca28041a08083010e020404283bb12ae266c87987e90f82212c10982d30922199a130c341250a09821b2ca11265621843f5836513350d0650882610e5e1c74002895721ea4a54493834114010d9604180850ac20f1c4ab8365076a25d21a0c081010a14a219dc005133615844ab42e3a6821582133c59311dd09860438085047a241c00289571422266c2b087e9109625ac9958a172512280211ec59313dd084e04080850a62119c500420191061fe443b90ef062e27220f0c00517c9073ea0d803282e71b0c0b941c18ce600ca0b9c17303823c648a8887910fe21dc42d874921de00140c580330ce60edc01185ad17d5070600286f50e26220c3fc887721de21fc3a4887910b63c640b9830d206e008c2d6833703822f6a0b9c1731e32001456c8641061905ce78c85930789054e2b38552823719b48fc410f80fa47f405940bd88ba0c3204dc03917fd022e08d808b0136043a056c33b005d026e0b986750b0215fc25d85510116026c05180bc8117007c111834508ca007c1118153034222241a281cf026a066c097808b02364c842138719124a00bc12c829105420a8c2cd80ac817b283c47c40ad8b02007c1b982c302ea02f40688201015a154416c41cf84de05ce00f822282a740d40a983451b92028c33a808b023600bc27b41538afe046c33a80a326d2073c4f8889908c903b62188501090900be90b82f6804f00a401382e2803f16041dc802f003e0cf41b4870d04c2025c00f83690e1a046c2bf8ed704ce081204bc02f003e0cf41b4870d283a098400282e10aa500be00f8263051600bc04b870d06d205441d986750816007c1518eef02e603b204bc369283a1c3408d90f5005e0a2c0a883b30cea102c013857f0aa6084c0ec87310cea14741fc84e7068100be08d867506d220ac92d83af0d9215fc7a9401f8b020ee433a811b003e1b0408d871f0afe025a00fc6750236007c15482ee803f046c224802f06d2507431081d3003e054c0ee882a82a71c340a891b5076500be00f857f067a0da4386811b0cea40d4a0e90f50bd208f41778419012d007e33a802f003e046c02880f4805f0cf41b4870d283a00bc0a98239070d054e017815303c2046c2248031022615b42c641e182a60da4a0e802f0aa2179c94c415382a61c341b483b3283a00bc08d857f067a15f40f0871f08161cc41fa823d240e37821fac4b90bd100be1b4870d286215440029307005d054e34d85710266054c0a8833d06d21c343788e390b161634703942f047a26821cec3f50ed21274407433da6a615fc08d82650aa251a41dc833d0e610dbe1ce82ac86d30da41b783710936137c33a929f0836154c0188139087a4c1a26fc49b06e20dbc3778675253e106c76080308937126c1b7837109be022445044df8afe0dbc24d8369023616042a884df0cea4d4c81a85b71ea63a441d7449b86de106e08d86750142077402a80f487470de41f54343999a18745ff8d0703f61f4a079c04901e601fa171c0311dae04e204bc3490e6101de03b8096853f0d0c718419d89b22792070c0051805002600482a30e361c7487f83cb042e14cc00492ed0b82163408988b10b164d4c08d8159262e06742c286d10b8e0b8c14f86dd1af20a44070863f07461034358861c833b0f2c38d871d21fe0a7c95640098e361c7487f83cb053e22c410b800926d903de176914705590026004819d01ee1b12070c11b206a1c6c38e90ff083622c42c2848b053e126c976824305420a8c14d898301c217040aa86a3094601344b986b10e42435224dc71b01b9115e7fe845688bb47f403043c5800a0c32165cfa71c76058c80b41f988c614fc6eb41f58596154a078c0f1143628ec0fa8a3e81e303c40fc8ac4877b47d4030431ba7ce00ca111c005077902ce22e8a77078a21dc877887f0e9221e442d8847016629f418d8a7314fe22fc53d85d30cf63d1c9f3828f0d5e1ab42cf85a10bba088c989445d88ba0f1443b90ef016629f418d8a731e6629e47e0858500c111761e2887f016629f40578a7b063629cc41e8011209e29e2059ca7f08ba09b4059445d94fe02cc53b8a7f14f6126c22e8a3889370f1443c83490319120e33b8d6a88bb3c6436c43c5a2a229fa18dca7f0afe02ce03080b314f5)) (q (ReplayFast.packedGroup 6 0x5b41358311173909ae152834304d6341a1a1c78f045332640ba816d07762ffc1af8229173a0d0c2f58d1503de00e21a1cb9d02ea05b4188c04d049a47d43ea884b12c23452114c32f054905d63488175173a102c026824d07ca0dd464c835f04520a041a1800a845305d45ce840b009a093464c91f50f9e47641af83e5045233348c78d14845305d45ce89d1041e08a42d38d1506220f5c8f0440b8c060f9659183e504da23621f2cb2306ea05d415285931a0e0dae39588f282eb0d24205812d06d605d420b83e5193200145ff8d151306193c12d83b9016a333220bc00517fe326433783d30d2e4cec66643e584de0f92205c36b003e05d21fccb7919660cb464242078a6e081c2e68519035213c21fac2a3028d0f6e0728340878f17442ec8d4e878b317c5d38fd11a510c8e65a824d17c105860b08e4e862b0c5419143c1985e4fcc58143bda3ea37d461743b59b7637048e98df0875f000c9ef8350831f063c01143a38732380c5e584ab18010e666598caf281a32c2194ce411f5a058c80e42f78dfa0c345728bf117c218643ac42d1877a0c32134c329178d093e60f803316b61c5c43c887710b643bc5ee40e19536096c38b88790fa209a466980051806038464f91f523fa090c08f812704162ca2070c0e1049e0b44691424f9746096c12780e085a32e8c69588a7193d09a612d82690d86348a134c25b000a300c1278ba304d209ac68d426984b60b4469182f718b2080c13480e085ef0b44691825b05ee2e8c12783b518050bde19789ca85a3096c07085b102e62e8c1e58345193e16c438b88790fca05cc5d193f9216e047c121927f0cea0abc17b932d02e207d2127c9db049e1c5c43c87d103ce090c1cc424f849e1fbc62c424f9652093c38b88790fa209b469682d1073347d464f42d18e2e220c3fc89db048635f49868a9b07b60ee459488e319a503a633f85d1071a1c5c30888ad0a0e3a2c1fb887f08b220f43a487ab0f0e3cdc27d80e905a10e2614589b922650e1e5ba80051932013478c8bd4810319c491540078102001a1bec0810c610076040801c86df020476143698102168a1b2c081082d0d06040873885a302043bb42cf81021cca15dc0810ee10ace040873a852b02048ee42678102221a130c67502da454443c887f11061d240988c95164218a466540ef84ce0a54130800522a221e442d80330ba6193c91e85ad01dd098614a826104ce0934327923d22a221e442d8b9b0b5a394a14ad15110ee43bc43c885b000a0a54019851517f10a568a8887904c20934336854305660ee414a42b397362e6434485e2852b19b41a48d6b031a19dc64a882d1995099e1218261800a4d6442387d106364f9c8fa8c9484a7007c2c3422588fe112c08d40f181e205cc442421ba09e119c13686550d42114423185868417082c8a6885e842b10f42208644842723c401e41a58982161a0c7c399074505761b7876c813333048bf820f079a0eec1f58099036e35d408f81710772188c1f48c7c813313742c540458e022022005c00b151a01141408098808b01140ae818f1566086c55f8abd000a01d4297853b04a5063e55f8abd00162a34002807d01320cbc52480b306be09dc2eb83b914d902660ae8045810206940058a8d157a001403e88e1008a0894524818f1566084c04c418f80162a3433280448133001403e800b151a0694022822514922af4297837f016614ec3ea87cf06be1f048ec82cf0d0a0f02022c0b31466069455e800500fa0854524853b008a1f543e787c1109647647b590f304b6063c04c853115650116022800508590856005927d151901160058a8d0e5e2af4002807d11c2047c9a98ab30166011493d8a48834b02cc002807d06be085408f8abd034a2acc1219048842b02cc55e81a51566174c121800506fa01f2022c0810089084e02280b2834b18b4121800500fa35bc0058a8d04d602cc524885d157a09b455f82790349075608f820a81b741cc4bd8722818b50542df843f0b19002e059800500fa002c52480c501b62afc0ea852f231e2af20eac8e504a9036e52483dd000a01f41af8277157903160058a49000a01f45198629112a031455f80db21362acc0d2d04f04b50316519800b07ba001403e835f018a14bc3b240c5800a01f45198629112a0ffc472826d0cd63dcc32a8aab00ee3b7c8d183171ad247ec1ad80311542047c0b8833314d9002e002807d0792002c1a4800500fa28cc55e8593155602d4243825a80170f74002807d157e03145198629112a426c12d800b156605742bf867515421bfc0758abc818b0f74002825f00f9029610a84c280ab0e242c2826d04ca015496c82a105460a6c338904f08ce021406284f50b820d3c05282bb02da02bc982850d0d9a058c7db40c5852a0e242de85c5018a4b742a88158818b0a8c1c485bd010a27e422b408788ea11ec096408588ce19c4304845102b1020e1ea934c8103021c04080831aee4caa041c081018a020c04281a4810f02040628083010a021c0d2d15110f21f949ab8990810f02046bb8261010203141ff808722a221e43f28212810f02040d28949010e1b7c372871310f21f9422980c5010a449c4c44087810e021433341a5810e021433440c5818a1c5c04040c5818a06941338879000a216c3f281d526560b42133c87907721f9415989950e5a) (q (ReplayFast.packedGroup 6 0xa2c818870b0e2e22043a5804b0cea16143368671000a0e3424a93df11ce09cc0e98027055a024c05d8f49074203c477a816f1fe63fbc06b8ea08127027c2848826804f19b422d8026803319d4002867101260ee400c40938cea16143368671000a116c2c083b900c9012e1dc804b0cda19d42c285810ca20014338845b00ca006600c803317762ed42098b7c803312542c086710cea19b42c2871710fe1d2403e887721de006407081c10c4e2ef200cc71710ee43bc2c0801917422ea47e08bb6803300640748bae8033176444d8093008e1c5c44187f911021d2c43c885b071a116c24a85470aa609cc08f81fb1f1250ac0b780190512184203ecb8b0a722e345c48b8f0ba23acc44d8d8b1fce02aa032c71710ee21e40b9813f00ca33945f48ce70bb2190c642406582e604fc38b88830ff221fc3a4887710f201f403281c1206e3522032c5d900ca0fac3218cb280fb05cc38b88830ff221fc3a48d4d206e34e2025c6510cda19c4002825b01720ee403e804b01fa00cc43d83ea81fb0d7c07e840f1a9d03f61af887b1fb63542025c66d197e330433c804a80fb33ac03e8cf4817319d405c83b9172102e633a865104b616045d387030b0a2ec40028b610ce20f1c22d83ff0172002c5c091490fe6190c3f840b98cea152203ecbf11fb60d7c645404b8ce2161403280c910d2012c0fd800a809734f41c9830c804f16041dc80fd00fa154c2c29245020a012c05c8005052e40c401385b724ea44ca03ec18f018219d42c28671077201b438b88810e9621e43e88495098e12d426483850aa6047c0b780f112e202f414b85b900f9063e07e83b90b0201b438b88810e9621e43e88495031e19d42748585234a25c41558297096a0e1403e8229023e0692114d4550179063e2c28d1881fb0ee42c0806d0e2e22043a5887f0e9221e438e8585018213241c28609034a02c638e811f035a05bc0fb86bd0262221203ed0d320de430c86e80b1209500ee03e869d0165005e07e8017000a00ec09bd353023e119c338824304ca413c37a871110f221fc3e88749031e0dfc0198137049d03f601d80a70076005c00280fd07d60e5c3f78c3481fb08a433d80fc84531bd4388887910b64c342e7935320ce133433080fd80660e5c3f78c32802f005c01d86550cd600149a786770606021201dc01701fa08a48a888790fa200ec8fe8245185d00ee8a88879045209ac07e803b07761f4415282810e2e21fc43b874921de03f41698061196619cc65842d381fa0ec45b5803d096231b2152c2a510ee4542152c2a5076227ea01dc0fd0452454443c87d11be2047c07e822922a221e43e88553083a0a9401d83e913f500ee2a9841d22a221e407e822900761f443f28e03054b0f04059426b81fa49f41358c6122a20a9443b426b84d603f413780390b262cf429384cb16750a961d8806084d708a407e83450f96090c8a888790fa20ef2134c08b0b0d098639792dc84530eec07e8bcb0df61c4443b83b117b1076686c81d90b19082e33d803283ab1f943e881c7a3ea47f412181d48387454444187f910ee43bc43c87e50d06363c2528dc7240620b40e3830701ca142c1d6419987ba082c6c7409b8136134a0bbc39102de05a40bb8447056505de3b087910c2a06640e1817684171bd41fb93f9216e3ad43438043058e48820e8c9e91965070669b8173175505b6660867b197d03be34480ee825b351c33d8d4881df19fc6a640af8cea028c26b844f09e502a637f83e90f11026e08f820a809b0cb479e4039813600140e08039009a06c438b8879108e02bc18d80332836011c38b8879108e21fc3a4885b015203bc0b640af813600e402681b10e2e220c3fc887f0e9221e442d87d1108e070478a824304a202bc0e880ef077205b409680a9a83619ec0548f7683a3026c01c804d0dea3c6438b8879108e21dc5cd941b0ba611143218386825b006c66540af9e3215fc09680af023e07440128b74815f1bd438b8879108e03542a98b21088a02bc17485ec83a306c433a928501de098201cc09b038207442f587ef00710746136816d000a24cc01981d1000e2b6a0e8c005006609b40b681d10e5e0f34107855883a300141978b53006609b40b68be3065a3f220e0c229009a070400281d1065e0b6a0e8c229009a0704197809b045201343f781c104a623520e0c22903820e3401c809b03821c5c43c87bd000a08a4026893716a600cc16d846717aa06fc30d82b1261a161c121878d05a6024420341c18452013404d8017077609a437d871310f221fc43b87d10e9243bc135860302da1fbc0e081d084d7202c16d422981361c5c44187f910fe1d2443c87d1108e0014114816d04d619d409884a31a0a00cc12185931642028c00d8925199509ae38b887721de21fc3a48173173619cc5ca4229813605cc2f5866d04d60e542d69283045109ae04d81b10e2e21dc43c8005003e04b437c84a3048609ac6828593100e2c82135c85b108e17ac1cd941b0ba60b6c2228643007e164c57e425d83aa47f2114c005009a026c4898b5317320e1c5c186f506f9026e348809b193105d6986846710c6097204dc35f04522c8c0ba809b199a05b41ee825f173a09dc68a42299932026c666861d0866002a04dcc99077608a459185931a0e15fc096826b0bd602bc3e2809a84d70eec5ff8c9902ea) (ReplayFast.packedGroup 6 0x642c080a50082228c8bd803d010a19ec0224041814a116c2a981350b0a1604040817b087e02ac2d7817100ca09cc9ef895b004a37dc09780310a123ccc00c86b700824d9c8f9875326420c7407d883f0dda09041518fb5042611840a480450109010605285810b0a02040bd845b0aa604d421f80ab0b5e066c0c180251e6609cc00c86b7092a0ebc38c8d81018210842568329015a02bc06c8e891f4610ac02040af88c20fa404240ad9f32401c0b18e2a815714d421b40a58032088a040c0650b0a09cc22d8553026a0094799811f003216042c6859700de242c040406f83621c5c037887910ee1f448778df11e8e00ca040c591099a16342cb905f010232fc65a816d0ba6505a040c5910b1a145c8638597010a1f140408d20810b2dc463d8c71114e2f42040c63509a20fa4447830b181100f601e8d4509a234d2032c019004f19b49418222804b116c2a9811f0b0a09cc00c85810d6e00143878027004a0e3c032807d087e028c0d381ad0b1a164444b88e70b2e145c86c84cd09c60d34484871f010216742b140818406088c04284210101021638a81b110f21f4442d8df107321e8c5e5408184b6103405580ad02863da47ce8f8d1eaa3dec10c8f9480cb00941c7858100321c3c13980050406116c2a9811f0b0a1adc9ef804f0102239c4848223079a01940d98d8109de05c40cd817b099a13541a883af07ae021412d82b901561f1405640858e2a06c443c88770fca216c3ed83a280cb0f3422d8553025e256c2c293df0b0214d426384c500ca05ec8f783510b160ab426b823900610206012858508b623e401a8230804b160400c870f000a161422d855327be1204057802502ce19d408a8259124a088a012c58108b6006438780050aa618cc012811505c20dcc37840258b02116c2c280190e1e02bc02780050aa609cc101811f0d6e4f7c32b81410ce202040428243018202948f78597026e03346c68024815f00142a98051087e271c44b816722d102b614e8c71073e2f42055c3c5181101f622d855309ba1644002843e80cb06cc26e8590806b028c1e5867508b64a7c29e85350b02154c057895b036604bc0bd80ad0061009e4d7858b0a36076a012c105081a007484f91b2803b38547fa81631f1900662c28005006a116c4f380ab04e610fc03e8167058a009c032858100324a7c1dc811f0e2e220c3fc888110821d2c43b90ef10fe1d2443c87d1092a163439888970b2e1c7c0dc80b1017a02e402e85930e16007401281fb08120d942ad4025961e2bec0128ad8803b16ec41281f7003a13e2055c07d13ce047c0328005006a120422d8019253e009c1dc871711061fe443c87d1018204ac2908273098a02ac12c8005017a03dc2c98325086a3e2458c40ab803204ac25682730a42001401a80c100fa0b14013806513ce047c1dc87171102210443b90ef10fe1d2443c87d102223bbc7f680bd0b2e164c4128b19003a2c5a03ec019000a00d403283b90e620b8a032c45b0aa6116c32c8005006a013c29f85810c6601446db80650a9e0d2436b8ebf0ec63784150856280cb19642c0821b009e001423191a51dea0f3c14582ac806b019432c858508b614fc2c08019253e001422f9051009e154c097843f02fe135444b8969019a15ac353803480cb0e3c2c2845b004e0ee438b88790fa2019400286cf017901962c28581004e1c5c440884110fe1d2422d8019253e001424a855312b605fc139812f0e6225a42b5871f21fe06b40d1812b0b1a01942908597104a01f2049cb5502e63002025cc09024e2cba013c005004e161422d80190aa60ee43198077042e024c385825b05ee02ac1ef804a8157160422d855320ce135405580bb0226225c066834d0586035c32c81f881af1cc4206871f1f8a402c7fa8079077e042205dc0051b6e0144027812b020a1034262902a815745040ec82c88127001401385850b02116c00c929f0772085c03b85530c6611e4240809302ce02ac05c812b095a131406b80bb228246d40aa8eef062613b206bc28b228e045414984ec81774c5412d81050c2502e600283b908f210fc028858d0baa271c8a08ed08157116c0b380050b02006494f83b90b0a11e42a9853f009e19641a480510dae17544e384710d75024e00280270b0a160422d83b900ee154c049804f1e2610fc4e0858c8127001404940278032160422d929f0b0a0ee4013853f08be19640278553074e04bc0d08969112e15ac1a680358b3a2c9a013c5850016116c00c929f000a160424a87310aa6256c38f92dd023e04bc0bf81ad034607fc018812b112e009c0e984c5019a491401a840d057e46cc842409f809e1cc2049cecd0097161422d8553023e061c029804b01261fcc3638ee681271f441bf8247106d006600286710cea19b42c2801913ce047c005858127be0ee4013849501262d84186803307d62fc42e9859303f61b1c57287f310b646cc5f082790cc6096c33b870b0516142407d4093877200d4005404b849a21d47734035823e012c8fe87d10fe600d46ac8d4317823fc467a4035823e47f43eb874b0faa212c3e0835f01262f0c6a28cf7056238340fd85310a8e00d40b74093823e47f43e790ef114e2e9c3138bb0809733040308c8b17020cb412688731f11009e60d8bb91aa234f4675832d03f60d2c65a401988b6154c08f83b90032)))) (q (q (ReplayFast.packedGroup 6 0x2ce003871710f2216c002839927f2008c019940d182902a604a8005000e008c0e88ce8812b0ee403d40818e56046a02fc71710f21f4444187f910ee43bc3f2805e80df002423f40659c0610140b881e500c9017e05491f4803715e43784007803200e403781b10e2e21dc417887910b61f444238007058a111c78a824304a2006c2e9941b088a365c040801f0aa607a4795811f099a0dec3708363066a017c031856912f9020600d871710f201bc423941b088a1f443af401b83621c5c43c87d100de02548fe811f000e211c3f2887f0e92220c3fc8f15003621dc877841301021c2c5a08593017234fc93e8cec812b001c0d8871710f2211c3e887e510fe1d2444187f900de3c5400d824904a2006401c88810e961e5c33a82c5160e048c2c9801f018e328493e8c89012a32dc2e88383050a120c65e40958e16020408f80b303e205da00dc1c704861f2c1a48345197a006c644406f800a1c5c43c8033000e21fc3a4867500de04c4011406f800a00cc36181b10e2e21e4423831b0486216c00385d3283611146cb887721de0d240c6818b0b26007c00c8ad915ae48f41db8200800f1b0c002806f000e025478c8023065a3f2401940b98d061d5c6e3406f80de1c5c43c885b012a001c0028023032e2f4a037cf19000f001c0028b5116e606c438b88790fa247f408f8095108e2e3c0748b8b0e160202003c005012a1c5c43b90ef000e2d3c01183dd0dea28240194007812a3c54124871711061fe443b90ef10fe1d2443c885b0fca01bc2d8800701522dfc4868b7d0dea3f2449a8f7714120a3c19881cd09fa1dca054c18307ba12949fc8d8f1c06371c90180e5020618343ca87bb0f9a4de471b821081034f7c2a9903503ba11142db80810bd901be04a871710ee43bc054887f0e9201bc030867316f901be04a871710ee43bc43c80a90fa2001437a83dd066e28240c5891900de0b42054cbaf066e2dfa04ac0a9000e02542d8817301720cdc56240b98152164c00340958152001c2d88173012902a69ac866d000a02a40b983930a8600cc2f1867701f102a600285ad0e2e21dc87793590172150c05d80a9169d02e600285ad0e2e21dc877935901762d3c05c8b508177216c42380bb088a154c08f93f916fa0edc5bd40bba8363c7205cc337032902a65a880a587ba0292003c0a9000a0f5438b887910ee43bc05d80b9049a087c124825110b61f4442380c1024603545bf890d16fa1bd45ee800714120c1415a844705661eda06ac8790fa247f408f838b01aa2e32060cac515862b3c71b8ad08177001438b8879108e073c00283d50e2e21e442d84450066087c1f581e9099a19ec83940b9800a128a054c71710f21f440b98acb170e018444187f90fca001425b830c814b0834708916480f7006400b406f8492070a02eccb500de01ec05c80a518e20fa4675820f079a01741af830b0fba002c054857f1a5102e602e8cb5167e002c09391fd0f9e01ec67583b1077231c2057c11f0125021696b93e280df01bc41b407b87fe24bc65a806f167e01742198ab280df001460d80af19d632d4497825f177202bc675806f26160fcc0028c1b14060f741af8d4f02b6478413b80b504761f946a8825b023e1fcc1aa864f212e260c0f2808500c901be6948cb50dfe02bc675800518360f741af807b0e4e223c44a87e50ff20f0c20281e500dd01ee0028c1b06be02bc67583dd0b2e01ec3f2873d078501ee2cb80af19d60f740028c1b0fe610140f287570c46047c2a9858d0b16138403d40af800a02bc058c261009d02be65a83b9050231c46a88c1b06be2ee40f78d4e815b154406240ab8032161a052c3b919d5027e9b680648127188c8fe81710f9e1d3c2c640859a7a33ac60d8171196a0fb40fd8ab28103173c378407b996a05c40a281b719d60f441e98c1b177201ec6a8832d00fb0cec341407b836e0f4c0a283d11772306c6758cb502e224bc45486830fca1fcc2018325058e0b344978ceb196a353c05a825b0c9e268c34c8a051d5101be65a87d123fa047c0b8806583ea06ba02ec0051835013e00c8268808331ec1f48cbe807b405424b901e806b47a4178402599b22a0c012803519a1009638b88790fa200944d3800517ca079c121837f08ce047c0df921b02e900d60f08cd9004a3c6438b8b8510f21bd4640869d000a2f9412187e50fa20972012cb0f000a2f9409393f919010066012858508b6154c00c8581006a00f429f804f0c9a01948b481fd044500f601a80251e66116c2a9811f0b0a09cc00c8581007a01040c380051d9a1e6441b88a70c49010624a81b10e2e22043a58737181e30140de814302d601740208d3b000e2cc2020c5930b6a24d459e403d8032161401a80251e66116c2c0803d0362154c08f8005076900f62c0845b0b0a00d40208273003200f4315807b00de1f14634407b8efa0182037c1f309a22be2032d343112d010608b82e6807b006433a8223079643d40128421007a04ac01782f3095a131403d403d8032161411183cb21ea10840128f3304e6116c2a9858100fa001421f88970ca24914286803d198100d62c2845b0082028c47c8035013e4b72020c27308b6154c09a80251e66047c2c280190b02019402081b10e2e01bc43c87d1017a37c42da8bcb037a024a020c08102e21614032827308b6154c09a80251e66) (q (ReplayFast.packedGroup 6 0x2f40864049803219d403d82531ad619dc01a90f5021a165c037403f805a01ec00c82530cea005c04b8021097e00d4014838d0072154401f865b0d520d242a1821f0c1e02740248009044a01a40ef839d006e1d1406f8458807f00642a88675007e01249ad84f4807f00640168005002e04e408981110aa201ec1298021007219d404a82ad069e0ce40aa81e2805b01ec00c825300420a4c016807b050e00a433a8019002e025432d8d6b017e1a9a016c2970526001400b848100f60a0c01080290bd20572010c07b002e00149ef802d004212042db402180f600b41b886ef0e2e00a400c923d27be0a2c385887f0e92005c04b8675004211a405081dd045613cc27a811f0c8a148405d86770af61acc19284ec805b01ec00c93df0cea00b4050825308d213d42de854500f60a2c3858017007e09ec02c402d80f6001400b84810a9a00d403d801904a6001400b8481012e00a4003870b051648f433a805707120ecc0a78a4f005a00e42d3871f03ea163424588bd00120fc42cb89990b7a0bb415582af00021d6c49a8b3a80af005c04a83d725824bbc8b285971dde042c2e6403580f6006400b809704a616fc01a89b90b1900d604a807b1c1200d423484550b6e154400b871b1036015c3858019005208dc08e867501e6074c145800722660f5c8da82ef064a0aa440b8147150d015e00c8675002e01ec04b84bf006a1c6c40d80290072001c02b865b043a094c17285bf0b16138417a857b017a1ac202bc01900f6005c38d8097020e161a01ac553006a0014056403f80324bd42a9403580f6005c00c80970b0d00a603d80170032025c00280dd08ce4d4c0628586802f00a41e986750146005c232829b05e9005e014808725ba4c4400c801700be11a422a808d0b6e00d401480a307a6022c04380cd050e0c641d985c9095d00a6043805f08aa11a400c8017005216dc01f82c103560afc8bc823f019a0ecca0e806a807f035400c801700be11a422a80290b6e029c38b887910b61f440028007007e047c09791fd0ad600cc5ac8c1505623daa01fc019014e00d406a857f00ae033402f8455002e0a1c23480290b6e021c38b88790fca001401f809f02ae05c41d983d70642380c07c8dd90065015e00c801700be11a422a80290b6e035401a80870e2e21e43e88057011247d412180a50de200d400c8017014e017c2348455005216dc043803f0bd10296395866d05ae03e41a69239040d02262a180a7012a001400380a517d1015e06a80a7012a001c02b8bb5171238dc5db4057814e02a401480d5014e1c5c43c885b012a001c02b8ce704f2031c67240578e2e2534441402981aa00d402f8469014e006438b88830ff221e43e88095000a001c014808d011202dc06189ad128a247c9f4805706b201fc8fe88d713fa05946b140d5814e001c4c580a7000e32c401a80190e2e21fc41e8039018e32bc317857f1939031e02f8469010e00d400c801708aa16dc01fc6f1046e14240be809e806b021c02f845508d2029c00c80170e2e21dc8778039012a001c01a859701b2031c01f93df0b6e1bc406a8c851e4e32cc4aa810d195e19dc145864f046e14244cc817d0665035604380d9018e006400b8717007e017c234845527be16dc37885cf10f2216c3f282b10cce13342c88171265a035201fc019012a029c00380c7000a336c18681851b1e00fa063c095014e001c00c800501c2336c1868ba90bc2031a070c0a70e2e21e43f287d1012a001400380e101d22fa40e38b8881d3038401a85970d3d03860538095000e2de41e98ed701b200d42cb805f08aa11a40538019002e1c5c440884110fe1d2401c800701c232cc0f5881d195e079417c850926d10386051867507a6022c00c801700be11a422a85b7010e0d243e5802f036605f441440d9812a029c003800519ce00cc06c8bb50bc232c206cc0a7000e0014019809519ce27a465840358b16133407080d9014e1c5c43c885b000e00d470d8cb0806b0384043805f08d200d4888830f0b1a05c406c871710ee43bc43c885b0a2a025405380070e2e220c3fc88790fca1f440028ce7006634e45da8aaf23ea4cb41638f8881c3017c2348019002e074c01a40d98032005c02f846908aa001c05389f30b6e351c0028c15010e1c5c43c87e50b1a08bc6578171061e43cc5d9408781b2021c07c80870cda4d3433b830308fe067c2c640d98032005c3868586810f006400b870d00be115416e870b014e1c5c44187f9071a00e404a80070cb6041405e90d707520e941d5855120e242d47db8f4b061204040e480d9010e11dc6688d27153244c414a40d98032005c385870d01c2157c08640bd81de04b202fc019002e1c5c43c87d100be00142a9811f011615fc08780bd012a029c003855511061fe4440874b10b60e3406a837f27f20dec6428b7919621b941b181fb1f1250ac0b4832b064e0b1c1f386630d1e0a5206ac0a7012a00140038be9066e2f6202fc0ab00be0f4c33a80d480bf017c307821f01af06b42a9405f814e001c06b80d9014e001c04a8b89000a017c5ac40d9814e001c04a800501b22fa464286cf27f1036638b88830ff23d341ee871710fe1d247dc80a7000e19ec658405f80be2de206bcbb7014e02a206ac2e511f1029e05382a308a1030600280070066066465840bb800e001465993f90045) (ReplayFast.packedGroup 6 0x8c0099353023e006401c85870aaa0014070805900ba01941dc807680cb008c009867b0032161c01c9353023e155400280e100b2017419e80d901920ee406a40598cf60d74380913b0faa1f3c3a490ef0fb61e6c7bb86af0e4a1c8c4b785270a560bfc1f783688047037c000800501c2008c02e805901b209341dc80d500ee4a3202cc0010046017400c825280470014070835f00ca1c041f4802300a6024c009824d01b209bc06a80b506b603b40c9805880cb004c1f4870104ee03ac33a80d880bf1c040e2405d80ba017a008c013002219e4212405d8b26005a02cc079007a413c00080b1000a00b42da860b03da0f6433a835d1fc21974a2982b711260c941b780130d1e23da019c29f00bd00ae1af835d008d00a603c8106802700a401583d30026025c00280330d2e0162015c013012e029402c83dd000a00cc219800a805318f400c803900da004c04b8029012a00ac046852700b20f747ec402b80da004c04b8029012a0cb42bf800b010e00ac04783e306ba0212015c02b014a01b4009809700b20f7402e402b80da004c04b8029012a0cb400580050066075c02c402980ca00ac03280130cda00a2032c06d011209540008013012e372402c83dd000a00cc126884323ea476c3f387f50faa1f3c0b8806510760ec42c8812f26ca023c26b803101da179c17c405d8026025c02e809504da087c2a1800107a200cc126894b251a47d48ed832503ca1f3c0b889b308fe43bc2d2864f095101760098097065a100c3f890ef11b603b40028033129601f412681710002169420040018002017207ec00102d9012e000804a81f70004191409980020262005c001001503e600084b281ef000414e40f38002118203bc00100ed014e000805281e300042a440ef80020dda076c00104b503a600091b281c7000483040e180023b3206fc0010f310366000818681ab000477340d3800244fa066c001029501e60008078818f000420640c3800245c2060c00112b102fe00089bc817b000469a40bb8002328a05cc001181102de0008c8a8167000467b40b180022ce2057c001169502a60008ad2814b00045a440a180022fc204fc00117c102760008bd0812f000467a409580023562047c00118f502360008d42811300045094087800234ca041c001188d01fe0008bc280f700045d8407380022e42036c001178101ae000892880bf00046344059800232fa02bc001170101260008cc0808f000461b40418002267201fc00118f900f60008b1a80770004585403780022e9a01ac00116c100b60008ae480430004597401780022be2009c017016200045e08cbf000a00cc010805d049a004c8fa402b80021892011cd9f23e900861dc8001000a00cc65f8c7b00821c040579352802f00045a48cbf000a00cc1af800b024e0dec009c7cf07620ee463d400980022f0c33d8bc0800f082c1f54001801200841f08017012a008c10b8007110a008400c8005090201ec1c680090cda00ac00092990c160a2c3278fef1fca4054110827d0b0e15b402387a90f5a15542ba90290ffe445c7b381cb089a004c0a640018056005c04a8023042e001c44280190072000401e83fb02a6409a000c017001200ac04a8023042e001c44280190072000400282ab006e0f54365402b802e02540118007110a0014240807b08d200ac04784e10b6e00b401a8299002e01ec00c80230b0e1c3438b887721de1a6ca0c83b30b2e0f5c8af4035802e008400c936108d2136404a8217007200242ff859d063e37fa016c017004201ec002848108d2023c2db8095042e002400c860b0e160a2c3278fef1fca3a8411b85870aa21a2c0a8833320024824899402b888a005c04a8023042e001c442802100321c5c43f881500f60e3401c80090056182c145864f1fde3f9481282210b0e154413e85551de21ec48c9804310221d44076849f0942407c071806d00e615d430f402b802e008c00c807b0b0e273c4f24029800a020a010c021004700140008009002e02541b54021800e00841218001002e001438b88790fa2239c168854b0de6164c34e8ade80431c5c43c87d1001219ac32a91a30486005c04a80050032413c2339353253200e410b811f05420fec1bf8adc8013005c04a8001000a0f540048467252a1cc42a980050189002604a80070e2e220c3fc8001000a00840048be916b238f40114021812a001c0008c8519660fe47e480c080131bd443b90ef10f21f9400b8095000e02e454392bf1625000600c801700f6025c2c380010b7e049400c801700f6025c01082650b0e00042e485bf0e3619d401482a30536260c150803905b243542a880090b1613842bd82f280130a841518291000e090c002863f0d6204fc01d872107e9000603d8021002e19d40148019012e09942c382a121ea0bac11584f509e2154400485cd003200e40038017012a16240008b1316060f7401540298042006400b807b012e00642c385bd002e00141258158804300a403d871710fe205400b8019012e00e433a8007004200d401684690142094c27a84f30c1e1514266838108d2016408f80b2806b4a7c4eb925b057a27ca016c01700f6006401a80050902094c2db803f005a0ce41a390f50aa601ec00b80d30012177c0ce8a6e805b00a401080190092196c016807b04a6001c01a82ad223601fc2a285cd0b2e))) (q (ReplayFast.packedGroup 6 0x1f6408f837f00c9000e02c80190042000c007801f000a017c003802d0096000401984450aa6047c76785d3002500b603f802d00f5012e186802d07d500ce019802d00a5000e02f872d0042148400783530cda089c36e86a50c9e00441e68003069a0c541fe4021800a0044010800f004e017c025801d09ce014421190fc80a30f3413f401d803e012c0458553023e007426e81a10b21007600084f3099a004c2e9848d0039012e045801f0032003c27284db0afe154c00986b50ace04bc0308d8301a2143c289804b057e196c028805480c3006438c800f0b16039c884886d000500860088005003e022c02f83cd001e002c000806120960aac13a8ded00ce40e40778021005601a6a04801280cf0f342088fe30322058c7ba406180c203dc1e68001002609d43dc80e280c303dc07783e901f5017e007822280670c34019807a80bb3ecc2a88f4502c2057c885902680b3022c008401f814e0042007c01f001e04cc008400f803e003c2358552803f003c9a9801f025e004200fc00f000a029c09c400f800a15fc000800f023e004400985d3003e0ee4005805f023e000400985d300ba005c02c80ec80bf3b3c03d8073268a015a02ec06b1d9e030202cc0190266142441384d70911005e0098035013e0284061861904ad003e00880170aa611142bf800f00020c3443e8060801f000400b8553088a15fc005870d1b9240d41dc8059217609342db88430fea1bc42e785f3109a1f648fa80b703f610141eb805d00be0ecc141800f02fa0db202fc1512432162c00980d30a450176386828b14ae08da02cc44500021c34060809f0b6e02840fd90970fe61bc4423848e802f007c2bf807b0aa6111400580010026174c00b83b900e64524a0f87f280a70fac07182df0091013602480f9000a02cc12f83ea803b01fc76783ea800f004400e895107ae001c8bf852107720f3493e872f0026013404c929500021ee407b8946809b124c003c3b90b2e0074002804d0e5e00441e6826112a2004c1eb8275252a00040298009000e12f407e405380263fec39480e9111e1f44015837a803b15fc008805d0412033c02c834506a60c94002800b009a16c40c183cd002649148f283b905260aa4153905f023218fc2ae80010ba60064245842900a60074074802b06f61f543e7884b21de198439185030bb5014e0038009049a014a02ec33f00be14dc02e805900be0d4428f851b05260aa431f4065804200d202fd3e50021016602c86711666004202cc0ed06a60c9400280010ba215fc02f83eb00b202e443588490f0e1614011405f868a0d4c1928005009a017c3ea8e1f23fa015a02fc83b0e924d947d880e280bb45fc00840599f620faa029c013000e002434680fc80a3197c01d84fe809b047c2a9841d0021012e38485110a1e3c2a022c1710b2100fe33b8325010100e62378038807b11cc01c403b893200e2016c5270071008e23b8038802b008c1f582c5002a0042011c0130046000403a801080470cbc0084021800e004c04f8181013a027c00983eb00420ee40504021809a0f743708276802f0ee40784015806a04ec0274011807e0054057866d0022008c0028045269900560258001007e00ec00a802100260014016835f1fb602a433a86ff00be03ac00b83dd077200f2025c03f004609b4028403f802201940028023007e19b49a68011008b193c09e898306920f5201fc00b002a011402480bd0f8a00fc00283b90199011600580130046001402286ff00a5011602280050016005405d80b900961d741dc802480a719ec00c80390ba6016402e84450f0a219c0f4855300a63ddc266811f0a421274a0b906d02dd0116009867b003200e42e980230016005482f805900ba11143c2886703d2154c7bb84cd023e148424e941702d605bc2cb80f303ca06240f885cd008a1cbc041405180a202ba032d04f00010176877883901b501662e985ed2826211426690ef2696162a029c0ad0aa500562bf80228023008c2bf80ed00461bf402980010022169c9f485430e5619b407680150b2e16a402c867706aa046a02cc723111e178c00940158a8628342c5858d099a4bec00985530d120d9a008c059003200e40768053000200442758013018e015423b8037017611f424b801480b3014c00c803901da02f423b84eb00ab031c082805880a70044076802304da0144233807f0092154c0638013023e1764002863907d5004600c80390cea03b4011857f0b4e1bf402980bb08ee015402480510022000202cc65b21ad0156009867501da09b439585431ad6000472886770d7e10bc0c6885080a7004c01185a70cea03b4029826d0e56150c9a68d6b0002394403786bf0b2e063475540538026006400280230cea4a142bf803901da014c2668e1b1d6e21741ee88490c5e0092029c0230cea4a142c5823d03d2165c0008445083e0332028c67100460064233857f209e03b425f800b000a014c151860726a6173c009867905320aa41558055082a014429085bd144e2372028c67108ce181c2e79353003200e42bf84f5225a077c1ce806900a23a8c26682fd149e277446e86db0596149413384971c89015623380050046031406e405388ce19c4304805526a5008e011805900a5008e011801326a6047c22980df20ce03b42668e1b1d6e21741ee835701aa019c8fe80e080b3) (q (ReplayFast.packedGroup 5 0xc05080b9013e0c3407483170b32223c44887e51062285489340098042006400a800b0002000c1ee801b006e1bfc01683250026007403f800914124174075888f03ca1c74185401d8102063421d401b8002093401a4019802a015c00d866d0e56006430780d70e3d006e0058001009203f406540198002005402b800301761bfc1ba80fb0cda0064048801b08fe165c42187bf11220b5401f872280371cac0d440198e5619b438f8019033e4db200cc5430cda13c423f85510b1206ba00ac001002a04ec0174015801600041af809b048601a2005c1830002001c010800b0052007c026400b800e02dc1af8003004a02fc0008073049a002c1bc87d50f9e20ec3ed91d91c42020c6e48015088a154c097801903a600c400984d7008a43ca00cc0330001005600380b710fa01ca006c0110036013c006801100360f4c00a846d000e000c00c81d50cea028c1e487dd001600947108023010603b400e867507a64b741728dc90b7e47a4038400d8072003400180bb01da00640114039800e088a017c049003f01d4009400d8e160044020800700360f4c23680030cea028c027801d01ea0a2c131800d040a16dc018855102f206d428e8388801b028c22a85e508860854307800c803b0a34154802e8037004400f801500020074126803b000602ec00c802301da01042368dc9003600e201dc007016e000c02380f3117100e638588270de2115426b868080370004008801d002a093400f8dc90032000c05d8021001616c401180ed007201040c180630dde1bac116801b002603fc22290451da60d8409482cf0b2900d68c7801280674d94076401f803a0054000824d06be01a200ec007002a000400180f100e6015c01b800b003200b437f8063007a00e400f87270e4a165c2d083010b1a05c445483ed0c46092412880e5003900b6253875700f9007e44788950fa21f943fc91f523fa4b1470190970492010c09082fb03760f6a00ac01f000a005401a401f800a0004162801f000602e404f800701420f7400c8065004603b400984390057193c5fa401f813e001c05083dd000602e40008063061a016c2f791f7003203940f68327111e00f401c82bb10b6208c267801e804f001c00280a107ba027a003c0070043000c055401f9192004a00ec1210681003e0028014800701642bf8011001e009c0028003003e000400c800f04e208d41198021088a154c319801d005a012c0158fdb0025007622280030032007415082a31c9e15cc01d90d2803b003c00e82228043000c00f8271046608d400582430002006400780331daa196c01085530ade15dc2c584d900b9008600085f5109a) (ReplayFast.packedGroup 1 0x22029c00880010012003a000c013001600240138001000e000c00280b9002e03a403286ff01da00ac47d400b8012013c002800d000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40391 : (runProg 6 (evenMask 217) (s40391,get4 s40391 0) p40391).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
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
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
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
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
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
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h63 h64 h76 h84 h92 h93 h102 h106 h108 h109 h117 h124 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s40391 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,(R Z7442 u52 52),(R u1 Z4 1)⟩,⟨Z782,(R Z4687 u124 124),Z782,Z782⟩,⟨Z1614,Z5384,Z1614,Z1614⟩,⟨(R Z2607 u122 122),Z6813,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3863,(R Z7671 u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨Z943,(R Z4826 u76 76),Z943,Z943⟩,⟨Z1789,(R Z5512 u93 93),Z1789,Z1789⟩,⟨Z2831,Z6909,Z2831,Z2831⟩⟩,⟨⟨(R u1 Z389 1),Z4112,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1139 7),(R Z4972 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1990 7),(R Z5678 u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7099,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4393 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u92 Z1315 92),(R (R Z5233 u93 93) u124 124),(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6734,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3428,Z7222,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3668,Z7473,(R u65 Z23 65)⟩,⟨(R u1 Z814 1),(R (R Z4737 u76 76) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u92 Z1650 92),(R Z5410 u124 124),(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨Z2643,(R Z6837 u52 52),Z2643,Z2643⟩⟩,⟨⟨(R u102 Z292 102),Z3927,(R Z7730 u52 52),(R u102 Z292 102)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R (R Z4874 u76 76) u124 124),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z5555 u93 93) u117 117),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R Z2874 u117 117),(R Z6944 u52 52),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z443,Z4234,Z443,Z443⟩,⟨(R u71 Z1175 71),(R Z4998 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2030,(R Z5800 u124 124),Z2030,Z2030⟩,⟨(R u63 Z3231 63),Z7138,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z683,Z4422,Z683,Z683⟩,⟨(R u92 Z1372 92),Z5279,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R u63 Z2420 63),Z6752,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3489,Z7267,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,Z7541,(R u1 Z42 1)⟩,⟨Z859,(R Z4778 u76 76),Z859,Z859⟩,⟨(R u65 Z1704 65),Z5438,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2663,Z6866,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z3994 u76 76) u93 93),Z7809,(R u71 Z324 71)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4922,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u108 Z1859 108),(R (R Z5584 u93 93) u124 124),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2912,Z7041,Z2912,Z2912⟩⟩,⟨⟨Z500,Z4288,Z500,Z500⟩,⟨(R u84 Z1215 84),(R Z5047 u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u102 Z2069 102),(R Z5845 u124 124),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z3326,Z7162,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z714 7),Z4478,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5308 u117 117) u124 124),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u108 Z2487 108),Z6774,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3531,Z7300,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3809,Z7611,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z901 84),(R Z4801 u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u106 Z1752 106),Z5488,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6888,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4041 u76 76) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1112,(R Z4948 u117 117),Z1112,Z1112⟩,⟨(R u102 Z1957 102),Z5635,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z2941 57),Z7070,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z548,Z4322,Z548,Z548⟩,⟨(R u57 Z1244 57),(R Z5206 u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2208,Z6716,Z2208,Z2208⟩,⟨Z3375,Z7195,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z751 71),(R Z4615 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1559,(R (R Z5338 u93 93) u124 124),Z1559,Z1559⟩,⟨(R u121 Z2541 121),Z6793,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3579,Z7404,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3644,(R Z7459 u52 52),(R u1 Z11 1)⟩,⟨Z794,(R Z4703 u124 124),Z794,Z794⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5388 u124 124),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2612 u122 122),Z6818,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3875,(R Z7703 u52 52),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z950 84),(R (R Z4834 u76 76) u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1805,(R (R Z5517 u93 93) u117 117),Z1805,Z1805⟩,⟨(R u63 Z2836 63),Z6914,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4116 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1146 7),(R Z4976 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1996 7),(R Z5694 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3058 121),Z7104,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u46 Z656 46),(R Z4399 u93 93),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u92 Z1328 92),Z5241,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u109 Z2336 109),Z6739,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3437,Z7230,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3691,(R Z7486 u52 52),(R u65 Z29 65)⟩,⟨(R u1 Z823 1),(R Z4744 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1659,(R Z5418 u93 93),Z1659,Z1659⟩,⟨Z2647,Z6851,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z306 7),Z3955,Z7777,(R u7 Z306 7)⟩,⟨(R u92 (R u84 Z1014 84) 92),(R Z4886 u76 76),(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨(R u108 Z1846 108),(R (R Z5568 u93 93) u117 117),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2878,Z6973,Z2878,Z2878⟩⟩,⟨⟨Z454,(R Z4248 u124 124),Z454,Z454⟩,⟨Z1191,Z5024,Z1191,Z1191⟩,⟨Z2048,(R Z5805 u124 124),Z2048,Z2048⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7146,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z690,Z4442,Z690,Z690⟩,⟨(R u92 Z1376 92),Z5292,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u109 Z2431 109),Z6757,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3500,Z7272,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3778,Z7558,(R u65 Z62 65)⟩,⟨Z873,(R (R Z4782 u76 76) u124 124),Z873,Z873⟩,⟨Z1728,Z5445,Z1728,Z1728⟩,⟨Z2695,Z6871,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z328 71),(R Z4002 u76 76),(R Z7817 u52 52),(R u71 Z328 71)⟩,⟨Z1079,Z4928,Z1079,Z1079⟩,⟨(R u108 Z1864 108),Z5593,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2920,Z7046,Z2920,Z2920⟩⟩,⟨⟨Z515,Z4295,Z515,Z515⟩,⟨(R u84 Z1221 84),(R (R Z5052 u117 117) u124 124),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2081,Z5854,Z2081,Z2081⟩,⟨Z3335,(R Z7170 u52 52),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z722 7),Z4494,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1539 126),Z5320,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u108 Z2499 108),Z6779,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3547,Z7324,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3827,(R Z7616 u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z905 84),(R (R Z4809 u76 76) u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5492 u124 124),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R Z2745 u61 61),Z6893,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z344 7),Z4058,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1119,Z4953,Z1119,Z1119⟩,⟨(R u102 Z1966 102),Z5640,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7075,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4350,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u121 Z1265 121),Z5215,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2213 u44 44),Z6720,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3384,Z7201,Z3384,Z3384⟩⟩,⟨⟨Z764,Z4662,Z764,Z764⟩,⟨(R u63 Z1566 63),Z5346,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2556 u117 117),Z6799,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3594,Z7416,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3651,Z7463,(R u1 Z15 1)⟩,⟨Z804,(R (R Z4715 u117 117) u124 124),Z804,Z804⟩,⟨(R u92 Z1638 92),Z5400,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨Z2629,Z6826,Z2629,Z2629⟩⟩,⟨⟨Z247,Z3883,Z7709,Z247⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z4844 u76 76),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z1816,(R Z5526 u93 93),Z1816,Z1816⟩,⟨(R u63 Z2840 63),Z6925,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u65 Z415 65),Z4203,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1161 71),Z4984,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2012 71),Z5699,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7110,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z663,(R (R Z4407 u93 93) u117 117),Z663,Z663⟩,⟨Z1355,(R Z5245 u124 124),Z1355,Z1355⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),Z6743,(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,⟨Z3445,Z7241,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,Z7505,(R u65 Z34 65)⟩,⟨(R u65 Z843 65),(R Z4748 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1672 1),(R Z5426 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2655,Z6856,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z315 7),(R Z3974 u76 76),(R Z7789 u52 52),(R u7 Z315 7)⟩,⟨Z1032,(R Z4891 u76 76),Z1032,Z1032⟩,⟨Z1851,(R (R Z5573 u93 93) u117 117),Z1851,Z1851⟩,⟨(R (R Z2901 u52 52) u54 54),(R Z7007 u52 52),(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩⟩,⟨⟨(R u106 Z476 106),Z4263,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1202,Z5036,Z1202,Z1202⟩,⟨(R Z2054 u38 38),(R Z5811 u117 117),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R (R Z3315 u124 124) u127 127),Z7151,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R Z701 u110 110),Z4451,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1385,(R Z5296 u124 124),Z1385,Z1385⟩,⟨Z2454,(R Z6762 u52 52),Z2454,Z2454⟩,⟨Z3506,Z7278,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3786,Z7581,(R u65 Z66 65)⟩,⟨Z884,(R Z4792 u76 76),Z884,Z884⟩,⟨(R u106 Z1740 106),(R Z5450 u117 117),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u84 Z2702 84),Z6877,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4022 u76 76),Z7824,(R u71 Z332 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4934,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z1895 u38 38) u45 45),Z5619,(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,⟨Z2924,(R Z7051 u52 52),Z2924,Z2924⟩⟩,⟨⟨Z535,(R Z4300 u117 117),Z535,Z535⟩,⟨(R u84 Z1225 84),Z5195,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5860 u124 124),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3351,Z7181,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z736 71),(R Z4508 u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 Z1545 126),(R Z5325 u124 124),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u57 Z2509 57),Z6784,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3564,Z7346,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z159,Z3833,(R Z7632 u52 52),Z159⟩,⟨Z915,(R (R Z4814 u76 76) u93 93),Z915,Z915⟩,⟨Z1768,(R Z5497 u124 124),Z1768,Z1768⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6898,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4070,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1125,Z4960,Z1125,Z1125⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z5645 u124 124),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R Z7080 u52 52),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨Z599,Z4360,Z599,Z599⟩,⟨(R u121 Z1277 121),(R Z5220 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2222 108),Z6725,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3390,Z7207,Z3390,Z3390⟩⟩,⟨⟨Z770,Z4674,Z770,Z770⟩,⟨Z1574,(R Z5350 u124 124),Z1574,Z1574⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6804 u52 52),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3614,Z7427,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3661,Z7468,(R u65 Z19 65)⟩,⟨Z808,(R Z4724 u124 124),Z808,Z808⟩,⟨(R u92 Z1643 92),Z5405,(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R Z2635 u52 52),Z6832,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R Z271 u38 38),Z3899,Z7715,(R Z271 u38 38)⟩,⟨(R u92 (R u84 Z1005 84) 92),(R Z4870 u76 76),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨Z1822,(R (R Z5530 u93 93) u124 124),Z1822,Z1822⟩,⟨Z2857,Z6939,Z2857,Z2857⟩⟩,⟨⟨(R u65 Z427 65),Z4225,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1169 71),Z4988,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2019 71),Z5796,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3201 126),Z7122,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4414 u93 93) u124 124),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1364 u28 28),Z5253,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u63 Z2407 63),Z6748,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3469,Z7262,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3754,Z7534,(R u1 Z38 1)⟩,⟨(R u65 Z851 65),(R (R Z4770 u76 76) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1692 65),Z5431,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2659,(R Z6861 u52 52),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z319 71),(R Z3986 u76 76),Z7800,(R u71 Z319 71)⟩,⟨Z1049,(R (R Z4896 u76 76) u124 124),Z1049,Z1049⟩,⟨(R u108 Z1855 108),(R Z5578 u93 93),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2908,(R Z7020 u52 52),Z2908,Z2908⟩⟩,⟨⟨(R Z487 u76 76),Z4278,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u84 Z1209 84),(R Z5040 u124 124),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u102 Z2059 102),(R Z5839 u117 117),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z3320,(R Z7156 u52 52),Z3320,Z3320⟩⟩,⟨⟨Z705,(R Z4462 u124 124),Z705,Z705⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5301 u124 124),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u46 Z2469 46),Z6768,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3522,Z7293,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z87,Z3801,Z7605,Z87⟩,⟨(R u84 Z891 84),(R Z4796 u76 76),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u106 Z1746 106),Z5476,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u84 Z2711 84),Z6884,(R u84 Z2711 84),(R u84 Z2711 84)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4030 u76 76),Z7834,(R u7 Z336 7)⟩,⟨Z1105,Z4939,Z1105,Z1105⟩,⟨(R u102 Z1951 102),(R Z5623 u124 124),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2928,Z7061,Z2928,Z2928⟩⟩,⟨⟨(R Z543 u76 76),(R Z4308 u124 124),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1232,Z5202,Z1232,Z1232⟩,⟨Z2202,(R (R Z5869 u117 117) u124 124),Z2202,Z2202⟩,⟨Z3357,Z7189,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z745 71),Z4602,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1554,(R Z5334 u93 93),Z1554,Z1554⟩,⟨(R u57 Z2518 57),Z6788,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3570,Z7378,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3859,(R Z7658 u52 52),(R Z166 u20 20)⟩,⟨(R Z938 u20 20),(R (R Z4821 u76 76) u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1779,(R Z5503 u117 117),Z1779,Z1779⟩,⟨Z2826,Z6903,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z369 71),Z4098,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1129,(R Z4964 u124 124),Z1129,Z1129⟩,⟨(R u7 Z1981 7),Z5674,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3021 57),Z7088,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z626,(R Z4374 u93 93),Z626,Z626⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5229 u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2232,Z6730,Z2232,Z2232⟩,⟨Z3422,(R Z7213 u52 52),Z3422,Z3422⟩⟩,⟨⟨Z776,Z4682,Z776,Z776⟩,⟨(R (R Z1603 u93 93) u127 127),Z5358,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2596,Z6809,Z2596,Z2596⟩,⟨Z3619,Z7436,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3639,Z7454,(R u1 Z5 1)⟩,⟨Z783,(R Z4688 u124 124),Z783,Z783⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5385,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2608 u122 122),Z6815,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3864,Z7672,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z945 84),(R Z4829 u76 76),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1790,(R Z5514 u93 93),Z1790,Z1790⟩,⟨Z2832,Z6910,Z2832,Z2832⟩⟩,⟨⟨(R u1 Z392 1),(R Z4113 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1141 7),(R Z4973 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1992 7),Z5688,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3032 57),Z7100,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z652,(R Z4394 u93 93),Z652,Z652⟩,⟨(R u92 Z1316 92),Z5235,(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨(R u108 Z2273 108),Z6735,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3430,Z7224,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3670,Z7474,(R u65 Z25 65)⟩,⟨(R u1 Z817 1),(R Z4738 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u92 Z1651 92),(R Z5412 u117 117),(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨Z2644,Z6838,Z2644,Z2644⟩⟩,⟨⟨(R u102 Z293 102),Z3939,Z7769,(R u102 Z293 102)⟩,⟨(R u92 (R u84 Z1011 84) 92),(R Z4883 u76 76),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R Z5557 u93 93) u124 124),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6963,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z446,(R Z4238 u117 117),Z446,Z446⟩,⟨Z1177,(R Z5000 u124 124),Z1177,Z1177⟩,⟨Z2035,Z5802,Z2035,Z2035⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7140,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z684,Z4434,Z684,Z684⟩,⟨(R u92 Z1373 92),Z5280,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R Z2423 u45 45),Z6753,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3491,Z7269,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,Z7547,(R u1 Z43 1)⟩,⟨Z864,(R Z4779 u76 76),Z864,Z864⟩,⟨(R Z1706 u105 105),(R Z5439 u117 117),(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2664,(R Z6867 u52 52),Z2664,Z2664⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z3996 u76 76) u93 93),(R Z7810 u52 52),(R u71 Z325 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4923 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1860,Z5589,Z1860,Z1860⟩,⟨Z2913,Z7042,Z2913,Z2913⟩⟩,⟨⟨Z503,Z4291,Z503,Z503⟩,⟨Z1217,Z5048,Z1217,Z1217⟩,⟨(R u102 Z2070 102),(R (R Z5848 u117 117) u124 124),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z3327,Z7164,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z716 7),Z4479,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5310 u124 124),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2489,Z6776,Z2489,Z2489⟩,⟨Z3534,Z7302,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3823,Z7612,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z902 84),(R Z4806 u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u106 Z1753 106),Z5489,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6889,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4042 u76 76) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1113,Z4949,Z1113,Z1113⟩,⟨(R u102 Z1960 102),(R Z5636 u124 124),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u57 Z2945 57),Z7071,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z551,Z4323,Z551,Z551⟩,⟨(R u57 Z1245 57),(R Z5208 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2209,Z6717,Z2209,Z2209⟩,⟨Z3378,Z7197,Z3378,Z3378⟩⟩,⟨⟨Z754,Z4650,Z754,Z754⟩,⟨(R u63 Z1560 63),Z5340,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u121 Z2542 121),Z6794,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3589,Z7406,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3645,Z7460,(R u1 Z12 1)⟩,⟨Z798,(R Z4704 u124 124),Z798,Z798⟩,⟨(R u92 Z1633 92),Z5397,(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨Z2613,Z6821,Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3880,Z7704,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z952 84),(R Z4835 u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1813,(R (R Z5519 u93 93) u124 124),Z1813,Z1813⟩,⟨Z2837,(R Z6915 u52 52),Z2837,Z2837⟩⟩,⟨⟨(R u1 Z401 1),Z4190,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u7 Z1148 7),(R (R Z4977 u93 93) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1997 7),Z5695,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3059 121),(R Z7105 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z657,(R Z4400 u93 93),Z657,Z657⟩,⟨(R Z1339 u122 122),Z5242,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),Z6740,(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,⟨Z3439,Z7231,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3696,(R Z7488 u52 52),(R u65 Z30 65)⟩,⟨(R u1 Z825 1),(R Z4745 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1663 1),(R Z5419 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2649,Z6853,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z309 7),(R Z3959 u117 117),(R Z7780 u52 52),(R u7 Z309 7)⟩,⟨(R u92 (R u84 Z1016 84) 92),(R (R Z4887 u76 76) u124 124),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨Z1847,(R Z5569 u93 93),Z1847,Z1847⟩,⟨Z2888,Z6985,Z2888,Z2888⟩⟩,⟨⟨(R Z462 u42 42),Z4254,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1196,(R Z5025 u117 117),Z1196,Z1196⟩,⟨Z2049,(R Z5807 u117 117),Z2049,Z2049⟩,⟨(R u126 Z3304 126),Z7147,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z692,Z4447,Z692,Z692⟩,⟨(R u92 Z1377 92),Z5293,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R u109 Z2438 109),Z6758,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3501,Z7273,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3780,(R Z7559 u52 52),(R u65 Z63 65)⟩,⟨Z881,(R (R Z4785 u76 76) u93 93),Z881,Z881⟩,⟨(R (R Z1734 u38 38) u42 42),Z5447,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u84 Z2696 84),(R Z6872 u52 52),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4003 u76 76),Z7818,(R u71 Z329 71)⟩,⟨Z1082,Z4930,Z1082,Z1082⟩,⟨Z1867,(R Z5594 u117 117),Z1867,Z1867⟩,⟨Z2921,Z7047,Z2921,Z2921⟩⟩,⟨⟨Z518,(R Z4297 u117 117),Z518,Z518⟩,⟨Z1222,(R Z5054 u124 124),Z1222,Z1222⟩,⟨(R u57 Z2097 57),(R Z5855 u124 124),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3337,(R Z7172 u52 52),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z723 7),(R Z4498 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1541 126),Z5321,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2500,Z6780,Z2500,Z2500⟩,⟨Z3548,Z7325,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3828,Z7617,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z906 84),(R Z4810 u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u106 Z1758 106),Z5494,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u126 Z2809 126),Z6894,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4062,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1121,Z4954,Z1121,Z1121⟩,⟨(R u102 Z1969 102),(R Z5641 u124 124),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u121 Z2955 121),Z7076,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4351,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u121 Z1270 121),Z5216,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2214 u44 44),Z6722,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3385,Z7202,Z3385,Z3385⟩⟩,⟨⟨Z765,(R Z4665 u124 124),Z765,Z765⟩,⟨(R u63 Z1568 63),Z5347,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2560,Z6800,Z2560,Z2560⟩,⟨Z3596,Z7418,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3654,Z7465,(R u1 Z16 1)⟩,⟨(R Z805 u76 76),(R (R Z4716 u117 117) u124 124),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u92 Z1639 92),(R Z5401 u124 124),(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨Z2632,(R Z6827 u52 52),Z2632,Z2632⟩⟩,⟨⟨Z268,Z3884,(R Z7710 u52 52),Z268⟩,⟨(R u92 (R u84 Z1001 84) 92),(R (R Z4845 u76 76) u117 117),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1817,(R Z5527 u93 93),Z1817,Z1817⟩,⟨(R u63 Z2842 63),Z6927,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u65 Z418 65),Z4205,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1163 71),Z4985,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2013 71),(R Z5702 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7116 u52 52),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z4408 u93 93) u117 117),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1358,Z5249,Z1358,Z1358⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6745,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3446,Z7243,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z35,Z3722,Z7514,Z35⟩,⟨(R u65 Z845 65),(R (R Z4749 u76 76) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1674 1),(R (R Z5427 u93 93) u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2656,Z6857,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z316 7),(R Z3982 u76 76),Z7790,(R u7 Z316 7)⟩,⟨Z1041,(R (R Z4892 u76 76) u124 124),Z1041,Z1041⟩,⟨(R u108 Z1852 108),(R Z5574 u93 93),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R (R Z2903 u52 52) u64 64),Z7009,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u106 Z484 106),Z4265,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R Z1203 u20 20),Z5037,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2055,(R (R Z5812 u117 117) u124 124),Z2055,Z2055⟩,⟨Z3317,Z7152,Z3317,Z3317⟩⟩,⟨⟨(R Z702 u110 110),(R Z4454 u117 117),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1393,Z5298,Z1393,Z1393⟩,⟨(R u46 Z2456 46),Z6763,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3517,(R Z7285 u52 52),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3787,Z7598,(R u65 Z68 65)⟩,⟨(R Z885 u20 20),(R Z4793 u76 76),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1741,Z5451,Z1741,Z1741⟩,⟨Z2704,(R Z6881 u52 52),Z2704,Z2704⟩⟩,⟨⟨(R u71 Z333 71),(R Z4023 u76 76),(R Z7825 u52 52),(R u71 Z333 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4935 u124 124),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1897 u45 45),Z5620,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2925,Z7052,Z2925,Z2925⟩⟩,⟨⟨Z538,Z4304,Z538,Z538⟩,⟨(R u84 Z1226 84),Z5196,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),(R Z5863 u117 117),(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122)⟩,⟨Z3352,Z7183,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z739 71),Z4594,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 Z1546 126),(R Z5327 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2512 57),Z6785,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3566,(R Z7351 u52 52),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3835,Z7635,(R Z162 u20 20)⟩,⟨Z917,(R (R Z4817 u76 76) u93 93),Z917,Z917⟩,⟨Z1770,(R Z5499 u117 117),Z1770,Z1770⟩,⟨(R u126 Z2816 126),(R Z6899 u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4074,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1126,Z4961,Z1126,Z1126⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5647 u117 117),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z3018,Z7081,Z3018,Z3018⟩⟩,⟨⟨Z620,(R Z4362 u124 124),Z620,Z620⟩,⟨(R Z1282 u93 93),(R Z5222 u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 Z2223 108),Z6726,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3412,Z7208,Z3412,Z3412⟩⟩,⟨⟨Z771,Z4676,Z771,Z771⟩,⟨(R Z1600 u93 93),Z5354,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6805,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3615,(R Z7432 u52 52),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3663,Z7469,(R u65 Z20 65)⟩,⟨(R Z809 u76 76),(R Z4734 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u92 Z1644 92),(R Z5406 u124 124),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R Z2637 u52 52),Z6833,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z287,Z3907,(R Z7716 u52 52),Z287⟩,⟨(R u92 (R u84 Z1007 84) 92),(R Z4871 u76 76),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z1825,(R Z5552 u93 93),Z1825,Z1825⟩,⟨Z2858,Z6940,Z2858,Z2858⟩⟩,⟨⟨(R u65 Z430 65),Z4226,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1171 71),(R Z4989 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2021 71),Z5797,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3203 126),Z7123,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z679,(R (R Z4415 u93 93) u124 124),Z679,Z679⟩,⟨(R Z1365 u28 28),(R Z5254 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2408,Z6749,Z2408,Z2408⟩,⟨Z3470,(R Z7263 u52 52),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,(R Z7537 u52 52),(R u1 Z39 1)⟩,⟨(R u65 Z853 65),(R Z4771 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1695 65),Z5434,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2660,Z6862,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z320 71),(R Z3987 u76 76),(R Z7801 u52 52),(R u71 Z320 71)⟩,⟨(R Z1070 u93 93),(R (R Z4898 u76 76) u117 117),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1856,(R (R Z5579 u93 93) u124 124),Z1856,Z1856⟩,⟨Z2909,Z7038,Z2909,Z2909⟩⟩,⟨⟨Z496,Z4285,Z496,Z496⟩,⟨Z1210,(R Z5043 u117 117),Z1210,Z1210⟩,⟨Z2064,Z5840,Z2064,Z2064⟩,⟨Z3321,Z7157,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z707 7),(R Z4463 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5303 u117 117),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6771,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3524,Z7294,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z88,Z3803,Z7607,Z88⟩,⟨(R u84 Z892 84),(R (R Z4797 u76 76) u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5477 u117 117),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R Z2713 u124 124),Z6885,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4034 u76 76) u117 117),(R Z7846 u52 52),(R u7 Z337 7)⟩,⟨Z1107,Z4940,Z1107,Z1107⟩,⟨(R u102 Z1953 102),Z5632,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2929,Z7063,Z2929,Z2929⟩⟩,⟨⟨(R Z544 u76 76),(R Z4314 u93 93),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1235,Z5203,Z1235,Z1235⟩,⟨Z2204,Z6713,Z2204,Z2204⟩,⟨Z3359,Z7191,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z746 71),Z4604,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1556,(R Z5335 u93 93),Z1556,Z1556⟩,⟨(R u57 Z2521 57),Z6790,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3572,(R Z7381 u52 52),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3860,Z7659,(R u84 Z183 84)⟩,⟨(R Z940 u20 20),(R (R (R Z4822 u76 76) u93 93) u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1782,(R (R Z5504 u117 117) u124 124),Z1782,Z1782⟩,⟨(R u63 Z2827 63),Z6904,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z370 71),Z4102,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1132 7),(R Z4966 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1984 7),Z5675,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3022 57),Z7090,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u109 Z629 109),(R Z4375 u93 93),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5230 u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2233,Z6731,Z2233,Z2233⟩,⟨Z3424,Z7214,Z3424,Z3424⟩⟩,⟨⟨Z777,Z4683,Z777,Z777⟩,⟨(R Z1604 u127 127),(R Z5359 u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2598,Z6810,Z2598,Z2598⟩,⟨Z3620,Z7437,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3641,Z7456,(R u1 Z6 1)⟩,⟨Z787,Z4698,Z787,Z787⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5386 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2610 u122 122),(R Z6816 u52 52),(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3866,(R Z7687 u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z947 84),(R Z4831 u76 76),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1791,(R Z5515 u93 93),Z1791,Z1791⟩,⟨(R u63 Z2833 63),Z6911,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4114 u124 124),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u7 Z1143 7),(R Z4974 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1993 7),(R Z5689 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3033 57),Z7101,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z653,(R Z4395 u93 93),Z653,Z653⟩,⟨(R u92 Z1317 92),Z5238,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u108 (R u106 Z2279 106) 108),Z6736,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3432,(R Z7225 u52 52),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3689,(R Z7477 u52 52),(R u65 Z26 65)⟩,⟨(R u1 Z819 1),(R Z4739 u76 76),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1652,(R (R Z5413 u117 117) u124 124),Z1652,Z1652⟩,⟨Z2645,Z6848,Z2645,Z2645⟩⟩,⟨⟨Z294,Z3947,Z7771,Z294⟩,⟨(R u84 Z1012 84),(R Z4884 u76 76),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5566 u93 93),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R Z2876 u127 127),Z6964,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z451,(R Z4246 u124 124),Z451,Z451⟩,⟨Z1182,Z5022,Z1182,Z1182⟩,⟨Z2036,(R Z5803 u117 117),Z2036,Z2036⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7143 u52 52),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z686,Z4435,Z686,Z686⟩,⟨(R u92 Z1374 92),(R Z5281 u117 117),(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨(R u109 Z2428 109),Z6755,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3495,(R Z7270 u52 52),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3775,(R Z7550 u52 52),(R u1 Z44 1)⟩,⟨Z869,(R (R Z4780 u76 76) u117 117),Z869,Z869⟩,⟨Z1712,Z5440,Z1712,Z1712⟩,⟨Z2665,Z6868,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z326 71),(R Z3998 u76 76),Z7811,(R u71 Z326 71)⟩,⟨Z1076,Z4924,Z1076,Z1076⟩,⟨(R u108 Z1861 108),Z5591,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2914,Z7044,Z2914,Z2914⟩⟩,⟨⟨Z509,Z4292,Z509,Z509⟩,⟨(R u84 Z1219 84),(R Z5049 u124 124),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u102 Z2071 102),(R Z5850 u124 124),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3328,(R Z7165 u52 52),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z719 7),Z4486,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5314,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u108 Z2497 108),(R Z6777 u52 52),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3545,Z7306,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3824,Z7613,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z903 84),(R Z4807 u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1754,(R Z5490 u117 117),Z1754,Z1754⟩,⟨(R (R Z2743 u54 54) u61 61),Z6890,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4044 u76 76) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1116,(R Z4950 u124 124),Z1116,Z1116⟩,⟨(R u102 Z1962 102),Z5638,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u57 Z2946 57),Z7073,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z557,Z4334,Z557,Z557⟩,⟨(R u57 Z1248 57),Z5209,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2210 u44 44),Z6718,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3380,Z7199,Z3380,Z3380⟩⟩,⟨⟨Z758,Z4654,Z758,Z758⟩,⟨(R u63 Z1562 63),Z5343,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u121 Z2547 121),Z6795,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3591,(R Z7409 u52 52),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3647,Z7461,(R u1 Z13 1)⟩,⟨Z799,(R Z4710 u117 117),Z799,Z799⟩,⟨Z1635,Z5398,Z1635,Z1635⟩,⟨Z2625,Z6822,Z2625,Z2625⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3881,Z7705,(R u71 (R u65 Z232 65) 71)⟩,⟨Z958,(R (R Z4836 u76 76) u124 124),Z958,Z958⟩,⟨Z1814,(R Z5523 u93 93),Z1814,Z1814⟩,⟨Z2838,Z6916,Z2838,Z2838⟩⟩,⟨⟨(R u1 Z402 1),(R Z4197 u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1149 7),Z4979,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2007 71),(R Z5696 u124 124),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3060 121),Z7106,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u46 Z659 46),(R Z4402 u93 93),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1341,(R Z5243 u117 117),Z1341,Z1341⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),Z6741,(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,⟨Z3441,Z7237,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3706,Z7493,(R u65 Z31 65)⟩,⟨(R u1 Z827 1),(R Z4746 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1666 1),(R Z5424 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2651,(R Z6854 u52 52),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z310 7),Z3963,Z7781,(R u7 Z310 7)⟩,⟨(R u84 Z1019 84),(R Z4889 u76 76),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u108 Z1849 108),(R (R Z5570 u93 93) u124 124),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6990 u52 52),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z465 u42 42),Z4255,(R Z465 u42 42),(R Z465 u42 42)⟩,⟨Z1197,Z5026,Z1197,Z1197⟩,⟨(R Z2052 u38 38),Z5808,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 Z3305 126),Z7149,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z695,Z4448,Z695,Z695⟩,⟨Z1378,(R Z5294 u117 117),Z1378,Z1378⟩,⟨(R u109 Z2440 109),Z6759,(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3503,Z7275,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3783,Z7571,(R u65 Z64 65)⟩,⟨Z882,(R Z4786 u76 76),Z882,Z882⟩,⟨(R (R Z1737 u38 38) u42 42),Z5448,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2698,Z6875,Z2698,Z2698⟩⟩,⟨⟨(R u71 Z330 71),(R Z4014 u76 76),Z7820,(R u71 Z330 71)⟩,⟨Z1088,Z4932,Z1088,Z1088⟩,⟨Z1871,(R Z5596 u124 124),Z1871,Z1871⟩,⟨Z2922,Z7048,Z2922,Z2922⟩⟩,⟨⟨Z519,(R Z4298 u117 117),Z519,Z519⟩,⟨Z1223,Z5193,Z1223,Z1223⟩,⟨(R u57 Z2099 57),(R Z5857 u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3339,Z7173,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z725 7),Z4502,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1542 126),(R Z5323 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2504 u110 110),Z6781,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3550,Z7336,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z141,Z3829,Z7624,Z141⟩,⟨Z907,(R (R Z4811 u76 76) u124 124),Z907,Z907⟩,⟨Z1765,(R Z5495 u117 117),Z1765,Z1765⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6895,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4066 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1123,Z4957,Z1123,Z1123⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z5643 u117 117),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u121 Z2957 121),Z7077,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4355 u117 117),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u121 Z1271 121),Z5217,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2220 108),Z6723,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3386,Z7203,Z3386,Z3386⟩⟩,⟨⟨Z768,(R Z4666 u124 124),Z768,Z768⟩,⟨(R u63 Z1571 63),(R Z5348 u117 117),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6801,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3611,Z7420,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3656,(R Z7466 u52 52),(R u1 Z17 1)⟩,⟨(R Z806 u76 76),(R Z4722 u124 124),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1640,Z5403,Z1640,Z1640⟩,⟨Z2633,Z6828,Z2633,Z2633⟩⟩,⟨⟨(R Z269 u38 38),Z3886,Z7712,(R Z269 u38 38)⟩,⟨(R u84 Z1003 84),(R (R Z4847 u76 76) u124 124),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1818,(R (R Z5528 u93 93) u117 117),Z1818,Z1818⟩,⟨(R u63 Z2843 63),Z6937,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u65 Z421 65),Z4206,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1165 71),Z4986,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2016 71),(R (R Z5703 u117 117) u124 124),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7120,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u46 Z667 46),(R Z4411 u93 93),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1361,Z5251,Z1361,Z1361⟩,⟨(R u46 (R (R (R Z2370 u38 38) u42 42) u45 45) 46),(R Z6746 u52 52),(R u46 (R (R (R Z2370 u38 38) u42 42) u45 45) 46),(R u46 (R (R (R Z2370 u38 38) u42 42) u45 45) 46)⟩,⟨Z3447,Z7247,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3742,Z7515,(R u1 Z36 1)⟩,⟨(R u65 Z847 65),(R Z4768 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1675 1),(R Z5428 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2657,Z6858,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z317 7),(R Z3984 u76 76),(R Z7796 u52 52),(R u7 Z317 7)⟩,⟨Z1044,(R (R Z4894 u76 76) u117 117),Z1044,Z1044⟩,⟨(R u108 Z1853 108),(R (R Z5575 u93 93) u124 124),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7011,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u106 Z485 106),Z4266,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R Z1205 u20 20),(R Z5038 u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u102 Z2057 102),(R Z5814 u124 124),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨Z3318,Z7153,Z3318,Z3318⟩⟩,⟨⟨(R Z703 u110 110),Z4459,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u92 Z1421 92),(R Z5299 u117 117),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R u46 Z2458 46),Z6764,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3519,(R Z7290 u52 52),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3789,(R Z7603 u52 52),(R u65 Z69 65)⟩,⟨(R Z887 u20 20),(R Z4794 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z5452 u124 124),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R u84 Z2705 84),Z6882,(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨Z334,(R Z4026 u76 76),(R Z7830 u52 52),Z334⟩,⟨(R (R Z1102 u30 30) u54 54),Z4937,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u109 (R u102 Z1899 102) 109),(R Z5621 u117 117),(R u109 (R u102 Z1899 102) 109),(R u109 (R u102 Z1899 102) 109)⟩,⟨Z2926,Z7057,Z2926,Z2926⟩⟩,⟨⟨(R Z540 u76 76),(R Z4306 u124 124),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u84 Z1227 84),Z5199,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2189,(R (R Z5864 u117 117) u124 124),Z2189,Z2189⟩,⟨Z3353,Z7187,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z740 71),Z4598,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1547 u93 93),(R Z5328 u93 93),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u57 Z2515 57),Z6786,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3568,Z7370,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z163,Z3854,Z7636,Z163⟩,⟨Z932,(R (R Z4819 u76 76) u93 93),Z932,Z932⟩,⟨Z1771,Z5500,Z1771,Z1771⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6900,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4086,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1127,(R Z4962 u117 117),Z1127,Z1127⟩,⟨(R (R u102 Z1976 102) u110 110),(R (R Z5648 u117 117) u124 124),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7082,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z621 u45 45),(R Z4363 u124 124),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1288,(R Z5223 u93 93),Z1288,Z1288⟩,⟨(R u108 Z2224 108),Z6728,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3413,Z7210,Z3413,Z3413⟩⟩,⟨⟨Z774,(R Z4679 u117 117),Z774,Z774⟩,⟨(R (R Z1601 u93 93) u127 127),Z5356,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6806,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3616,Z7433,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,Z7471,(R u65 Z21 65)⟩,⟨(R Z810 u76 76),(R Z4735 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1646,(R Z5408 u117 117),Z1646,Z1646⟩,⟨Z2640,Z6834,Z2640,Z2640⟩⟩,⟨⟨(R u102 Z289 102),(R Z3919 u93 93),Z7717,(R u102 Z289 102)⟩,⟨(R u84 Z1008 84),(R (R Z4872 u76 76) u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1831,(R Z5553 u93 93),Z1831,Z1831⟩,⟨(R (R Z2872 u117 117) u127 127),Z6941,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R Z436 u105 105),Z4230,(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R u71 Z1172 71),Z4993,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2022 71),(R Z5798 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3208 126),(R Z7126 u52 52),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z680,(R (R Z4416 u93 93) u124 124),Z680,Z680⟩,⟨(R u92 Z1369 92),(R Z5256 u124 124),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u63 Z2409 63),Z6750,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3471,Z7264,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3757,Z7538,(R u1 Z40 1)⟩,⟨(R u65 Z854 65),(R Z4772 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1698 65),Z5436,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2661,Z6863,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z321 71),(R Z3990 u76 76),Z7802,(R u71 Z321 71)⟩,⟨(R Z1072 u117 117),(R (R (R Z4899 u76 76) u117 117) u124 124),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1857,(R (R Z5581 u93 93) u117 117),Z1857,Z1857⟩,⟨Z2910,Z7039,Z2910,Z2910⟩⟩,⟨⟨Z497,Z4286,Z497,Z497⟩,⟨Z1212,Z5044,Z1212,Z1212⟩,⟨(R u102 Z2067 102),(R Z5841 u124 124),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z3324,Z7158,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z710 7),(R Z4464 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R u92 (R Z1443 u76 76) 92) u124 124),Z5304,(R (R u92 (R Z1443 u76 76) 92) u124 124),(R (R u92 (R Z1443 u76 76) 92) u124 124)⟩,⟨(R u108 Z2485 108),Z6772,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3528,Z7298,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3805,Z7609,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z894 84),(R (R Z4799 u76 76) u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u102 Z1750 102),Z5478,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2731,Z6886,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z338 7),(R Z4038 u76 76),(R Z7848 u52 52),(R u7 Z338 7)⟩,⟨Z1109,Z4945,Z1109,Z1109⟩,⟨(R u102 Z1954 102),Z5633,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2930,Z7068,Z2930,Z2930⟩⟩,⟨⟨Z545,Z4319,Z545,Z545⟩,⟨(R u57 Z1239 57),(R Z5204 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2206,Z6714,Z2206,Z2206⟩,⟨Z3372,Z7193,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z748 71),Z4610,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u63 Z1557 63),(R (R Z5336 u93 93) u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u57 Z2524 57),(R Z6791 u52 52),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3574,Z7402,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3861,Z7660,(R u84 Z186 84)⟩,⟨(R Z941 u20 20),(R (R Z4823 u76 76) u93 93),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1787,(R Z5506 u124 124),Z1787,Z1787⟩,⟨Z2828,Z6905,Z2828,Z2828⟩⟩,⟨⟨Z386,(R Z4105 u117 117),Z386,Z386⟩,⟨(R u7 Z1135 7),(R Z4967 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1986 7),(R Z5676 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7095,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u109 Z632 109),(R Z4385 u93 93),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5231 u93 93) u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2241 u105 105),Z6732,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3425,Z7219,Z3425,Z3425⟩⟩,⟨⟨Z779,Z4684,Z779,Z779⟩,⟨(R (R Z1605 u93 93) u127 127),Z5360,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2602,Z6811,Z2602,Z2602⟩,⟨Z3632,Z7439,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3642,Z7458,(R u1 Z7 1)⟩,⟨Z788,(R Z4702 u124 124),Z788,Z788⟩,⟨(R (R Z1630 u30 30) u64 64),Z5387,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2611 u122 122),Z6817,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3868,Z7698,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z948 84),(R Z4832 u76 76),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1794,(R Z5516 u93 93),Z1794,Z1794⟩,⟨(R u63 Z2834 63),Z6912,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4115 u124 124),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1145 7),(R (R Z4975 u93 93) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1995 7),(R Z5691 u124 124),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3034 57),Z7102,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z654,(R Z4396 u93 93),Z654,Z654⟩,⟨(R u92 Z1326 92),Z5240,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u124 124),Z6737,(R (R u108 (R Z2293 u76 76) 108) u124 124),(R (R u108 (R Z2293 u76 76) 108) u124 124)⟩,⟨Z3434,Z7227,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3690,(R Z7481 u52 52),(R u65 Z28 65)⟩,⟨(R u1 Z821 1),(R Z4742 u76 76),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1656,(R Z5415 u124 124),Z1656,Z1656⟩,⟨Z2646,Z6849,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z304 7),Z3951,(R Z7774 u52 52),(R u7 Z304 7)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R (R Z4885 u76 76) u117 117),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨Z1845,(R Z5567 u93 93),Z1845,Z1845⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6969 u52 52),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z452,(R Z4247 u124 124),Z452,Z452⟩,⟨Z1184,Z5023,Z1184,Z1184⟩,⟨Z2047,Z5804,Z2047,Z2047⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7145,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z689,Z4436,Z689,Z689⟩,⟨(R u92 Z1375 92),(R Z5283 u124 124),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u109 Z2429 109),Z6756,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3498,Z7271,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3776,Z7551,(R u1 Z45 1)⟩,⟨Z871,(R Z4781 u76 76),Z871,Z871⟩,⟨Z1715,(R Z5441 u124 124),Z1715,Z1715⟩,⟨Z2693,Z6869,Z2693,Z2693⟩⟩,⟨⟨(R u71 Z327 71),(R Z4001 u76 76),(R Z7815 u52 52),(R u71 Z327 71)⟩,⟨Z1077,Z4925,Z1077,Z1077⟩,⟨(R u108 Z1862 108),Z5592,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2916,Z7045,Z2916,Z2916⟩⟩,⟨⟨Z514,Z4294,Z514,Z514⟩,⟨(R u84 Z1220 84),(R Z5051 u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u102 Z2072 102),(R Z5853 u117 117),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z3333,Z7166,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z720 7),Z4490,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5315,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u108 Z2498 108),Z6778,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3546,Z7313,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3826,Z7615,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z904 84),(R Z4808 u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5491,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6892,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z343 7),Z4054,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1118,(R Z4952 u93 93),Z1118,Z1118⟩,⟨(R u102 Z1963 102),(R Z5639 u117 117),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u57 Z2947 57),Z7074,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z568 u44 44),Z4342,(R Z568 u44 44),(R Z568 u44 44)⟩,⟨(R u57 Z1250 57),Z5210,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2212 u44 44),Z6719,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3382,(R Z7200 u52 52),Z3382,Z3382⟩⟩,⟨⟨Z759,(R Z4658 u117 117),Z759,Z759⟩,⟨(R u63 Z1563 63),Z5345,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u121 Z2548 121),Z6798,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3593,Z7415,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3649,Z7462,(R u1 Z14 1)⟩,⟨Z800,(R (R Z4714 u117 117) u124 124),Z800,Z800⟩,⟨(R u92 Z1637 92),(R Z5399 u117 117),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2626,Z6824,Z2626,Z2626⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3882,Z7707,(R u71 (R u65 Z233 65) 71)⟩,⟨Z969,(R Z4842 u76 76),Z969,Z969⟩,⟨Z1815,(R Z5525 u93 93),Z1815,Z1815⟩,⟨(R u63 Z2839 63),Z6923,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4198 u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1158 71),Z4982,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2010 71),(R Z5698 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3069 u124 124) u127 127),Z7107,(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨(R u46 Z661 46),(R Z4403 u93 93),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1352,Z5244,Z1352,Z1352⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6742,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3443,Z7240,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,Z7494,(R u65 Z32 65)⟩,⟨(R u65 Z840 65),(R (R Z4747 u76 76) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1669 1),(R Z5425 u93 93),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2652,Z6855,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z314 7),(R Z3967 u124 124),(R Z7785 u52 52),(R u7 Z314 7)⟩,⟨Z1023,(R (R Z4890 u76 76) u117 117),Z1023,Z1023⟩,⟨Z1850,(R Z5572 u93 93),Z1850,Z1850⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7002,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u106 Z473 106),(R Z4258 u93 93),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1198,(R Z5027 u124 124),Z1198,Z1198⟩,⟨(R Z2053 u38 38),(R Z5809 u124 124),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u126 Z3306 126),(R Z7150 u52 52),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z700 u110 110),Z4450,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1384,Z5295,Z1384,Z1384⟩,⟨(R Z2452 u127 127),Z6761,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3505,(R Z7276 u52 52),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3784,Z7580,(R u65 Z65 65)⟩,⟨Z883,(R Z4790 u76 76),Z883,Z883⟩,⟨(R u102 Z1739 102),Z5449,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u84 Z2699 84),(R Z6876 u52 52),(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4021 u76 76),(R Z7821 u52 52),(R u71 Z331 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4933 u117 117),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1893 u38 38) u45 45),Z5618,(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨Z2923,Z7050,Z2923,Z2923⟩⟩,⟨⟨Z531,(R Z4299 u117 117),Z531,Z531⟩,⟨Z1224,(R Z5194 u93 93),Z1224,Z1224⟩,⟨(R (R Z2105 u42 42) u45 45),(R (R Z5858 u117 117) u124 124),(R (R Z2105 u42 42) u45 45),(R (R Z2105 u42 42) u45 45)⟩,⟨Z3341,Z7180,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z733 71),(R Z4506 u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 Z1544 126),Z5324,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2507,Z6782,Z2507,Z2507⟩,⟨Z3563,Z7345,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z156,Z3830,(R Z7625 u52 52),Z156⟩,⟨Z908,(R (R Z4813 u76 76) u93 93),Z908,Z908⟩,⟨Z1767,Z5496,Z1767,Z1767⟩,⟨(R u126 Z2813 126),Z6896,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4067 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1124,Z4959,Z1124,Z1124⟩,⟨(R (R u102 Z1972 102) u110 110),Z5644,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u121 Z2962 121),Z7079,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4358,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u121 Z1276 121),(R Z5218 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2221 108),Z6724,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3388,Z7204,Z3388,Z3388⟩⟩,⟨⟨Z769,(R Z4667 u124 124),Z769,Z769⟩,⟨(R u63 Z1572 63),Z5349,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6803,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3613,(R Z7421 u52 52),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3658,Z7467,(R u1 Z18 1)⟩,⟨(R Z807 u76 76),(R Z4723 u124 124),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1642,(R Z5404 u117 117),Z1642,Z1642⟩,⟨(R Z2634 u52 52),Z6831,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R Z270 u38 38),(R Z3895 u76 76),Z7713,(R Z270 u38 38)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z4869 u76 76),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z1819,(R Z5529 u93 93),Z1819,Z1819⟩,⟨Z2848,Z6938,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z424 65),Z4218,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1167 71),(R Z4987 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2018 71),(R Z5705 u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7121,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u46 Z670 46),(R Z4412 u93 93),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R Z1363 u28 28),Z5252,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2401,Z6747,Z2401,Z2401⟩,⟨Z3452,Z7258,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3746,Z7532,(R u1 Z37 1)⟩,⟨(R u65 Z849 65),(R Z4769 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),(R (R Z5429 u93 93) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2658,Z6860,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z318 71),(R Z3985 u76 76),Z7798,(R u71 Z318 71)⟩,⟨Z1046,(R Z4895 u76 76),Z1046,Z1046⟩,⟨Z1854,(R (R Z5577 u93 93) u117 117),Z1854,Z1854⟩,⟨Z2905,Z7017,Z2905,Z2905⟩⟩,⟨⟨(R u106 Z486 106),Z4268,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R Z1207 u20 20),Z5039,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u102 Z2058 102),Z5838,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z3319,Z7155,Z3319,Z3319⟩⟩,⟨⟨(R Z704 u110 110),Z4460,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5300,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2463,Z6766,Z2463,Z2463⟩,⟨Z3521,(R Z7292 u52 52),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3791,Z7604,(R u65 Z71 65)⟩,⟨(R Z888 u20 20),(R (R Z4795 u76 76) u117 117),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u102 Z1744 102),Z5475,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u84 Z2708 84),(R Z6883 u52 52),(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4028 u76 76),(R Z7832 u52 52),(R u7 Z335 7)⟩,⟨Z1103,(R Z4938 u93 93),Z1103,Z1103⟩,⟨(R u109 (R u102 Z1902 102) 109),Z5622,(R u109 (R u102 Z1902 102) 109),(R u109 (R u102 Z1902 102) 109)⟩,⟨Z2927,Z7059,Z2927,Z2927⟩⟩,⟨⟨(R Z541 u76 76),(R Z4307 u124 124),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1228,Z5201,Z1228,Z1228⟩,⟨Z2200,(R Z5866 u124 124),Z2200,Z2200⟩,⟨Z3355,Z7188,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z742 71),Z4600,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1553,(R Z5333 u93 93),Z1553,Z1553⟩,⟨(R u57 Z2516 57),Z6787,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3569,Z7377,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3858,Z7653,(R Z164 u20 20)⟩,⟨Z935,(R (R Z4820 u76 76) u93 93),Z935,Z935⟩,⟨Z1773,(R Z5501 u124 124),Z1773,Z1773⟩,⟨Z2825,Z6902,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z368 71),Z4094,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1128,Z4963,Z1128,Z1128⟩,⟨Z1977,(R Z5650 u124 124),Z1977,Z1977⟩,⟨(R u57 Z3020 57),Z7084,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z625 u45 45),(R Z4371 u93 93),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1296,(R Z5228 u93 93),Z1296,Z1296⟩,⟨(R u108 Z2225 108),(R Z6729 u52 52),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3415,Z7212,Z3415,Z3415⟩⟩,⟨⟨Z775,Z4681,Z775,Z775⟩,⟨(R (R Z1602 u93 93) u127 127),Z5357,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2589,Z6807,Z2589,Z2589⟩,⟨Z3617,Z7435,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3666,(R Z7472 u52 52),(R u65 Z22 65)⟩,⟨Z811,(R Z4736 u76 76),Z811,Z811⟩,⟨(R u92 Z1649 92),Z5409,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2642,Z6836,Z2642,Z2642⟩⟩,⟨⟨(R u102 Z291 102),Z3923,Z7724,(R u102 Z291 102)⟩,⟨(R u84 Z1009 84),(R Z4873 u76 76),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5554 u93 93),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6943,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z440,Z4232,Z440,Z440⟩,⟨(R u71 Z1174 71),Z4996,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2023 71),Z5799,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z7127,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨Z681,Z4421,Z681,Z681⟩,⟨(R u92 Z1370 92),Z5278,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u63 Z2418 63),Z6751,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3472,Z7265,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3760,Z7539,(R u1 Z41 1)⟩,⟨(R u65 Z856 65),(R Z4777 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1701 65),Z5437,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2662,Z6864,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z3993 u76 76) u93 93),(R Z7806 u52 52),(R u71 Z322 71)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z4901 u76 76) u124 124),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u108 Z1858 108),(R (R (R Z5582 u93 93) u117 117) u124 124),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2911,Z7040,Z2911,Z2911⟩⟩,⟨⟨Z499,Z4287,Z499,Z499⟩,⟨(R u84 Z1213 84),(R Z5045 u124 124),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u102 Z2068 102),(R Z5843 u117 117),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z3325,(R Z7161 u52 52),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z713 7),Z4477,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1461,(R Z5305 u124 124),Z1461,Z1461⟩,⟨(R u108 Z2486 108),Z6773,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3530,Z7299,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3806,(R Z7610 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨Z897,(R Z4800 u76 76),Z897,Z897⟩,⟨(R u102 Z1751 102),(R Z5479 u124 124),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2735,Z6887,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z339 7),(R Z4040 u76 76),(R Z7852 u52 52),(R u7 Z339 7)⟩,⟨Z1110,Z4946,Z1110,Z1110⟩,⟨(R u102 Z1956 102),(R Z5634 u117 117),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u57 Z2939 57),Z7069,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z547,Z4321,Z547,Z547⟩,⟨(R u57 Z1242 57),Z5205,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,Z6715,Z2207,Z2207⟩,⟨Z3373,Z7194,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z749 71),(R Z4614 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1558,(R Z5337 u93 93),Z1558,Z1558⟩,⟨(R u121 Z2535 121),Z6792,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3575,Z7403,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3862,(R Z7665 u52 52),(R Z189 u76 76)⟩,⟨(R Z942 u20 20),(R (R (R Z4824 u76 76) u93 93) u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1788,(R Z5509 u93 93),Z1788,Z1788⟩,⟨(R u63 Z2830 63),Z6906,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z387,(R Z4107 u117 117),Z387,Z387⟩,⟨(R u7 Z1137 7),(R Z4970 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1987 7),Z5677,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7096,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u109 Z638 109),(R Z4386 u93 93),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5232 u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6733,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3427,Z7220,Z3427,Z3427⟩⟩,⟨⟨Z780,(R Z4686 u124 124),Z780,Z780⟩,⟨Z1606,(R Z5361 u124 124),Z1606,Z1606⟩,⟨Z2605,Z6812,Z2605,Z2605⟩,⟨Z3633,Z7441,Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40391 ok40391)
