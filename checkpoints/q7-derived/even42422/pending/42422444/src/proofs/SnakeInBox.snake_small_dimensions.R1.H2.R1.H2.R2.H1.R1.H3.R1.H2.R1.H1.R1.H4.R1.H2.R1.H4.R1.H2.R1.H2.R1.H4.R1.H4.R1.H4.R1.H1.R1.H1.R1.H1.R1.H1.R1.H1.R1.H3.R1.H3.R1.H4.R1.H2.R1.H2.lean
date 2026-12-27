import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s19376 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15704342580) (lf 155653) (lf 155653)) (node (lf 129205167038635) (lf 1044936278552674324) (lf 129205167038635) (lf 129205167038635)) (lf 105784551419033653416149022) (lf 3342667)) (node (node (lf 1302663) (lf 1117021358502264932) (lf 1302663) (lf 1302663)) (node (lf 105564995961004) (lf 8560181050895361425440) (lf 105564995961004) (lf 105564995961004)) (lf 8121032805) (lf 837755296490422283)) (node (node (lf 1269787) (lf 101165807435784) (lf 1269787) (lf 1269787)) (node (lf 106115691421873) (lf 7969930297422576746566) (lf 106115691421873) (lf 106115691421873)) (lf 7986667575) (lf 9060401224)) (node (node (lf 10625756967207516225552) (lf 5903624713299868942348) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 13893198023) (lf 3277079) (lf 11543167020))) (node (node (node (lf 1409359877) (lf 1053965465221333046) (lf 1409359877) (lf 1409359877)) (node (lf 11068262641749675245580) (lf 7674566193072293806102) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 12986944728738600517664) (lf 3318163)) (node (node (lf 5436088337) (lf 666609712007053320) (lf 5436088337) (lf 5436088337)) (node (lf 30239992635415) (lf 7674737337554715590692) (lf 30239992635415) (lf 30239992635415)) (lf 129207851638955) (lf 94567328825388)) (node (node (lf 18143888236565) (lf 101166210138120) (lf 18143888236565) (lf 18143888236565)) (lf 126457663250566) (lf 1007725) (lf 1053965467167572064)) (node (node (lf 2886000675) (lf 6051225687487578062860) (lf 2886000675) (lf 2886000675)) (lf 1728595) (lf 3326241) (lf 11543429164))) (node (node (node (lf 221195) (lf 12885606464) (lf 221195) (lf 221195)) (node (lf 6936768500368374268044) (lf 8191246163922941165590) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 15504007331) (lf 3342703)) (node (node (lf 14161191059) (lf 720657306387382280) (lf 14161191059) (lf 14161191059)) (node (lf 103916399583387) (lf 999900283486847014) (lf 103916399583387) (lf 103916399583387)) (lf 13503516619794991923246) (lf 119852807651339)) (node (node (lf 103914654638221) (lf 1044931877552914440) (lf 103914654638221) (lf 103914654638221)) (lf 12175328513094792527882) (lf 3227907) (lf 774704901304713244)) (node (node (lf 55528894341157) (lf 7305766414088694906892) (lf 55528894341157) (lf 55528894341157)) (lf 1777753) (lf 3424565) (lf 4832280628))) (node (node (node (lf 774704907479523466) (lf 128649974808662) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 7449600047) (lf 8191147086930162090010) (lf 7449600047) (lf 7449600047)) (lf 131407277777063) (lf 3375485)) (node (node (lf 84023517546408279781031942) (lf 101165136265224) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738356244535) (lf 1044936280431722544) (lf 35738356244535) (lf 35738356244535)) (lf 679987) (lf 442379)) (node (node (lf 6375858207) (lf 999907975236206600) (lf 6375858207) (lf 6375858207)) (lf 129756332376204) (lf 3244301) (lf 1035913683048103964)) (node (node (lf 3288653861) (lf 7305631310497920057364) (lf 3288653861) (lf 3288653861)) (lf 104576584825608357357895706) (lf 3375425) (lf 136347495497780)))) (node (node (node (node (lf 548875) (lf 12482723894) (lf 548875) (lf 548875)) (node (lf 6862972516324592599178) (lf 7674737328758622568468) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 15101321435) (lf 3342673)) (node (node (lf 1695903) (lf 81371712356360) (lf 1695903) (lf 1695903)) (node (lf 105564995944592) (lf 7674593222366639472676) (lf 105564995944592) (lf 105564995944592)) (lf 16644907238) (lf 981870486713761803)) (node (node (lf 85232590957989897410068490) (lf 999887084514967560) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115557171377) (lf 8560289158177139441734) (lf 106115557171377) (lf 106115557171377)) (lf 2039929) (lf 136348502523976)) (node (node (lf 10805813393) (lf 6493920523659648335884) (lf 10805813393) (lf 10805813393)) (lf 16040714439) (lf 3195163) (lf 102266124582956))) (node (node (node (lf 2483200005) (lf 15435874358) (lf 2483200005) (lf 2483200005)) (node (lf 130304007577771) (lf 828753600967917590) (lf 130304007577771) (lf 130304007577771)) (lf 123710025179297) (lf 3490145)) (node (node (lf 14026940557) (lf 738667307118723080) (lf 14026940557) (lf 14026940557)) (node (lf 11437512784544503578662) (lf 8191291207615796346916) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1062978719843958954) (lf 11543830572)) (node (node (lf 51129505521685) (lf 999890383049900040) (lf 51129505521685) (lf 51129505521685)) (lf 57729796874311) (lf 1941693) (lf 1106020)) (node (node (lf 12013838499) (lf 7453178237092054122508) (lf 12013838499) (lf 12013838499)) (lf 1728659) (lf 3309863) (lf 8634058105779951190060))) (node (node (node (lf 1269899) (lf 6711590984) (lf 1269899) (lf 1269899)) (node (lf 8707709974640019669132) (lf 6272613645666841002010) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 107598678076773038304280612) (lf 3424627)) (node (node (lf 12013756563) (lf 855765297221763080) (lf 12013756563) (lf 12013756563)) (node (lf 855787295844221082) (lf 7969885243834116915238) (lf 855787295844221082) (lf 855787295844221082)) (lf 16040943823) (lf 425995)) (node (node (lf 846763051944411276) (lf 114361557975048) (lf 846763051944411276) (lf 846763051944411276)) (lf 15772377291) (lf 3350935) (lf 85767678754844)) (node (node (lf 1409189) (lf 8191246158425383026700) (lf 1409189) (lf 1409189)) (lf 66526963769417) (lf 3359031) (lf 128649974431796))) (node (node (node (lf 385035) (lf 8634085152666482901082) (lf 385035) (lf 385035)) (node (lf 16040468655) (lf 7305649331493499338784) (lf 16040468655) (lf 16040468655)) (lf 131407143526599) (lf 3473789)) (node (node (lf 12416458903) (lf 999881586956746760) (lf 12416458903) (lf 12416458903)) (node (lf 11732412989545260630046) (lf 8191246178216592326704) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 2023603) (lf 981886979388424203)) (node (node (lf 14966595743) (lf 972888576092618760) (lf 14966595743) (lf 14966595743)) (lf 6376005711) (lf 3162383) (lf 94561624293420)) (node (node (lf 7046750217) (lf 7674584206371291693076) (lf 7046750217) (lf 7046750217)) (lf 122610245066907) (lf 3506497) (lf 136347495612468)))) (node (node (node (node (lf 1138823) (lf 119852807929910) (lf 1138823) (lf 1138823)) (node (lf 1417261) (lf 8191264177221939052564) (lf 1417261) (lf 1417261)) (lf 14967070879) (lf 3178841)) (node (node (lf 1140957193) (lf 118755510910984) (lf 1140957193) (lf 1140957193)) (node (lf 3959873587) (lf 7305703376888051138596) (lf 3959873587) (lf 3959873587)) (lf 1925227) (lf 1053928083772227612)) (node (node (lf 120409073885339) (lf 101166075904008) (lf 120409073885339) (lf 120409073885339)) (lf 5033746499) (lf 1693419988130267224) (lf 136348502523990)) (node (node (lf 123705863938193) (lf 7453151215494289850380) (lf 123705863938193) (lf 123705863938193)) (lf 53331750363153) (lf 3375389) (lf 981879282807144492))) (node (node (node (lf 319495) (lf 12482838586) (lf 319495) (lf 319495)) (node (lf 103915460059277) (lf 7305676347593705472022) (lf 103915460059277) (lf 103915460059277)) (lf 123709958062240) (lf 3391845)) (node (node (lf 936845490254913676) (lf 101164465094664) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 1531963) (lf 7305703377987562766374) (lf 1531963) (lf 1531963)) (lf 7315693613) (lf 1116987274916986924)) (node (node (lf 10478164982626875768844) (lf 101166478606344) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 57729259986953) (lf 16577716415) (lf 15436144742)) (node (node (lf 15235080355) (lf 828753600296828940) (lf 15235080355) (lf 15235080355)) (lf 14497235092) (lf 3260715) (lf 8634085127377715462188))) (node (node (node (lf 80999653353768227677749252) (lf 1053965465221333064) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719399) (lf 7453223280784909303834) (lf 3288719399) (lf 3288719399)) (lf 1892455) (lf 3408249)) (node (node (lf 1243008891726479364) (lf 972858889278226440) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12953559227) (lf 8560226090190170095654) (lf 12953559227) (lf 12953559227)) (lf 1076488969238724782) (lf 102263909990454)) (node (node (lf 2214846487) (lf 130854232637448) (lf 2214846487) (lf 2214846487)) (lf 14027415693) (lf 3383707) (lf 1035913683047710748)) (node (node (lf 6912663591) (lf 6493929535256949604372) (lf 6912663591) (lf 6912663591)) (lf 2040025) (lf 3391803) (lf 12482723892))) (node (node (node (lf 1187979) (lf 9150639022727563657306) (lf 1187979) (lf 1187979)) (node (lf 12819226791) (lf 7305658338692754096160) (lf 12819226791) (lf 12819226791)) (lf 9076870068535266164902) (lf 94567060045835)) (node (node (lf 14563942549) (lf 792718200033984520) (lf 14563942549) (lf 14563942549)) (node (lf 12819325087) (lf 972886383511928902) (lf 12819325087) (lf 12819325087)) (lf 135255098540210) (lf 12482723851)) (node (node (lf 12819095703) (lf 1044949469739221000) (lf 12819095703) (lf 12819095703)) (lf 7449731147) (lf 3293455) (lf 981879282806980652)) (node (node (lf 1333122667527847972) (lf 8191102047635353419796) (lf 1333122667527847972) (lf 1333122667527847972)) (lf 122060489179290) (lf 3211591) (lf 1117012562409111604)))) (node (node (node (node (lf 1335435) (lf 136347495612470) (lf 1335435) (lf 1335435)) (node (lf 26941055082509) (lf 8560226080294565445652) (lf 26941055082509) (lf 26941055082509)) (lf 53332690018337) (lf 3440987)) (node (node (lf 2214731785) (lf 127555697860712) (lf 2214731785) (lf 2214731785)) (node (lf 1387172460461703188) (lf 8191147092427720228900) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 131407546245291) (lf 1116978478555529244)) (node (node (lf 8043618172539944263818) (lf 972867685371379720) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 98530627489893313900199942) (lf 136905708208312) (lf 1117012563415990362)) (node (node (lf 8265006124671624773776) (lf 8559955859918876213260) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 12396644407632502259728) (lf 3178785) (lf 11543314476))) (node (node (node (lf 1630343) (lf 981890277923422272) (lf 1630343) (lf 1630343)) (node (lf 103915728511117) (lf 891813891356016662) (lf 103915728511117) (lf 103915728511117)) (lf 6913040483) (lf 3539307)) (node (node (lf 1812127763) (lf 972854491231649800) (lf 1812127763) (lf 1812127763)) (node (lf 11585104749883086422042) (lf 891813892429758502) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1957999) (lf 105562176487476)) (node (node (lf 86322065875085) (lf 891809487940616200) (lf 86322065875085) (lf 86322065875085)) (lf 57730333745161) (lf 16510599358) (lf 15704612970)) (node (node (lf 1351717) (lf 7453277316283856453644) (lf 1351717) (lf 1351717)) (lf 47834326425623) (lf 3506477) (lf 1116987273641754668))) (node (node (node (lf 95118293082253) (lf 16643981384) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228243499) (lf 7453250302382673575962) (lf 4228243499) (lf 4228243499)) (lf 128108608643271) (lf 3506553)) (node (node (lf 47832447049751) (lf 720658405899026440) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953559197) (lf 7674737340853250474026) (lf 12953559197) (lf 12953559197)) (lf 1007715) (lf 123154362794038)) (node (node (lf 4228112411) (lf 1044939574134423560) (lf 4228112411) (lf 4228112411)) (lf 1941713) (lf 3260681) (lf 105563585773596)) (node (node (lf 95668720124038) (lf 7305604288900155785236) (lf 95668720124038) (lf 95668720124038)) (lf 52232909840411) (lf 3244351) (lf 5771952180))) (node (node (node (lf 1695889) (lf 9150639026026098540640) (lf 1695889) (lf 1695889)) (node (lf 4362477615) (lf 891813892027105312) (lf 4362477615) (lf 4362477615)) (lf 7047274597) (lf 1105931)) (node (node (lf 118757994446996) (lf 1044919782924828680) (lf 118757994446996) (lf 118757994446996)) (node (lf 175926223028272) (lf 999917876880851032) (lf 175926223028272) (lf 175926223028272)) (lf 8121147495) (lf 1008911876090232843)) (node (node (lf 53328528777233) (lf 1044957166320730120) (lf 53328528777233) (lf 53328528777233)) (lf 14027448523) (lf 3227925) (lf 1116987273641361452)) (node (node (lf 90068884478223274941366282) (lf 8191147083631627206676) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 6510321693) (lf 3457353) (lf 128649974808628))))) (node (node (node (node (node (lf 548869) (lf 1117021358502264884) (lf 548869) (lf 548869)) (node (lf 102816082649251) (lf 7305766418486741418004) (lf 102816082649251) (lf 102816082649251)) (lf 12913153249393756454942) (lf 3178833)) (node (node (lf 1433735) (lf 16643981412) (lf 1433735) (lf 1433735)) (node (lf 97318457409680) (lf 7969930276531855818784) (lf 97318457409680) (lf 97318457409680)) (lf 7047258185) (lf 864776894657298443)) (node (node (lf 50031738724379) (lf 891800691847462920) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691389105) (lf 8560226107782356140102) (lf 106115691389105) (lf 106115691389105)) (lf 2040055) (lf 123154362794056)) (node (node (lf 10805829789) (lf 6051198665889813790732) (lf 10805829789) (lf 10805829789)) (lf 14966972619) (lf 3293463) (lf 1116987273641377836))) (node (node (node (lf 2483101701) (lf 15033172022) (lf 2483101701) (lf 2483101701)) (node (lf 11068532857727317475340) (lf 6125057705276382412822) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 12986944728738332016672) (lf 3342687)) (node (node (lf 5436219409) (lf 675616911396012040) (lf 5436219409) (lf 5436219409)) (node (lf 34638307581975) (lf 7969885242734605287460) (lf 34638307581975) (lf 34638307581975)) (lf 1071986469458690250) (lf 1008900883591462956)) (node (node (lf 18143888236557) (lf 891803990382395400) (lf 18143888236557) (lf 18143888236557)) (lf 15436669062) (lf 1007709) (lf 15033491552)) (node (node (lf 6644097059) (lf 6272586616372495335436) (lf 6644097059) (lf 6644097059)) (lf 6107619411) (lf 3211559) (lf 1116987273641639980))) (node (node (node (lf 352267) (lf 123158187999296) (lf 352267) (lf 352267)) (node (lf 8707709976289488486564) (lf 8560181045397803286550) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15772442787) (lf 3482023)) (node (node (lf 10403111059) (lf 747678904554258440) (lf 10403111059) (lf 10403111059)) (node (lf 105015911276715) (lf 1044936279760633894) (lf 105015911276715) (lf 105015911276715)) (lf 16040943847) (lf 119856096297012)) (node (node (lf 720662262378037388) (lf 104465953177608) (lf 720662262378037388) (lf 720662262378037388)) (lf 99740291233317385788735498) (lf 3260675) (lf 774704904525938716)) (node (node (lf 11544076450) (lf 7453376395475658784780) (lf 11544076450) (lf 11544076450)) (lf 53332287348809) (lf 3473717) (lf 5771804724))) (node (node (node (lf 253969) (lf 819286) (lf 253969) (lf 253969)) (node (lf 11879702699) (lf 7674737332057157451802) (lf 11879702699) (lf 11879702699)) (lf 135805324288199) (lf 3391869)) (node (node (lf 86871553228934) (lf 891795194289242120) (lf 86871553228934) (lf 86871553228934)) (node (lf 34638576148527) (lf 1071957878195994672) (lf 34638576148527) (lf 34638576148527)) (lf 111830139851395718072385586) (lf 1138742)) (node (node (lf 10805829787) (lf 1044943972181000200) (lf 10805829787) (lf 10805829787)) (lf 1695823) (lf 3260685) (lf 10469802012)) (node (node (lf 2617548809) (lf 8191075026037589147668) (lf 2617548809) (lf 2617548809)) (lf 104576584816600607743361050) (lf 3408193) (lf 119852807929908)))) (node (node (node (node (lf 286739) (lf 12885426230) (lf 286739) (lf 286739)) (node (lf 8633859947400709554314) (lf 7969885233938512265236) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 15101321423) (lf 3359063)) (node (node (lf 1695919) (lf 81372115009544) (lf 1695919) (lf 1695919)) (node (lf 1466419) (lf 7969741127546529169444) (lf 1466419) (lf 1466419)) (lf 1908966) (lf 1008892087498440732)) (node (node (lf 102815008792731) (lf 1044923081459761160) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115557171361) (lf 8191327260602071187536) (lf 106115557171361) (lf 106115557171361)) (lf 13872496543863466164312) (lf 119855827861590)) (node (node (lf 12953329821) (lf 828743704692031500) (lf 12953329821) (lf 12953329821)) (lf 16040845519) (lf 3244315) (lf 864785693166534700))) (node (node (node (lf 1105927) (lf 15704342582) (lf 1105927) (lf 1105927)) (node (lf 103915460059301) (lf 7305658333195195957270) (lf 103915460059301) (lf 103915460059301)) (lf 123710025113761) (lf 3514795)) (node (node (lf 11879587985) (lf 747674506507681800) (lf 11879587985) (lf 11879587985)) (node (lf 11437512784544503578646) (lf 8560226089090658467876) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1941613) (lf 11543085067)) (node (node (lf 10477894764999764770828) (lf 1044926379994693640) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 44535120453641) (lf 1933500) (lf 819211)) (node (node (lf 15235063971) (lf 7305631306099873546252) (lf 15235063971) (lf 15235063971)) (lf 1777875) (lf 3457321) (lf 119858310889516))) (node (node (node (lf 1400971) (lf 704584) (lf 1400971) (lf 1400971)) (node (lf 8707709976289488437388) (lf 7305631313796454940698) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 13134604255219359170596) (lf 3506547)) (node (node (lf 14161240211) (lf 891794094777597960) (lf 14161240211) (lf 14161240211)) (node (lf 855787295844155546) (lf 8191246172719034187814) (lf 855787295844155546) (lf 855787295844155546)) (lf 16040943791) (lf 1138740)) (node (node (lf 846764701413179532) (lf 118759604551688) (lf 846764701413179532) (lf 846764701413179532)) (lf 1053962173398212746) (lf 3449251) (lf 981870486713958428)) (node (node (lf 1368103) (lf 8560181039900245147660) (lf 1368103) (lf 1368103)) (lf 1549291054346977352) (lf 3408183) (lf 442420))) (node (node (node (lf 385031) (lf 123159932829786) (lf 385031) (lf 385031)) (node (lf 11745452199) (lf 7674584212968361459744) (lf 11745452199) (lf 11745452199)) (lf 135805726941383) (lf 3506557)) (node (node (lf 14563942551) (lf 1044917583901540360) (lf 14563942551) (lf 14563942551)) (node (lf 12953575611) (lf 7969930285327948841008) (lf 12953575611) (lf 12953575611)) (lf 1859795) (lf 102261292744715)) (node (node (lf 10671579287) (lf 1044946171204288520) (lf 10671579287) (lf 10671579287)) (lf 7449747535) (lf 3211535) (lf 864785690750517292)) (node (node (lf 3288637449) (lf 828753600833699860) (lf 3288637449) (lf 3288637449)) (lf 122610245001371) (lf 3522881) (lf 1008926169741606964)))) (node (node (node (node (lf 1204359) (lf 126450683002934) (lf 1204359) (lf 1204359)) (node (lf 26941055131685) (lf 8560199058696801173524) (lf 26941055131685) (lf 26941055131685)) (lf 1008928926708908190) (lf 3277145)) (node (node (lf 2214731789) (lf 666609718516678668) (lf 2214731789) (lf 2214731789)) (node (lf 12550824099) (lf 7453277329477995986980) (lf 12550824099) (lf 12550824099)) (lf 59930565173291) (lf 10470088732)) (node (node (lf 120409073868947) (lf 891802890870751240) (lf 120409073868947) (lf 120409073868947)) (lf 47833655337027) (lf 136905775456441) (lf 1008926169741606923)) (node (node (lf 123708011454621) (lf 7674512144379207122956) (lf 123708011454621) (lf 123708011454621)) (lf 12396644407632502259728) (lf 3440925) (lf 1008900880974020652))) (node (node (node (lf 581639) (lf 123157785346106) (lf 581639) (lf 581639)) (node (lf 103915728511141) (lf 7305703369191469744150) (lf 103915728511141) (lf 103915728511141)) (lf 123709957996704) (lf 3424613)) (node (node (lf 1204243) (lf 891789696731021320) (lf 1204243) (lf 1204243)) (node (lf 34638576050203) (lf 7674638259462424887334) (lf 34638576050203) (lf 34638576050203)) (lf 1941739) (lf 3624304651)) (node (node (lf 88521223397525) (lf 891806189405683720) (lf 88521223397525) (lf 88521223397525)) (lf 57730333810761) (lf 16040845503) (lf 15435874315)) (node (node (lf 12013887651) (lf 7305658327697637818380) (lf 12013887651) (lf 12013887651)) (lf 52232775721031) (lf 3309867) (lf 123156845821996))) (node (node (node (lf 9887580933094851559428) (lf 15033172040) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4228259887) (lf 828753601236353050) (lf 4228259887) (lf 4228259887)) (lf 57731273252903) (lf 3424633)) (node (node (lf 1220755) (lf 999880487445102600) (lf 1220755) (lf 1220755)) (node (lf 12685107373) (lf 8191327237512327004198) (lf 12685107373) (lf 12685107373)) (lf 1007735) (lf 9060286518)) (node (node (lf 4228128799) (lf 891817184522125320) (lf 4228128799) (lf 4228128799)) (lf 1941707) (lf 3178761) (lf 10469408796)) (node (node (lf 30239724199971) (lf 7305586274501646270484) (lf 30239724199971) (lf 30239724199971)) (lf 16711950553) (lf 3440955) (lf 1116994970222805044))) (node (node (node (lf 1187975) (lf 136354072559706) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 7674593220167616217120) (lf 16040452263) (lf 16040452263)) (lf 9076870067985174806694) (lf 9060139019)) (node (node (lf 14564139157) (lf 891797393312530440) (lf 14564139157) (lf 14564139157)) (node (lf 864796144299262110) (lf 999907981276201030) (lf 864796144299262110) (lf 864796144299262110)) (lf 991349) (lf 12483387450)) (node (node (lf 14966579351) (lf 999917870841004040) (lf 14966579351) (lf 14966579351)) (lf 6375989319) (lf 3326223) (lf 1008900880973856812)) (node (node (lf 1400875) (lf 8560036929110215540756) (lf 1400875) (lf 1400875)) (lf 120410617757850) (lf 3227975) (lf 123152013983796)))) (node (node (node (node (lf 1335443) (lf 1053962166686400566) (lf 1335443) (lf 1335443)) (node (lf 59926672416805) (lf 8191327227616722354196) (lf 59926672416805) (lf 59926672416805)) (lf 53332689952801) (lf 3490139)) (node (node (lf 3288473609) (lf 972886379015635014) (lf 3288473609) (lf 3288473609)) (node (lf 11363716796102272647188) (lf 891813892295540772) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 131407411962059) (lf 94567060111404)) (node (node (lf 8043618171440365453450) (lf 999889283538255880) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 98531217785703672605851654) (lf 1007723) (lf 1117012563684425818)) (node (node (lf 1335331) (lf 8781316788803793485836) (lf 1335331) (lf 1335331)) (lf 15101206735) (lf 3211553) (lf 981879282807259180))) (node (node (node (lf 9740205138888510980100) (lf 1035933474257174592) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130304007577741) (lf 1044936278686892054) (lf 130304007577741) (lf 130304007577741)) (lf 7181475939) (lf 3260783)) (node (node (lf 10134659219) (lf 999876089398525960) (lf 10134659219) (lf 10134659219)) (node (lf 105016045559979) (lf 909828290939273254) (lf 105016045559979) (lf 105016045559979)) (lf 61030076833839) (lf 105557411659787)) (node (node (lf 103914386186389) (lf 909823886718533640) (lf 103914386186389) (lf 103914386186389)) (lf 99135754527527676485877768) (lf 15973728446) (lf 16644104312)) (node (node (lf 3557138469) (lf 8191147079233580695564) (lf 3557138469) (lf 3557138469)) (lf 52232641372183) (lf 3522861) (lf 128654404042796))) (node (node (node (lf 10537279629) (lf 1053962166686400598) (lf 10537279629) (lf 10537279629)) (node (lf 7449468971) (lf 7674611231267590848538) (lf 7449468971) (lf 7449468971)) (lf 128108608643239) (lf 3539321)) (node (node (lf 10256632915856606773254) (lf 738672804676943880) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12684992669) (lf 909828291610361904) (lf 12684992669) (lf 12684992669)) (lf 1007667) (lf 123151745204235)) (node (node (lf 6375596059) (lf 909835981346619400) (lf 6375596059) (lf 6375596059)) (lf 1712269) (lf 3326217) (lf 1008892084880998428)) (node (node (lf 1035923583015338118) (lf 8191048004439824875540) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 50033349713947) (lf 3277119) (lf 119852807815220))) (node (node (node (lf 1302667) (lf 136354475212896) (lf 1302667) (lf 1302667)) (node (lf 4362477613) (lf 7305766425083811184672) (lf 4362477613) (lf 4362477613)) (lf 66527500755017) (lf 774704906874748956)) (node (node (lf 118759605059732) (lf 738678302235164680) (lf 118759605059732) (lf 118759605059732)) (node (lf 175926223028256) (lf 7674737351848366751806) (lf 175926223028256) (lf 175926223028256)) (lf 8121147479) (lf 12886007872)) (node (node (lf 53330676293661) (lf 1071984262045827080) (lf 53330676293661) (lf 53330676293661)) (lf 14027448519) (lf 3162391) (lf 94563771793452)) (node (node (lf 90068884532267569981440010) (lf 8560081965106489327636) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 1826911) (lf 3195211) (lf 819252))))) (node (node (node (node (node (lf 155659) (lf 16643981364) (lf 155659) (lf 155659)) (node (lf 129204361715875) (lf 8560145015501272629268) (lf 129204361715875) (lf 129204361715875)) (lf 12913153249393488019486) (lf 3211601)) (node (node (lf 1695879) (lf 136354877866086) (lf 1695879) (lf 1695879)) (node (lf 864788446912544912) (lf 828753601907441700) (lf 864788446912544912) (lf 864788446912544912)) (lf 8121032777) (lf 85770967367708)) (node (node (lf 85231410240267290920763402) (lf 936836688792256520) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691389089) (lf 8191327255104513048646) (lf 106115691389089) (lf 106115691389089)) (lf 16712130791) (lf 128651921014856)) (node (node (lf 123705863954589) (lf 6124985642184786214924) (lf 123705863954589) (lf 123705863954589)) (lf 16040714443) (lf 3326231) (lf 837764093523214380))) (node (node (node (lf 1409392645) (lf 128649974808630) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292645) (lf 6493992586751244533782) (lf 97318390292645) (lf 97318390292645)) (lf 12986944727638820388896) (lf 3375457)) (node (node (lf 10805715085) (lf 693631310173929480) (lf 10805715085) (lf 10805715085)) (node (lf 65425170161703) (lf 8191246171619522560036) (lf 65425170161703) (lf 65425170161703)) (lf 1071986469458690218) (lf 94567328940076)) (node (node (lf 15944730714125) (lf 936839987327189000) (lf 15944730714125) (lf 15944730714125)) (lf 126457663250566) (lf 893021) (lf 15033171979)) (node (node (lf 11208532131) (lf 6493947545257412608012) (lf 11208532131) (lf 11208532131)) (lf 5839151171) (lf 3227943) (lf 8265123224305089069100))) (node (node (node (lf 614411) (lf 12885721152) (lf 614411) (lf 614411)) (node (lf 8707655931444491223180) (lf 7969930271034297679894) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 59930162520101) (lf 3359091)) (node (node (lf 12013723795) (lf 792714901499052040) (lf 12013723795) (lf 12013723795)) (node (lf 105015911211163) (lf 1071957877524906022) (lf 105015911211163) (lf 105015911211163)) (lf 131407411994831) (lf 9060515892)) (node (node (lf 846764701413228692) (lf 108863999754248) (lf 846764701413228692) (lf 846764701413228692)) (lf 14698537163) (lf 3285391) (lf 8486276978811053899804)) (node (node (lf 11544076450) (lf 7674737324360576057356) (lf 11544076450) (lf 11544076450)) (lf 66526963769431) (lf 3506485) (lf 119852807667764))) (node (node (node (lf 385041) (lf 1117021358502264918) (lf 385041) (lf 385041)) (node (lf 11879702695) (lf 7969885237237047148570) (lf 11879702695) (lf 11879702695)) (lf 135805324288167) (lf 3416479)) (node (node (lf 10805764245) (lf 936831191234035720) (lf 10805764245) (lf 10805764245)) (node (lf 96111964126363120197550110) (lf 7674737344151785357360) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 2023651) (lf 864793387331960843)) (node (node (lf 10805829783) (lf 1071965570347876360) (lf 10805829783) (lf 10805829783)) (lf 5436465227) (lf 3293453) (lf 128653330300956)) (node (node (lf 3288653833) (lf 8560009907512451268628) (lf 3288653833) (lf 3288653833)) (lf 104576584825607806998102042) (lf 3440961) (lf 123151745466420)))) (node (node (node (node (lf 548883) (lf 5771952182) (lf 548883) (lf 548883)) (node (lf 8633913991695816810634) (lf 8191246162823429537812) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 15101321375) (lf 3408215)) (node (node (lf 7600842271574581133446) (lf 108859503460360) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3691421747) (lf 8560054952304818077732) (lf 3691421747) (lf 3691421747)) (lf 16644907238) (lf 1008892084880637963)) (node (node (lf 102814874558611) (lf 765702099425329160) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115557105825) (lf 8560262142076933308496) (lf 106115557105825) (lf 106115557105825)) (lf 1693419988264583272) (lf 123154362794070)) (node (node (lf 15100813469) (lf 7010429357724455305228) (lf 15100813469) (lf 15100813469)) (lf 1712209) (lf 3277083) (lf 105564659515436))) (node (node (node (lf 73735) (lf 1117021358502264886) (lf 73735) (lf 73735)) (node (lf 95119232770189) (lf 7969741119849947774998) (lf 95119232770189) (lf 95119232770189)) (lf 123709622460577) (lf 3539297)) (node (node (lf 14027071633) (lf 765688905285599240) (lf 14027071633) (lf 14027071633)) (node (lf 16711688377) (lf 828755801064947750) (lf 16711688377) (lf 16711688377)) (lf 7315742821) (lf 11543863340)) (node (node (lf 10478164982626875817996) (lf 1071947978161569800) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 57730333745223) (lf 16577847519) (lf 1138788)) (node (node (lf 11476983971) (lf 6493992581253686394892) (lf 11476983971) (lf 11476983971)) (lf 1728661) (lf 3195179) (lf 9150566939844758159404))) (node (node (node (lf 1663115) (lf 1008926169741606984) (lf 1663115) (lf 1663115)) (node (lf 1433647) (lf 6272631660065350516762) (lf 1433647) (lf 1433647)) (lf 13134604257418382426148) (lf 3252619)) (node (node (lf 7748434236364146507923) (lf 909808493555515400) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 846779546229620890) (lf 7969930279830390702118) (lf 846779546229620890) (lf 846779546229620890)) (lf 16040911055) (lf 136348502523956)) (node (node (lf 1302559) (lf 122058139484168) (lf 1302559) (lf 1302559)) (lf 1712331) (lf 3514795) (lf 1008892084880834588)) (node (node (lf 3691307043) (lf 8191264172823892541452) (lf 3691307043) (lf 3691307043)) (lf 16711950553) (lf 3522871) (lf 102259413696564))) (node (node (node (lf 647215) (lf 14630551642) (lf 647215) (lf 647215)) (node (lf 12819226795) (lf 8191093047033168429088) (lf 12819226795) (lf 12819226795)) (lf 131407143297191) (lf 3539325)) (node (node (lf 14564139159) (lf 720660604922314760) (lf 14564139159) (lf 14564139159)) (node (lf 12953575599) (lf 8191327243009885143088) (lf 12953575599) (lf 12953575599)) (lf 1859763) (lf 102263910334522)) (node (node (lf 12819095707) (lf 972891874627551240) (lf 12819095707) (lf 12819095707)) (lf 5302214727) (lf 3244303) (lf 94562832252972)) (node (node (lf 7046733833) (lf 7305658332095684329492) (lf 7046733833) (lf 7046733833)) (lf 122060489244874) (lf 3547567) (lf 1053962166686400564)))) (node (node (node (node (lf 1335431) (lf 128649974693942) (lf 1335431) (lf 1335431)) (node (lf 26941055131661) (lf 7969930269934786052116) (lf 26941055131661) (lf 26941055131661)) (lf 1843297) (lf 3359067)) (node (node (lf 3288473613) (lf 936833392740794394) (lf 3288473613) (lf 3288473613)) (node (lf 12550824083) (lf 7674638258362913259556) (lf 12550824083) (lf 12550824083)) (lf 61030076604459) (lf 10469212171)) (node (node (lf 6862900449933387776138) (lf 909817289648668680) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 47834058006599) (lf 136904835801273) (lf 119856096378970)) (node (node (lf 15100813457) (lf 7969660049559096819724) (lf 15100813457) (lf 15100813457)) (lf 1513254010252492816) (lf 3490077) (lf 1035922479140896812))) (node (node (node (lf 1237127) (lf 12483067962) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 7969786155846221561878) (lf 97318390243469) (lf 97318390243469)) (lf 123709555343520) (lf 3457381)) (node (node (lf 1543675923) (lf 909804095508938760) (lf 1543675923) (lf 1543675923)) (node (lf 11585104751532957909034) (lf 7969786164642314584102) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 15906726061) (lf 102258474123275)) (node (node (lf 88521223397517) (lf 101166881308680) (lf 88521223397517) (lf 88521223397517)) (lf 48933703852041) (lf 16510730462) (lf 15704580202)) (node (node (lf 15235113123) (lf 7453250294686092181516) (lf 15235113123) (lf 15235113123)) (lf 52232775720983) (lf 3440941) (lf 1053936877919043628))) (node (node (node (lf 9887652990688889487364) (lf 819272) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7449485359) (lf 7453232287984164061210) (lf 7449485359) (lf 7449485359)) (lf 61029808136231) (lf 3449251)) (node (node (lf 1286293) (lf 1044916484389896200) (lf 1286293) (lf 1286293)) (node (lf 12685107357) (lf 828759099868315690) (lf 12685107357) (lf 12685107357)) (lf 974947) (lf 9060401206)) (node (node (lf 6375612447) (lf 936853181466918920) (lf 6375612447) (lf 6375612447)) (lf 1663117) (lf 3211529) (lf 85767678771228)) (node (node (lf 56628540137507) (lf 7674521155976508391444) (lf 56628540137507) (lf 56628540137507)) (lf 1794139) (lf 3506491) (lf 105559827677236))) (node (node (node (lf 1302673) (lf 15033204832) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 7305676353091263610912) (lf 16040583343) (lf 16040583343)) (lf 1908841) (lf 9060401163)) (node (node (lf 14564139169) (lf 936833390257324040) (lf 14564139169) (lf 14564139169)) (node (lf 1581121) (lf 1044943977549987910) (lf 1581121) (lf 1581121)) (lf 958565) (lf 105562176667712)) (node (node (lf 14966841503) (lf 1044953867785797640) (lf 14966841503) (lf 14966841503)) (lf 7449731143) (lf 3178773) (lf 1053936877918650412)) (node (node (lf 58827831877675) (lf 7305703368091958116372) (lf 58827831877675) (lf 58827831877675)) (lf 6510321755) (lf 3260743) (lf 1053965465221333044)))) (node (node (node (node (lf 89070240874630) (lf 14630469686) (lf 89070240874630) (lf 89070240874630)) (node (lf 59926672416781) (lf 6125039690877872898070) (lf 59926672416781) (lf 59926672416781)) (lf 53332555735073) (lf 3539291)) (node (node (lf 5435957257) (lf 972886379418288198) (lf 5435957257) (lf 5435957257)) (node (lf 1387172460461588500) (lf 936849888569327652) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 131407411962027) (lf 94567328546860)) (node (node (lf 8043618172539877081226) (lf 765703198936973320) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 98531217821735768159698950) (lf 1007707) (lf 123154362826848)) (node (node (lf 2617548835) (lf 7305586270103599759372) (lf 2617548835) (lf 2617548835)) (lf 15101206673) (lf 3244321) (lf 1008900880974135340))) (node (node (node (lf 1138699) (lf 1053947873035092032) (lf 1138699) (lf 1138699)) (node (lf 103915460010125) (lf 7674737329858134196246) (lf 103915460010125) (lf 103915460010125)) (lf 7181492323) (lf 3285391)) (node (node (lf 10403094675) (lf 1071933684510195720) (lf 10403094675) (lf 10403094675)) (node (lf 105016045559963) (lf 936849888703545382) (lf 105016045559963) (lf 105016045559963)) (lf 1648378493627121710) (lf 9060286516)) (node (node (lf 103914386186381) (lf 936845484885409800) (lf 103914386186381) (lf 103914386186381)) (lf 1663051) (lf 135255903944894) (lf 16643981323)) (node (node (lf 6778363941) (lf 891813890684928012) (lf 6778363941) (lf 6778363941)) (lf 65426780905495) (lf 3375413) (lf 9150638997438796218412))) (node (node (node (lf 11611021453) (lf 123152013983830) (lf 11611021453) (lf 11611021453)) (node (lf 4228243495) (lf 8191120065332397817882) (lf 4228243495) (lf 4228243495)) (lf 135805726957799) (lf 3187075)) (node (node (lf 10256777031044682629126) (lf 747680004065902600) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 864795044787617948) (lf 936849889374634032) (lf 864795044787617948) (lf 864795044787617948)) (lf 811091) (lf 6711328779)) (node (node (lf 4228112407) (lf 936857579513495560) (lf 4228112407) (lf 4228112407)) (lf 15906513037) (lf 3178765) (lf 10469572636)) (node (node (lf 126455045701766) (lf 8559982885914686996500) (lf 126455045701766) (lf 126455045701766)) (lf 104576584825608357357961290) (lf 3309887) (lf 123151745351732))) (node (node (node (lf 1433739) (lf 15435874404) (lf 1433739) (lf 1433739)) (node (lf 106114751766673) (lf 7969885240535582031904) (lf 106114751766673) (lf 106114751766673)) (lf 8121032807) (lf 85770967089180)) (node (node (lf 118759605141654) (lf 747685501624123400) (lf 118759605141654) (lf 118759605141654)) (node (lf 175926222913568) (lf 7969885257028256448574) (lf 175926222913568) (lf 175926222913568)) (lf 8121147447) (lf 12885426187)) (node (node (lf 10625612834976808796176) (lf 5534689831825006821388) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 14966989007) (lf 3211543) (lf 1008900880973873196)) (node (node (lf 129204361732267) (lf 891813891221798932) (lf 129204361732267) (lf 129204361732267)) (lf 53332690034775) (lf 3244363) (lf 136347495727156))))) (node (node (node (node (node (lf 286731) (lf 102259413696566) (lf 286731) (lf 286731)) (node (lf 129205167022243) (lf 7453376399873705295892) (lf 129205167022243) (lf 129205167022243)) (lf 12913148743045081579550) (lf 3244369)) (node (node (lf 1433759) (lf 136355146301546) (lf 1433759) (lf 1433759)) (node (lf 105564995960976) (lf 7305658340891777351716) (lf 105564995960976) (lf 105564995960976)) (lf 16644907238) (lf 85767678558219)) (node (node (lf 85232590831888008332066826) (lf 972865486348091400) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691323553) (lf 8560262136579375169606) (lf 106115691323553) (lf 106115691323553)) (lf 2023655) (lf 1105992)) (node (node (lf 15100813471) (lf 6272559594774731063308) (lf 15100813471) (lf 15100813471)) (lf 14966972615) (lf 3162395) (lf 8043618180232095678508))) (node (node (node (lf 2483134469) (lf 819254) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292621) (lf 6494001593950499291158) (lf 97318390292621) (lf 97318390292621)) (lf 123710025179345) (lf 3440993)) (node (node (lf 11879456909) (lf 720652908340805640) (lf 11879456909) (lf 11879456909)) (node (lf 65424633159703) (lf 7969930278730879074340) (lf 65424633159703) (lf 65424633159703)) (lf 1071986469458493610) (lf 1053936879865249836)) (node (node (lf 18143888187405) (lf 972868784883023880) (lf 18143888187405) (lf 18143888187405)) (lf 48933703852103) (lf 1711434936395595868) (lf 1117015861950873696)) (node (node (lf 11476967587) (lf 7305604284502109274124) (lf 11476967587) (lf 11476967587)) (lf 1794259) (lf 3260711) (lf 8486484153190006341676))) (node (node (node (lf 1155211) (lf 136352327729216) (lf 1155211) (lf 1155211)) (node (lf 8707709976289488486540) (lf 8560226081394077073430) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 13134604257418583777378) (lf 3391859)) (node (node (lf 14161207443) (lf 101165002031112) (lf 14161207443) (lf 14161207443)) (node (lf 855787295844221098) (lf 7674737338654227218470) (lf 855787295844221098) (lf 855787295844221098)) (lf 131407411994799) (lf 6711312395)) (node (node (lf 846764701413228684) (lf 111063023042568) (lf 846764701413228684) (lf 846764701413228684)) (lf 15772278987) (lf 3318163) (lf 94568469331996)) (node (node (lf 1351842) (lf 7969885229540465754124) (lf 1351842) (lf 1351842)) (lf 66526426882121) (lf 3522869) (lf 123151745204276))) (node (node (node (lf 647185) (lf 16643981398) (lf 647185) (lf 647185)) (node (lf 12819243183) (lf 8191246166121964421146) (lf 12819243183) (lf 12819243183)) (lf 128108608413863) (lf 3441021)) (node (node (lf 12416376981) (lf 972859988789870600) (lf 12416376981) (lf 12416376981)) (node (lf 11732417495893667069982) (lf 7969885249331675054128) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 2023635) (lf 102263641784378)) (node (node (lf 12819112095) (lf 936859778536783880) (lf 12819112095) (lf 12819112095)) (lf 5436465223) (lf 3326221) (lf 136349911810076)) (node (node (lf 7046832167) (lf 7305649324896429572116) (lf 7046832167) (lf 7046832167)) (lf 122610245066955) (lf 3473729) (lf 704564)))) (node (node (node (node (lf 77978150488493595035746308) (lf 589878) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8633913991695749628042) (lf 8560181044298291658772) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 14967070927) (lf 3490135)) (node (node (lf 1187857) (lf 108859906113544) (lf 1187857) (lf 1187857)) (node (lf 3959857203) (lf 828759099465662500) (lf 3959857203) (lf 3959857203)) (lf 2031849) (lf 85770967482396)) (node (node (lf 120407060603027) (lf 792723697592205320) (lf 120407060603027) (lf 120407060603027)) (lf 106115288670369) (lf 1693419988264583256) (lf 1106006)) (node (node (lf 106113677893777) (lf 7305577262904345001996) (lf 106113677893777) (lf 106113677893777)) (lf 53331750412361) (lf 3326235) (lf 94563771940908))) (node (node (node (lf 188423) (lf 16643981366) (lf 188423) (lf 188423)) (node (lf 130303739125925) (lf 8191102048734865047574) (lf 130303739125925) (lf 130303739125925)) (lf 123709958062288) (lf 3375461)) (node (node (lf 14027202705) (lf 792710503452475400) (lf 14027202705) (lf 14027202705)) (node (lf 16644571321) (lf 828759099599880230) (lf 16644571321) (lf 16644571321)) (lf 7315742765) (lf 1116987274648551468)) (node (node (lf 10478164980977407000588) (lf 792726996127137800) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 48933166964745) (lf 16577847487) (lf 136348502524004)) (node (node (lf 12013854883) (lf 7305649320498383061004) (lf 12013854883) (lf 12013854883)) (lf 1777813) (lf 3244331) (lf 1008900881242652716))) (node (node (node (lf 1155085) (lf 14630469704) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 6493992588950267789338) (lf 3288719403) (lf 3288719403)) (lf 13134604257418583777316) (lf 3375481)) (node (node (lf 1220629) (lf 936830091722391560) (lf 1220629) (lf 1220629)) (node (lf 855786745484361882) (lf 8191291208715307974694) (lf 855786745484361882) (lf 855786745484361882)) (lf 16040911023) (lf 102258474139659)) (node (node (lf 2214846491) (lf 127555697704968) (lf 2214846491) (lf 2214846491)) (lf 15906513099) (lf 3547567) (lf 85768618278940)) (node (node (lf 3691372583) (lf 6124994653782087483412) (lf 3691372583) (lf 3691372583)) (lf 1843417) (lf 3359035) (lf 981886979388424244))) (node (node (node (lf 81605370723245044590002182) (lf 128657491050586) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 828753601639006240) (lf 16040452267) (lf 16040452267)) (lf 9076870068535266394310) (lf 3383707)) (node (node (lf 12416458901) (lf 738675003700232200) (lf 12416458901) (lf 12416458901)) (node (lf 12819325103) (lf 936857586492899398) (lf 12819325103) (lf 12819325103)) (lf 1728691) (lf 1053944576715079738)) (node (node (lf 14966579355) (lf 999913472794427400) (lf 14966579355) (lf 14966579355)) (lf 6375989323) (lf 3260687) (lf 94563771777068)) (node (node (lf 7046832137) (lf 7674593213570546450452) (lf 7046832137) (lf 7046832137)) (lf 122060489244826) (lf 3162439) (lf 14630469684)))) (node (node (node (node (lf 1204363) (lf 704566) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 8191291198819703324692) (lf 24741897609229) (lf 24741897609229)) (lf 53332690018385) (lf 3391835)) (node (node (lf 5435957261) (lf 792721503602212896) (lf 5435957261) (lf 5435957261)) (node (lf 1387172460461703204) (lf 7969786163542802956324) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 109412288167125515646877738) (lf 10470121500)) (node (node (lf 8043492070650799079562) (lf 936838887815544840) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 56630687899719) (lf 136905708339416) (lf 14630871130)) (node (node (lf 15101075617) (lf 8191020978444014092300) (lf 15101075617) (lf 15101075617)) (lf 1513262256791076880) (lf 3522845) (lf 1053936877918814252))) (node (node (node (lf 1368199) (lf 136351925076026) (lf 1368199) (lf 1368199)) (node (lf 130304007577765) (lf 8191147084731138834454) (lf 130304007577765) (lf 130304007577765)) (lf 1859683) (lf 3539301)) (node (node (lf 1812111379) (lf 936825693675814920) (lf 1812111379) (lf 1812111379)) (node (lf 11585104751532957909018) (lf 855785095410728998) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1941677) (lf 102263909990452)) (node (node (lf 103914654638235) (lf 855780690384781320) (lf 103914654638235) (lf 103914654638235)) (lf 57729796874249) (lf 16510730430) (lf 15704342539)) (node (node (lf 8338730055520019054755) (lf 7305703363693911605260) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 48934106488855) (lf 3457325) (lf 11543543852))) (node (node (node (lf 9887652997285959254020) (lf 15704342600) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3154468903) (lf 6494019610548032061466) (lf 3154468903) (lf 3154468903)) (lf 131407277777123) (lf 3473785)) (node (node (lf 47830836371475) (lf 1071938082556772360) (lf 47830836371475) (lf 47830836371475)) (node (lf 12953559213) (lf 1044936280029069354) (lf 12953559213) (lf 12953559213)) (lf 974899) (lf 119852807667723)) (node (node (lf 2080595991) (lf 972881979022753800) (lf 2080595991) (lf 2080595991)) (lf 15906463885) (lf 3227913) (lf 10469425180)) (node (node (lf 88859811120685952352403462) (lf 8191029990041315360788) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 51133398212635) (lf 3522875) (lf 12885426228))) (node (node (node (lf 1433745) (lf 128657893703776) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 7305703374689027883040) (lf 1450033) (lf 1450033)) (lf 66527500755045) (lf 123154362793995)) (node (node (lf 101165808402580) (lf 972862187813158920) (lf 101165808402580) (lf 101165808402580)) (node (lf 35738356162593) (lf 972891881070067792) (lf 35738356162593) (lf 35738356162593)) (lf 958517) (lf 981890277923356683)) (node (node (lf 1318945) (lf 1071975465952673800) (lf 1318945) (lf 1318945)) (lf 7449862223) (lf 3195157) (lf 11543150636)) (node (node (lf 90067113590792198824411146) (lf 7674638249566820237332) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 6241869853) (lf 3342663) (lf 15033172020)))) (node (node (node (node (lf 872488965) (lf 1117012562409111606) (lf 872488965) (lf 872488965)) (node (lf 59926403915789) (lf 7305631311597431685142) (lf 59926403915789) (lf 59926403915789)) (lf 53332287299617) (lf 3277151)) (node (node (lf 3288604689) (lf 972891876976427088) (lf 3288604689) (lf 3288604689)) (node (lf 34638307680295) (lf 1044936279626416164) (lf 34638307680295) (lf 34638307680295)) (lf 131407411765419) (lf 94567060275244)) (node (node (lf 1286173) (lf 792724797103849480) (lf 1286173) (lf 1286173)) (lf 13826056326) (lf 1007675) (lf 1035951068658057312)) (node (node (lf 2885984291) (lf 7453160222693544607756) (lf 2885984291) (lf 2885984291)) (lf 123159329751184) (lf 3277089) (lf 1053936877918928940))) (node (node (node (lf 106507) (lf 12885491776) (lf 106507) (lf 106507)) (node (lf 130303739076749) (lf 7969885235038023893014) (lf 130303739076749) (lf 130303739076749)) (lf 15772475619) (lf 3309935)) (node (node (lf 12013707411) (lf 675621309442588680) (lf 12013707411) (lf 12013707411)) (node (lf 103916399648923) (lf 972878685722574886) (lf 103916399648923) (lf 103916399648923)) (lf 1648378493358686254) (lf 5771788299)) (node (node (lf 88521223348365) (lf 972874282441244680) (lf 88521223348365) (lf 88521223348365)) (lf 12175256455500754599946) (lf 3195139) (lf 16644137080)) (node (node (lf 6778429477) (lf 1044936278015803404) (lf 6778429477) (lf 6778429477)) (lf 103367511432038939215151174) (lf 3391797) (lf 136350985551916))) (node (node (node (lf 11611119757) (lf 15033172054) (lf 11611119757) (lf 11611119757)) (node (lf 7449468967) (lf 7453277323980437848090) (lf 7449468967) (lf 7449468967)) (lf 131407277777095) (lf 3219847)) (node (node (lf 10256777044239291965446) (lf 792716001010696200) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1564735) (lf 972878686393663536) (lf 1564735) (lf 1564735)) (lf 811059) (lf 1105974)) (node (node (lf 6375596055) (lf 972886377069330440) (lf 6375596055) (lf 6375596055)) (lf 1941645) (lf 3195149) (lf 10469687324)) (node (node (lf 126455515504774) (lf 828750302298767380) (lf 126455515504774) (lf 126455515504774)) (lf 104576584825608357357961242) (lf 3350935) (lf 589876))) (node (node (node (lf 1695883) (lf 15704342628) (lf 1695883) (lf 1695883)) (node (lf 864788446912544912) (lf 8191246169420499304480) (lf 864788446912544912) (lf 864788446912544912)) (lf 66527500738633) (lf 85765396856843)) (node (node (lf 118759605141652) (lf 792721498568917000) (lf 118759605141652) (lf 118759605141652)) (node (lf 106115691421881) (lf 7969930293024530235454) (lf 106115691421881) (lf 106115691421881)) (lf 7986798679) (lf 1116998269764829248)) (node (node (lf 10625756950164884652048) (lf 5682263784414951669772) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 16040730831) (lf 3227927) (lf 1053936877918666796)) (node (node (lf 102815948431523) (lf 936849887495585812) (lf 102815948431523) (lf 102815948431523)) (lf 52232909938767) (lf 3260747) (lf 15435874356))))))
set_option maxRecDepth 524288 in
private def p19376 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbc06f40db805e036a19fc045067d014e01f8052853713dc14d429989ee0a6214ec4f705390a5e27b829683f7010c0fd4343808a0d0a286c4f30a190f8e28e83e287bf14741ef42b98a3e0ae215bc51f056d14462798510889f13d4227444789ea111a224c4f5089118ce32a86488c57195431945ed8cca198a2a0c64d0a8115e632685788ad319742b445eb8bda17aa2ebc5ed0bad171e2f685c68b7717b42dd45978bda165a314c62b0c51186e315861a8c1f18ac30745958c5616522fcc6430bf118d632186348a8719bc2a145df8bbe1902311c5df0c4518262ef86088c43188431f461f8c7a187a309c63d0c25167e31e859e8a7f197c29f45278cda149a333c66b0a4d198e33185268c9719a429346458cce149a271c64b09c5150e32284e2801f150c00745418a82003a29fc53f001d2dde05c802f16ed2cd60a78b34973f00dc5cf4b9389ee2e4a5d9c51d17652d660258b5896af012c5ab4b2d815a2cb20eec03703b9076e01b81da83bf00dc0ef420f8096083a104c04b0411082e025820a841b012c1064b1d80962c7224cc04b0931038e01a80e280c3011c0304b1580922c5208bc049022d045602481148237012408d4b35808202dc09081048b6f170c2d6c6430b6d15fe16b8b168ad716bc326857f02b200c41518bb487ff10ac59a406f8b5e16b4326865f0afe15ac03780dc864b00e4192406f87fe01ba2eec6210bb918062ef86008b0f19742c34b7396e6075a0ecc037003607625fbc249014e0a1a5fac04902de2fc25bac41f07252dae01b8b6a963f2dd40fd43db80962c7a1ebc3db07ae2c822b7c56f00dd1d8601380930ec12f360078bcd00a12fce057837b01192fc60578bef86fa02325e6cbcd0ac11d463a8805497db09a41434beb80862e2a5f4c5ef0aa52e160168045170a2f425f3c5890be12f8e0378be30ad52f261888bc88bf7197c2fd4be58096098c0464be38cbe17ec19f4be1805a2f825bec06f16fa03725f0c03b00060c621a5c04d06952f7e01b826501192f760ac804101720a8c5c54bdb8a022c825ecc01f00a915c6037857117af188431f84be97ab01e41434bd186ca00b41888bd097a700b45e8c32b06352f3e216839e8ae715cc0374bcd8c9a15025e5c02d01b92f2624a8342978f021c04081d8978b155c30345698ad201ba5e1c32b0725191e332864709c5176e31e85da9783084413f4bbf96fe162a2d9c6210b650e6630183988bef177c2fb4bbd86060a1a3a8c75100dd2eee2b5806e9773029c13f4bb78aae15825dac0b901b507de15981f697670fd41d183fd07bd185e01b86169763010c0fb4baf84f60bf22e8c6650ba12eb6016809902a205f406d8b7f0b392eae0558286863f00e41bd831e975316cc3108564974f029c11a827e974b09941434ba3808e029c11a80609743194c2f245498a9218225cfc26503b12e762868b9b8a4e194433286628b57170c32185aa9733017c0a5461784ca2daa2e7c6650c2d17262e485ce8ca719543294b978ae201ba5cac4f7051e0a622a8c2f90aa2173a5c9c28f052d2e461bf808c96cb13dc1478b64971f07e45bac06f16ea16b25c6c1a108aa075a2d2c64d0b49155e3268556971700bc0378b7d01c12d9614b8b65056d2e2633785ce8abf197c2af4b2189c6149c5908644970f197c2d64761829e048c03780530ea315a432e855c8e8b1d143a881c10ec12e162fb854980de15242b9456d8ada01ba2f9c64d0be52e0e18883bb06392e065be806e8a8b15140374b7f8c9a15fa5bec57f0c9a15b22a2c5450add15ee32e857a96f706fc3bb4b7984e2163601b81d88b0318f42c645458a8a160406d4b7782ae036a2c4c65f0b1117be32e85ee96eb197c2b54b718b3205fa5b7c06f16de166208cc0490231169e2c0863d0b4d15de32f85769673012c5b845a9809a2ce22a3c5470b512dce2d4806f0a8e15c25b8c26d0419047602480c302392dbe32e856896db00dc1388b6b834a0762191c0390645198633085268b9b012408e454f8a9e17325b2cb650b9d06c60d781b109e1063e16c818e96bf2d7c2e74b698ca216fe33285be96cf13fc18b83be8a9b18a42a685e905f517860d4801c8aa315442f045c98aa2178417d45c18cde17220a2c17701aa05122a5c5c105f6152c2f24b658cde16f259ec527167a1702287c4f30a1d192632484e28c2b1854337859096c7140c29b4b618cde18525afc66f0c9d182e337860a96bb164c5adc6550b812d660da826f0415063e0c7805b028d2d5e13682088c4f194c32a862696ab0b24166804b034e09b41054b53809a0e041a54b5196a225b4194895e96a30ccc4b8832d12b92d3e16982cc969b01d403c841296970b5c295433386660c9c4b14b4980720c7a5a3c5f5168b18f42c043218642118e22c846309e12d0e0b980e2968301fc042801c967f149c3198b3d8caa199a0d4c1a9035613c259dc03907020c7a59cc38306952cde1c5808c966b0df4599c16908252cc61b28396965f140c28c4b2d88562cae1be839e965302ac1878286964f140c2838486964b0b6c2954b238a4e1854590c66f0cc1126624c8b1f84de083258ec1ad04112c6e279850d08922c6632886318cca18c258bc4b70a552c560658116962713cc27e850e96230ea400e42b58a3e0a4417082b4961f0fd428e83fd07460f72285c4f30a15) (ReplayFast.packedGroup 6 0x336c0f181e519862a5266dc07301060a1c00a81c719b6330c48b4cdb83c2330c49e4cd983c2078c49f4cd794ae0a5a66ac03912ee11544af4cd392da2b34668c1e515d5333e1438ab4999b0a1c49f4ccb983a2bb2396c2ad0e5923a601c803512e623a41db896099930edc3874cc785ea2b425ccc2db17312b460418073050d2aae56881e31555331601b8921155e07ac5424add83ca078c5474a9d810601cc0f281e315ba2a74143828305ae2d9e11b852a89ff00540e344e389fe138c5b34cc3810a01cc1cf4be18ab217d41958be0998313ac27781b6997f0b4c1644b4196820c9265ec4c5087e11ba1f4c3e90b9906c60d8858c9977018465cc2d50a5532de1ec8108996b055c05c80e09967095c0eb4cb1818e038a62bc13b18ad32be27d84fd102d065e01a819701f1076e01b81db00320232656c6510c62111a30ac615025932ae168852a995310ec223424785b612dc02f8246994f0f3c6294c0b809a012c605418f89ee063a64fcaad157612545624c638a060f4c28c4739837a113a396c50307a21462365c0190b191ab6631842080230ab439f80110d961ab2371c2990b8e196c28746cb8dc60b5c023804b00321cb40e3824909fa12ac25a8739193e06fc3654c9f8876120458d4b3d8892295e31a85c28de70a3414c401180221bca526c0cf029126961b8857093431204396418f967a2e4a008c011031e1a5c0818a4f0e2d063e1088019149a063c4d281c31341293603e821100e2011c02580491346327c52682190506295a4d2c0470092085c10989a4994b06ec3654ca38876112264bc04d009210241f8418f8422325a008c07f00fa01ec00880490316063a527c04d009232824d0c047009601244d08a4d042a293a650c3a707e5327e00c81c288af115c2784c9d8c9618d42234c9b8032071a648c72d095a1ce2155c4fd0555153e2e38c9085570aac287854f0cb532661cf8360976f007c01d8bb70c81325e03e80710505325628e85ec992718c42f684d90891324632d850c991709946454c8f89aa13741df421f89ee16fc2f6821f053906ce0d981b509e13236021824f172d322e0d281da991302ac187827e990f0dc418884550639321605c8b7c990707bc5614c81812a027c4534c7f8832107c4b74c7d82da0b1408a4c7b815631e60b3808c98ef0d4c2954c75861e0a02639c0ab18e305a40464c6f87120c92636c263050531ae4df8025140111ee23d847710a931a658c850c985f10ec2264bcd98c2023402482cc925b2e6c58948d7985e0c6245ec02f008a125445e8965125a235c04a8025042a0c440d080b51799319e05680a51325319600f8052820b055c05c8104978b2f141ca4c638c52199a630c04b04da023262fc4b30949317605a80b912fd2df60178b7c977f02d40928157020a2efc06e4c5b82d62e0606180e281bf05445c080de851305b4162826d05e50a061448077050117965ad85e498b3201424087fa98af02f408a4c55851a171c14b4c53874e0ec22e9c5d316b62e525a7c201169d31461a483ec989f04441f74c4d8cb2143a625c6510a1d30e61fc8c3898930e9c1f64c4785a614aa622cba105f506460c881850119310e06a83b08b7716ec1114c418402129261fc52709a6143a15cc28f057130f60d3820a892f0114021849698772e6c2874c39808200fc61bc17b025918665d986190ca6143a24bc43b092d30d602380a50119063e0c782d9011a011c0a342e985660ba25f7c169015a2fba5a3c02f077619745a380e0986710fc2514c3184a60bdc5cb85dd05c930be5f4803a985b01242058409011a004c08b4b1587d22c52601c051180605fa615c15d0546036a614c0bd02c604cc08a4c27822a046406583ec984b02bc1414c2388860072235c3d5082511a6234846b09e12c7e021825905662c7a610c26706063072186c30d0a55307e16d8248983b02bc1434c138156304a60dc07505e53066184852a982f12cc2544c1582e2099c18182f297bb2f7401d4c13860e0a1a608c17505e5303e1818267050d3036133817517e12cde0ba8b36981710fc2544c098176038a603c17f180b014c601c55f0b3530061c38324966f09d459b4bff8af215825fec57701a12fee5e2839297f30e1c5a44bf38ac2014a337c01f012219ba5eec5550abe014a5ecc29717a716fc2f182f89797117c192423f81ba169c0eb400f81ba2d14007423d847e08f42954bc981ba15ec2ba4bb5877603825b8c56916e12e165c282f2975300540e14b8d85620bca2dec5430b792e1613a8534848b022c1794241848a14a41204b83814a08f40a0806096cb12cc2954b51967e1132271c60f09c52d0e2d981f88ea312d4123466f80a22ea40fc466d8a4e17ac17d406f82be01ba335c03f0ea10c8601c83208cd30db45c241f7808607da332c0451791101e1bb84068cc709745ee465f80662e3232ec36f1705195623a8b508c9b00e45f9464982a22f2a321c36717a5190601f8bd88c7f147c5b24333866a0cca31ec035168500ee016803a892f146c24b43e58a3a0f921f0c51d07c10f7628e83dc889713d4225444d89ea1132082c0410209015601f805480af00fc02b41f9808607e2083c041020d04260208108863700cc18d4051807e01421a0c04506810c660198318863b00cc18e41d78062075a070c02f01c1037601780dc81bf)) (q (ReplayFast.packedGroup 6 0x37c49b82bd057623c4497825719091bd61ac852b06b61bd237fc039006a22e445983b711451bd60d18083183a00540e386ff164e020c04080150482083c17986f509151bfe06a82dc8df7085410c890c8deb130c29b46cd91d21c3a362c2150cd51ae6041807305051a6e1e7869981e21c8a305c2a315f50eae1d58335066e2c1a1d5cb0106722c0a0d1c0f1034600e446583ab14120cdc50789fd066a282c28a86990e4e00dc4f6870d0c161c7234cc1a30072232c1d58a09066a0f3c505460b89f6142c328864f0c62182c64781e308950eae01c81a3141a00d434c8cc28347068c1d58cc306561a6c27f89e88d3700dc0f189ee8757068c197832b07561a6c1e78a148d3700d434cc427085603e21d5c037006a00ac50d8a1713e2275c21689e306b20d3434c89db19ca0eac1f646998172054404c834d06b628444cb836d039f048c0e74691806e230c041807304ba09444648bbd11890ef64688327119d068e4698035117e231c07881a3118203d44688327076e233c215870c834700d40bb80f9079e068a1dcc50708e5068e1e08035117e054444580371186234c44480f1010a020401c802b0e0619dc38684130e4e0c5c1dc83bd062a0e9c38f85071986233c19480a10a16194431882a109e211cc14585330c8e23240d1825d05462dca150c437087e1c7439084ad088d03c60428073082a0e4407882a10c1b0e7c46744e38bea17cc5a2856d000a0372150c4150e060a841c880f1010a01cc271839f1291138e07980f1010a01cc1c8839f12d903c6271860d01e603c233ec5fb0b451836306832f072202140398037002a0e7c56681c703c62a9a306c70305420e44042807300720e7c58044e387220214039873109c60cc42b3c39f1431138e1c8808500e600e41cf8a0881e30e44042807301e20e7c4ff40f18ace03c41c8808500e6138c38182a08acf00d41d780fc89c70e7c57b44bd95ba33121c8c39108e200e44a2841d806e2ae40f184ff15350e462388039006a10741c889d309c629021c8c703072211c40ea841d0c1a03d419b8335071e0e340428081007219f450689e108260f5425e8699001a000405c89d907d6281c19f86010ace1a44029898e8d3300e44f08151006e27b401581cf131e1a4601b803913da00540f181e513ce27d411ac2350389073e01f801f00a615842ae8b7f0ad2073c06d44bd8072047c0bd8691131e048c4ec83eb097a0d82348c07300c20d7c5a586fa8cfb0e4423881d5083a183407a80810072004c01080b509c629fc0a883ab0cf2272433e811f0242299c1aa83ed022d19f601b80391596008404180d10af216740be81e303ca0bd45528ba715d119e60938cce89c707543818471083a183407a8337066a0e3404280810826138c29483a700e619e433e835500c20b4c66a467d80720d841f583490cfa1a3e3478a4b024a26aa347c1270242269a33ec6990d1e1a44288843b095a32b233cc52905aa33541f583550285183619a808501022acc25fcc530825107607781d5066e0cd4238838f07221c0c01c8037006a00ac0798a3f159229f420e860d097e19d406f8afd05fe035437a817b0d0918360ea8335066e1c0c271c4bd0a5512fe01c803701e62b2444e889b019e12fc30686510a221b3427182990b8e149c06a86990e5e05ec25886ff05ae1aba271c4e109ae0efa25fc0cf0b7e17b425f81e3053912fe06a867d0d8a05ec25886b905ae1a6a25ec4ab0e6a1cec394843b195a144221ec34909450e9611c827e81bf0a8c12e80de83ab1c0c0ea82a187920f0c38841d588e200e44b08679111a00dc491888f006a238c1c78391010a0204015895f01e603d44658903016a05444bc841307aa25642a2856d177615cc15082a30bf6177c4a9853312ca12f425f843d03aa138c1d28541067e00944ad83551165256601b803912b2248a4bcc039006a238c0a880b5006e248c5be895984be09744b2853312a511c623887318e06123a238c329064e0cac1c7839112f2253c4ba8bd901e6235405a8329006e0cac4958bd9064e25d433c803901ea1c3c584831702a21cc44bd850708e20974299895892f700dc495802b0a8a15cc15185df12b212fc299897a99d30c4419f4ce782ae3212672c0810026045c65c85cc99ab020400983f306c204f408a4977806e249c015897719aa097c2b84ce38ca233862df829699bf06fc5c948a5914a229c09288ec914b049c09088a499b70704258844e999f014c5ffcbff01a1333633a8b7c97b300e401a88eb0652238a584c03912160ca4481473589661cd2582c17701ed1c0e1e887028e7312c439c4979807225e4584833712c125e6195832912f12ace01c897306562c12381c703165e0ab40418073006e00540e38ab3124e24640f08ccc9567020c0398037002a071c5598a8b03d6333a559c08300e6078c0f28287152d1c0e3818a89855a2cba543c28d17b11c0e3818a89010601cc01c8015038e1c1c193833512260784143893894470edc5114a2f807200dc4918a1d950e07ac558470395122acc0428081007200dc381841f143a2ae45658cdb14e128760428081006e00d438083b7145228bc50e8cdb882603bc6294ab3807200dc193833512452a263968cdb002a071c042808300e60a1c1cf8037124a2a240f58ab299bb16f414b4cdb802a071c0418073050e) (ReplayFast.packedGroup 6 0x22cc0ae81571266254c47982150a6630b4353811f117919e601c895d010600ac00a84350a562ca449c80a3162e12cc63b835f0416256c459893306ca0094362460d879e101217fc039006a238c0a880b5006e248c04180810c1a05fc2ce859b16fe1624615895305fe0bcc15882bd166a23ca306c039024e22cc04080730072004c08f81210d5201822fcc127180d152600a823d03850cee20280df019e0cec2a483d30072258c242873a8a93152401a80f88677037c01a84050a92033c19d80f88acf024c33c433b88ea00e41c689450782145419d85f90cae144439d4549807200d4471842b085a25841da895e880b0214039839f007225744a2803511c610144af80f51206114e229841b0e45114e1c88722880b0ed41e183c70e061c9a1dec35d0a550c263118404839f306460e40f18432015206fc3bd061203cc07886f506e60ef418483fb010602040398037005615242b3860d02be0eec45f8453066228644f98359069a0d6c2168a131332279429580450122073c0f280df13ba27ec50282bd18320a145cc8c2688a70eec0af841506e600dc01588cf118623541a68453119a19742fa861f080922fe184888f0779228e4c2889b83ca2622306c083006a27541ac852b0c1a158c4e8460d806a22fc01b81e5139d159e2a486f5077a0c243068331111e159a446c1e513ed1a4660c8ad08acf021403985668c1b0214039860c8a9303c437a8373077a0c24195869108361522348c88d0d2200d445f815f00560e5c050854981ea23021cbc549072d223601f804511420d5446646f5877a0c2401c86f5111a282401c88cb066e283c447c515091d22361de80f306111bd61de830901e2330c079803906b214ac21686f513c1222e04080130b9a1ca616a81168deb00e4465803513a602640af803713da10541fd808100560d341ad8a07131e01141b7801f039e276437a8c27023e301a37ac0391196026401a89d3006e27b4041807300560ac416882d3057a0a1450189f5054630c20e7c099039d0ef61de8309010a01cc1d786f5179e277a37ac03516090ef61848039075e231c4fe832b13fd073e05c81ce861b07945724309861203c401a830d077a0cbc37a87291113079451a472981e219d41de46f5806e00d433a8a2c877b03c401c8037006a1bd456483bd14551bd6184830d007200d437a870f83ca28ca37ac0f1061200e437a83bd15cd1bd60f2830c8d9b2afc0f28ade861b03c401c8035061a257c33a88e6861b03c401c8035061a238c1dec3b50e1d0c361d9870e86130c24186832d810601cc60e835916960a0a186c039061a0cb4505833514110cb6197832b14290c3601c83bd11950c26078832d061a1a6c1848ad0861b14a41fd8085010601cc1cf8431061a3072196c32d0e3a1a6e01c86cd0d360cbc1958af68d372bc419a8aee8d3300e40d186550d320c9c4b8432d865a03c233ac3bb0e1d0cb61fd80ef08620cb456841a3865e068a196ccc306061a6c33a86f5064e0ab4247832c8deb00d4483896d11ce106c1dd870c8ceb0dcc01b803500560cac1978a83159a291457f8099077619d406f469b998600e434d83ab055a123a34dc3fb007200d4481895f18fe238c1da870c865b0cb419789708d3300e432a897483470cac1988b0c81e3020c0d186990d3603c437a832b065e1ca44448af7165210d2444c32f006a0d64295888901fa020c2b147298d3603c437a832f006e00543948ab5038e078c54b47298d3603c437a832f006e005439481c703d62a2a444c42b01de2be23b0c4b103820a7439aca57089d1ca60f280f08e3b0d6429546f583461a6434d80f100721c7439483350dea2bba394c0390dea2bc238ec69903461a6c38e842b006a03f40788015038e0d64394872f84ee079451747298a5600e401b872f06121ca2397c039006e2b44394cab10e43078c548471d80722bcc07784308dff332c58540f18d361a640d180f10d9a1bd607784348d9b00e44a2894b064e2522078c6990d361b3401a842b01e203f2354c8f30ce30b4c08a456386123072078c4ff01e21a6434d86cd069a0d6c1ac86710ac6020c03986f5050e00e435446f58d321a6c366834d06b60d64338852b0856020c04080730dfe0b5461686f48dff0d6c0d1808106b21a6434d86cd0a56315c338834d08561bd237dc5030a2d1bd601b8c8100561bec37a8927120e25a445c891911ee0944022836d0ec11bee01c80371246078448946f5806e00d419688eb1256242c4b588f9076e09440a8804506da32122b1c42b19561bd42b180151696070a37ac0390a560c24354c94112720cb449f467186b20d6c1a6869903461a6c366842b01e2020401c8037006a00540e386a91956158c29582ff0612315c49b8939123e24fc47f88df127622bc47883b706da024c331456385ea09dc2b182d70495158e37a8c81010600e401a802b002a082433886fb0dfe158c48988db11f624540a8871d06da2dba2b1c037006a009c02a85630b3e078447e88dd0e3b05440c046ff806e0944127891c8df700dc45481e111551bd604180150422082437d88a9042622b2354c015038e0d641ad834d0d321a6c366842b010600e401a8c1d0a561bd4169871d0d521c3c37f82191226236c1db89188e3b00e401b8035005624e448f893f11fe237c49d88af02a20edc022836d0126))) (q (q (ReplayFast.packedGroup 6 0xd400a827f11c202d407d894906ce0a840af83bb054e24d407b8025005222c411a891081ef09fc06f803511c202d407d869b129201441b382a102be0eec1538935058215f42bb80f7006a238405a80371242020403980d1023e0f3c0cc830712860a8c36a42a7806a238401b892104a2028c66642a181ee09fc02880fb12920ca434d83c1129a10a423886d90e061c9c4a6803511c200dc490803905460a9c4a1850b0ca214cc298863112a2115438f82a108e50b0607b827f00a203ec4a483290d360f0406f803511c202d401b8921007230ac4a18053129a10a423887030e4e14cc298895108aa1c7c23982a10c6a1b6432b82a70a15074e012803f016a05440a080930ac215745bf85410ad2074c06d427f80a20cac01b827f153a2af213fc32d09fe12f207dc0f7010a01cc5e780df019e00d407d405382be0eec06e40518072014c20e8050826f19cc2a2405380a601440c084ff026d06061878ad080a7014406f803900a629e40c08a7704fe08ee35c823b0d2109fe01c80211356024413f8bf304fe00e401a8a1f016a00841ae427f807226ac01a8a1f016a00dc5388083010201cc009811f0d1e0454158830d14f6057412e82a31856160c0f185dd14d20b9417a827f042208941608a74861b004c04081150562020c0398039060631f453a8bc1058300dc01c8a710342095c0488bb10b661594320418180a2014c01b803903ca29c2029c051007200dc01a805303020b0418681510e1e28aa186c051007200dc186805101be02640108039006e00d41b0817f0b3a15e41d281e5071e28aa1d2c039006a28cc1c7c0b501a10b0616080f686c310541c742c181be01440c082c1066e0cd41d280b5198e0d821d2c039006a28fc4478a4286c30264010815102fa16741aec57901a10b060c0805300a2037c01c8037006a2bbc5638a3d016a2b4417a83030c162eb20c0c05300a2037c01c8037023e049c0c08ac7138a0d745d182c086bb00e401b830d861a2b1a0c0c0df023e014419b8335024e00e40c089bd1396223c4e34181830201cc2ba41818302014c17fc3cf0869073e27d83bf0c1e31320c0c05300a2037c0108181009e049c17f8361071e00dc01c8ac706ba07945d4823315c9060602980f7039e037c06780390302050c34789c5071e1a2a0c0c52900a2152409b8c1903010d7601c8037158e0b060f18aa0839f014401c803706ba073c4d982c103ca26da160c037007226cc294808300e6306413f81e3046626ba07bc0df019e00d407b41cf81be049c1ae82ff0a52014401080810072004c1b0838f074a045416982c10cf6073c56c43a5806e00e4563808300e60b6c16c81e504fe2b921b0c1510132020c0398c030d16084416c827f175204da17fc0df007200d451c8a3d133a0e3c17f435d810201cc009813d0ce2018217fc529010600e401a8015024e1a2c16a82db04121a8c51881cf842a085c0e7405380a6054401a803902aa290406f80cf1986109c07c4053810a01cc029839e839f00e45d482ff152106060418073074904de39780390e4228ba029c18106b61c7402880df013200842cd855f026e014c0e742ff810601cc60c827e839f14a401c8083006e26f44d981e5039e26da09bc083010201cc01c80370026047c093868f136604540f282d105a604da0c0c41500a2037c04c8083010201cc01c801302fe060408f812705ea0d6c34781150e3a0b4c15e89c105ee04de13f89b680a300e406f808300e600d44a288e3016a04dc028890302a203745bf859d06c218344ae82ff0126027c4598939077a0d7460c83a485ff105401c803511c605440bf82ff024e0ef4459460d882a00e401a88e302a202d406e8b7f0b3a01cc050817f05fe047c09388b30aeb2c5c0304361807200d447180df128a04dc028890302a202d406e8b7f0b3a330c4ae80a1071e05fc08f812706c222ca1c7c41b07210d8601c807300c208441c7836112650e3e0508039006a238c0a880b501ba2dfc2ce857d170e00dc49180810026010c12b81a116fa2ec41c782b102fe045409088f286c301cc03080370072248c1b08227122610160f089388283049c0a0436180e608b4030433b804a0506049805280a300e402880f512bd014601c80350782033c040801306160144459814111e6045c09a80f8828300e4067830b00a222cc039814100c212dc342870b0206311c3734141807200d402888b30782033c07c835f028214aa028c039006a238c05a805111e6055c5e486a680a3009401c803511c602d401b89230106020400981170b9a047c06885750af215ec2b08c2b01ba254c0318151058a0144481893304220854644893886170f04629413781be00e401a88e3016a00dc4918945010201cc0098405067618344af83b512c210d433c8529026e254c615857d0aee0c2c35488f3111604541f582d319760d82354c039006a238c05a8037124630ac2be857706162e1c12e80730d4e22cc5c180610462244c1088933033a07da353c025024a0342185c039006a238c05a811f0282034401288b2826f0c2c01c8083010204dc47982f30a5200e401a88e3016a01cc15882d3197622cc0128125020a03442bc858a826f02040098137057a045233cc435006e00e4491803511c6033c041808100e600542958b291272094458b84b318ee0d7c33c820b12b6) (ReplayFast.packedGroup 6 0x19a62568c691951189613b86248ccb12c42f6465f967e32a20c5c18b0295197625786668caf0a343238c4a854f0bac153465589ce14e2320c1c10af315e4589463798aa18da31cc1c1051a338c287462780b606240a3462582ee0bf2311c5030a69183e0e0860d851a0a5a305cc550a4d17e60bd866c8bbb13dc61d42a7854e14e22ddc28d07462c822cdc2c702da045a2bcc28d19c515de43483c510b515d621086270a15159e61484308acb0b84229456180521c222a4c0290e090e9627d83a48a770b7c15445318306023227fc475195112fe0b580c3022d08e61758238897b05ec09841d38a2a24020d1c1a303a5125e17e8ba10a1911de5b0862488e32d242394453988a2c4a211c0290d7910765ae829c847314ec29c85070471101e2818538880305ec42343e982c606621dfc4ad0ec50ef6256887487572e6c28843a5878a30ea1c8c7fb095a20021c7c159163d060604e8180805711dc0154361813a2f821aec15f168d0ba612c82e881e302743344027804e03c21a9c15b196d0cfe2568ca88677099c63d41f784b207da199c36d0cc90cb60b084068653096c32f4313806619720eac16f03a905060128140861b12b461741c582de0712184c16f16290c1624e8b5885cb09ac58e42a185421b22160c11107e10ae6020804305710ab61c5826f01190a9e27482c685431cac255803f008612dc25987370d56125c0e085bb0c7109fe13281de8477302407f4239870a09bc24f84d0845f068465941a383461952115c2cd044a2d520e9c1a312e20ccc4ba41a383460eaa0e2c0cb07d1060619a8b74826f089409ac1a7038903ee27880f78882007206fc45f18dd03460e2822b045e14aa051c16d1701021650e81e50e41020623081de80a301443a081bf0e8501460dd81bd0e9d00ae27c8439195a1432014c0290056014401a803701020cbc516832b148a0cb44444081806a00dc47388dd064e239419688df09fe078446d4029806a00ac0148051079e020404280f511b102160428073073e0cac01a80f5144102061e78035005600a4028808106560cc4661888f148d02060158035079e330c22988e4805703441e7805101be00a406880f7014600ac3918675072100ae07a83cf026e074c07d8967120a22dc1af802b013e0202015c0b500560206348893c80570544188836d008a0214040802b04a2060409a83bb0bf608e44b740fb81ea0f3c09b81d3016a0214040802b06b622d4453804506da0c4407d8151115e027c1288181026a0eec2fd88bb047311ac19f41d3806e24941ad88aa826f02d401b8025026e159c47e4137810a01cc0158137073e241209bc025007e02d40a88093026e05020cbc42708d5028e01483530d22028a09bc5610abe2dfc09a80dd00da0c4c0e940a386aa03441a680f7005203d4051803f116e229c1b083cf0ced028e1aa80d1069a03dc01480f500a2037c0678081002604dc48288ff114e0d9c051819702be055c48488ed07d6222c0a58116832f009401b88fd04a200ac335821909fe23ea09bc35501a20d3407b802901ea037c05a8051010200dc015801302a2065c45b88ab115e0d9c050836104a2060409b83bb02fe22ec08f88a503ab0fac08b419782a203dc06f80b500a200dc0158025024e024c19d85f90abe0d8409a892504a224f20c0c151013e2df209ac57d026a2eea09bc59d0b322dfc2b48135862a037207dc0f50d7212dc041808100e6004c60c852b050a0b6c11c82d3022a229434940f781ee03441e78cc281ef0144068802909fe0cc41958037111e2aaa068c0df00a2033c01b80f7065e0cac06880fb159a065c5688cd081f7037c067803501f2037c06780d1032e10ac20a805101ee02d407d805106560cbc041803715a6079437f40fb82be0dcc1dd805306121612068c0df01ee014401080b50052033c0408073006a03ec09a83bb00a615f438880f90aee0ab40cc811f01a104d602887031986123c34c40fb810a01cc1cf805101ee0cac19780df019e021404080fb077612fc58540fb81be03dc02883310656008419780b5019e00d4386851101f219640bb86290846109402983f917fa15f207bc0f71992014207bc0df019e00d407c802900a2037c07d896d06ce0a8409a81370302057407b8956830302d40158545007e011445c835512d104de04180a304fd03de09a805101f625b407b8367010602040398673031a06042178c2d127e14cc47b8157026d04d602880fb12da03dc1b38037124e020c04080730546255c2178533026a30b447b80410302055c09b893e830306040144137814625da09ac18d01ef00a402880fb0542037c05a896d06ce04dc0428083010201cc0158199023e04d407b895704760bcc15881d50ade2df42c083bb11d20414599811111ed075601480fb12da0a9c0af80d903aa1c32153c02900a203ec34c896d01be02d41b38137047602040398199026a0a84015854502be1cc2150c037124e020c128827f965224fa11dc097014622e411d893e81ef00dc07b8926826b00fc02088b9026a23da09bc037124e00ac1878305127e255c12880a30546057409b40fb80a2037c042807301f60e7a11ac2fd084a18a42f440fb816a02040098415085625cc0af83730776014c2c2818d0c461a1420083d5022e23dc09283d911720d444b440f785461b7a014c05101be)) (q (ReplayFast.packedGroup 6 0x15e2088c65f028a044428d804f09fe218c111c4f30749051616a83a709b9044640f804f828e013c1458111028a1fd443c87b11042070414b85c70cb613f4286847f10a1051602784ef028a0b0c3058223087612b408884f5061a1df43d284d70f390c3622688228587013c088860b04460a2c3e384fd0fd610ec28d84f50a1e194432383a30fc9088e0a3887b0223013c2778111028b0f046214111828a013c161822302220c341fa881b0c821ea2186c04f028a0b0c11181110516197c27a86ff0b8e0a5c0e088890c71044614584ef05aa04441f9830d019e1b8c27d84fd1029088e1618145028e1ef442d860b0e0a21c41fa82228587051402787750962051c40187c909de13d42de87230fda0fd449641458c160b0c21d84ad0a36051427083f50a4618cc1e283c90f1d148e27a8692828b182c16182d5028a1ae429141458ee21dbc1e281448a47182c16181470a461cdc2bb42c3828e21ac21d84ad0a3613d430c87830f46140416185bb0f590b0e0a386b10d5e0b0a30cc14710d610ec256851b009e0a5414984f5038219d432283f50c161c6c38c801c8c17013c27785bd85aa137608883f301aa0c361aa8148809f013c186887689b71a8c22444d78746146c32b83c70f250c3621d851b114e16f4027c30d009e135c1e284db09ba0fd428e879f0962182c40a430d809e135c1e483c509b613741fa851d0f1e12b427a81c10c8a18ac18644d78c32136c26e84d7009d18e635e877e89af0fd428e84d70f3e197c35444d789ea12c426b461989b6137402784ad07ea18cc25686188c67147435486bd0ef5186627a84d689b7136c0a3873689b7137402784f50c321dd425883f50a3a136a30cc4dd0aee013a0a2c3f50ede1da41fe8b130c3219640808629028a10822bbc4ad07ea14743a545238e5e1f12226c1c1051a0a5c2e186350899137626e804f114e1b64270c6330a461eac45281c10aee10ec32e84e119ae0c322bbc8a5103615dc31c465d89ea217c40e4633914a18cc444879b078a1772319c7c5078a15dc408851b0c15137645387ee844713d40e086450c562d6c14b84df0899013e111814710d61374080804e89bb0fd428e83d510b613d426e865d03821e8c1d1863289bb216c26e843b0cce219232ec3f50a3a0f5442d84f50c8a19ac32e404f828e088c43583f50a3a216c27a82d5059a07cc027843b103207043c187e10f45013e42d87bd009e20b240cc86b07ea14740a3885b09ea19145ad88190c1a1e0a40cc4f50c8a2d6c40c4223844604444454223828e088c43948a78222088a30cc3c50c31229627d84fd1021222e0a3887290d7051c402485b896212b43de481f828e220a3e2c4b109ea1f1426bc1c109ad1f16391892d0f892066402860f105d195e27e86568ccf1c1427a86330876216c43846338c8a199c319861b1766207a3a5c4f50e95197641687831032197440f45bd8b7a1eca161c1110e16088a0a3c2c310ea0b0c0a3887690bf0a3466e41478586051c3d9843b0a3616f627a882310d61fdc42f81c1051a0e8c28085bd0c1918be2a1862f19451f66203840f08251c0e1c38622809f0704146804e8c670a3428086328d730fd43f7465f8d7212bc25687b68c6f03541e883b089ff0fd44364411837e222a1a2c51b0cbd0b0e65c84ab028e0b0c27b87d9068a1edc413886d07ea0d5e29385c70d890d160df87d9068a0fd4437881d0c6e13fa1a2c4f70a4e19142e3862b0c1a0c3441542c389561c8c3f788010ff60fd427a86450c5613fa0a3ccb905aa04441a2822309de0b0c1f98c4f059601341ab83fb08220bbc0a3870303120232445c60d14ae328a444c51d0a361ea2434ccd719451f6628e851b10dd0b0e14982c30fb1216e5918bb28cbb2ecc30d865c881f2d8c1c5840684470d1416a873b0d160b34164801504da0bc41114345881e0d141f848498706104a3f8c111194113fe1e884ff0df51fa61e886fa8fc707043d547e1851a0e8c5ed47d996c609bc105465d8a36197230cc4fb0c311f0e28385368f77178c5d743df96c20f7a3a7c3fb0e9b0b7c203474b925a1f2a26dc92d0f91135e37f85c7052e136c26b8c3a8e870b5416482cb0e1e0a4c3864741808e0134038807f19311c7e38582c68e1b1c7c386473b8092006434547378e6e0f241e187e88e6f1f84398c3c50fb11cbe3f883c50fc51c9e1c183850c451c8e28e851b0fd91c8627e84fb0f851c7e041820a875713cc1d5471185920b2c025870a8e1f012402582ca8e1b0b54385801d021a1a2a383c0290e0d1c2e149829500391c26024804702911c1628e851b10e11bfe32d8c3e8deb098c10546e784de14da36fc2eb0a711b6643784af0f551b5644384af0f7d189e0dd829685370e245a442238c4e0232027c4f70c8a192c5ad85ad0536088c0278a4c8d8b06ec30646bd89fa177234cc5e305f904c60bd869902610a9e10c829c84730b4411c82a68d7321fc25887ba8d5313ec2ee46a79636194426f8ce08d47135c66b469b819e0f44629469989ee164c2cb8b5b0a4e136c14c469383822d42305c1c10c151a3e22084f08d170b34164826d04151a16342874d07ee1faa342c3f507f21d2a33dc4f3187519e61e48848892f05ec24b467789da0b1a33ac62b089919ce58c850a8ce31e4c1e3879c8c1713dc305466b96b618322ddc3f50b75) (q (ReplayFast.packedGroup 6 0x53403a8087005a2dac35481df1316260c4c3846708c207ac4c7899b13120dd43f585570e120cac4c988038ac62c5c14147f58082148229fc53f11411da611282828a7f2f1c0f681a5130506b61a6899081af06b44c38043034a260c4be87f504e20eec4cb817503361144401853f0ed2264406b8993015e07ac4c4476980f206b40d784410d1e317c3b4453f930625f41dd89970336006400a808d06fa0e0c4c989911142035e188803300462f4407885f101ae14fa401c1a5130620346378803131d1fd60d68987034a260c00c801504b6266c3fa8b37132e0eec4c7846d18dd1fd612d899b049e262440687f4903705c407140db876e036c4ca815101ea2602002c00501b509ae228826b130e09944c48273133600bc1268bd7191920661598108847f057401782a3000e15b45c585a50016075a003c005000e08fa40ac24d04ca099c4c2898d03420a8c408c1d70b4e32d2406c8a108c207b44cc480387761ff629989968feb02bc4c987fd0fea200c4c747f5815626044508151008600b40578993011e0cac15383bb0e12265c2a985570ad21fac12d87f51319200e03c83248ffb0d941b387f993221a9c4c747f58a66266a3f9c22505011fb60a982530ad11fae02182590ad91ed61b3836506d20dac4c78991132e266c02686a70af21ed44c447e1835a069416984b704911f4e181898a8f93038c4be47c7865622823e2c987051225fa3dec1e511411ed6236845f130a079c4cc47b192fa11744c540ed81da2284197899488bb03a44c0814f18b625fa22bc45d08ad1ebe20f841714d91eb60488bb68eeb027419a8774846b0fe411a47ab96fa138c006c00d06310e6e0c38430828f051c1cd47a9819204523d1c9a10f451e965898b5f05691e762558c0b192117e625a8c0a89db12dc59244e989d213b4237421787f217e2109c04700961e7410b88a9042622ba10bc215042e243a317c12302fd0c4e0ab80b9077618bc18942d18096012416847a38f461cfa168c2d105951e8e23a87e88f3f0c4c5f383528f3b22b44868219125d1d0e283843f0e851e6e1438240882312b4208468f8a0e1a3a3c1c47f09f619ca3bfc3f30d5e0fb2339c673067d1cd624087348efb0d1c251477987d62cca2a7c4fd0a9e18323bacbfb00751dce3f981bd0ee51dc60df81bb0f5d137e26f82968c7f06fc31f474d97d219722d5c4b10e990d16256834483e316ac0f8476f887e130c252476987ce0d2a3a6c1c109b51d2e39b84728e87130c237473b922e0cbc550473784e206c239ac1bf09b515e61c585788e5f130c31142c186920b022a8c2b505c21542391c3cd0a2d1c3638c870c8e3706ec0de87fc8e3311f4240887c8e1b220c23c88848907120c44146cb8d960232384c02300751c1605c80dc8e0306a40e346ff8172041a263c4c7040a1292373c1b30411189e0b682c5184d142e1e384fb090a142c5b486268dc706cc5ab46d981fa05cc11d46d388b613c2366c3b707951af600f803a8d7313f427d880c8d6305cc65842b785220ada357c16f02291ab6021804113451aa60d6826b0b191a9e1c083248d470ddc260469f86920fca34cc40907dd1a4e13981de89b71a4c26a84da8d271a9c286465789ee195a345c3f90d5919d606783b08cd70a441fc8c3705c216445c482b68ccf0fec3a682fa8ccb0f645294661896e0a0232ec36d06220c6232cc0b7029e041a106c20d041206d4251464981860752323c15f176918e60df844e8c6710fc174462f8bea2d1406e462b82062eca11cc4e704720fb22f1c28f056d150e28f828f0a850aa614882e105510ba625a8c40812b05641744027812a009a1ebc51d07ad151602289a48a4300bc2a2406f805e01ba271c02f09c50d860a884e0854f0d841958b450c92003400088d6843f0a9c10ec521043a087c34c42a78bda19142f18b5b054e0bf230cc4f50cc9182e27a8c928b7b140c29a8275080d05160568b90822f14dc13781450596032408b45bb879e0ec22bcc26918e515de0bd83f90841158625282e508e5152e1ec8ce88a93139c27480cc8a630b8426b452381aa1c220a1c0d5031a0f3c2188143038a0ec2280c21305f113fe13182690949070e00d81c289c302d406e43a5874a1de226ec49503f1135e2a58296889b1b344a544238776339a1efc021007507c60dd81f0874b1f4c0fa88028737253c57081e515850b0e0a5814903061732101c0bf018213c20c4c1890a61051e0a38aaf03d224d20c8c1a1071d051e0f381ef124100a601483c1009e0b54295818d0585044639a8296805300a427783a5188500a60a383a5032200a40884147874a108c088c2d50e76013c0a3820305de0442014c0290da6190434f4191874a013c16a852b0322080c27783b106b21d0c09984348407013c16a873b028e0b1c1cd82030e190e6e1cd811083230e940c884ef1885064617882ef009e0b5429584ab0e76044400a868b058604cc1d883a109ce15840c8851685870d6421a419188ea108c01485490da61c0434f851b05850446088842f086a102c0c843a5879e013a1cdc01504150c363df81c110090b0e28082c285930f7c33042c3887613d40e0828d0c5d051e16a82f102160b220a2c2ef0dce0b1a088c39d07360232027c04f10ea013c0a38111110205141e28860828b051c027811111021ed441287f90376) (ReplayFast.packedGroup 6 0x26120accb49070e265c018897d06c6057c1bd899302c602cc03483811322011429040c78b4e08ba062c26503b1019e29f89908063019c018899b04d22624139806b8f7a2612018c06b00ce030c4bf8041018e03140348159131209944c2815b02f222840f489990062118c4c74031930a00c41ba8bbb0132151c4c0417982b6019c0ac898904ca261401880c312fe01ac020806904162eec4c588a1013220b20adc0c312fe019c0ac898904ce26341318987056609944c281a100d6022c03480b3170e16240fd8109092212541ea834b132105663de89851142006c06280c703de26640ee84650da501ae033808b018625fc0098017029e05644c0898d067609c445188a080cf01ac0ec8985018e0314432899900ce0c844c74067802e004c044806b011a023c033898d03b2261401880c312fe010403480b302b6266c22a87bd06ea262419d80af114226044c9814f131615bc5cb80f1182a16043108991056204241ea84c109220d2a0adc0c3018a031c03580170026022404681d9130a21944cc84570386023c033898d006225fc02080690a5e13c4299899702b615cc300854b1322126c15d410786222f8a04acc21131501ae03c8067131a07644c287bd13121f4c143406783b2261401880c312fe010406280690166006c16f815900ce03b40bc858100d60d8c1c4838b070a15cc4c78997132218041ec835306220acc083834280d7019c0ec8985018e0314035845710d501ae0bc858100ce03b4061897f02b20b7c0ec8985018e0314059801b0386089404a899104fa01ac2d4898707aa206204ac067044a03b4061897f008201a40ac81d9130a00c406280c703862e5c2d981790bb6160416f80b30036224c0c8806b130e14b40d082b3012a07dc278838f02120a9414f8437095e0f5a0c8c031092214b4278849d0321089603380ed018625fc020806902b207644c28031018a031c0e185730c0205e42c082df0166006c4cb832d13220f641a982b3130e01ac248834306220892196c97f04fa0aee1f7834a84fb00c4248849f032306444c341c38386265c1b9822598de263a0e1cc6f131e070c1b6899082f3019c07680c312fe05640ec89850062010406380c500d215bc0bc836706ca263c4c884690d4d05e606280c700ce030c4bf8159008201a40ec8985006203b42b78017002602240bc899713262fc42ec41c389a2067624d852d09e105e61b9898f08d231ba076c013002e02240478163011a0dfc4c94067818625fc0ac82df03b2261406280690166004c00b801b0112266c076808f02c602344c9837b06fa0de44c78997132211541ec819d07662654033863b0bfe1a8c1998107892201ac4c3406782c6264c1be899706f226441ec80670b02187c083840302f203ac4c0419d990e203419640ed9336070c061897f008201a40ac81d9130a00c41058b970c4203b44cb819d08aa0c8c4c7419d80d21a8c248819c81db082c600898f131607644c284550062030c4bf804100d205642b685570be603b43fa88a084170dd41b887f88387141c105419d818625fc0ac82df03b2261401880c5003601ac4c381a1056606740fb82111142078c0e189828417266c061897f02b20b7c0ec89850062010406380c500d202cc00d84f1087e01ac4c381a1056606740fd84951322082c2b7858102120f542d4853c84170dac1ba8825132506760208069016616c45c38581177604241ba837107aa263c5a9899080d7083c65f820a80d3093400d858d0026005c4c2825d04a2095c4c68989130e2284034870b058a0aec035822b03c6260a035c98504ba263412f899b0ffa261412b898704be266c24f8991092209744c68069058a25fc158806d01660f641a9858f0c020d0c188829b131d01a64c282511312022400b824d00d209744c68013011a095c4c3801b16ae09f41794069930a097c4cd838513220e244c783110716265c12b898704a2262412e898d00d601a412680b300361324105820f044a0ac4162898312fe06741a9858b0a82008c450486b933221960f488a09023097c1dd8455102121861b5837506e2264c4c78991009a193219bc16300760cac19b898f1332217e233832290b700c44c380430aa615a44c58851931a05744be8153105b03a44c045d98f7a26222b1c0990075151e450898503c6262c4c18c75046e08ce119852a8a7f125426044dd84b61372173c45105ce09fc4c242e788a20d9c0b18033011211544cd838b04d213442998491131a00145f2808d130e01240d0838f12fd001612e803512fa05741518ad105ea0b9c2ec85db16fe00142b744e389c60c620a6c547045d02260a6898f01122d220b1c09d114105362b189930a7e2614018814d06ce058c4be817102d605cc0b2898d12fe265c4c0825d0082106c05085690c062f0c45047f58076000c18d41638ac6264c1b3853f130a05340b18981014220b41dd899702ea05bc4c6897f18ba097415187f4905b158c4c9816313020d9c0508663854e22820b1c56313260d9c29f898502c605a40b388a112fe265c4c6809d0776198a2b1c5631141209618f898e904307944c245638a7e261404381e503c626244c58983184a158c5b3481f8136228229fc8a100ea021c2c681a5130607ac4c482871142262c0f58989061e0c0c29f8980901b187c2fa453f8a7e26644508099131a))))) (q (q (q (ReplayFast.packedGroup 6 0xe244cd40e18972188a06dc4510062266c22a898f06f60c9206cc45104fd033645081e903da261430b898281970c1c4c040c59312260c041c2630ed10206141821109b901a608a897e806301a44508031131226644108077010101a6018898913320dfc044806b04e611840ed4067815a0dfc5e7403184d2262c0578802802722840098031131200dc4c2898b010601cc0f18983050608dc348401380ce0224009826917e1019e0038019009a1e8c4c8899906da263c22f8b40806300dc4104013914226240f289851142004c5b581eb1305004e1398820800f05644c7806712fe0324065800706c60dd41b9836d1336265c4c883eb033a0d2a003c0e1133603344c28007132e004c00b8031130215e42ec403181b603844cd8109000e265c06280d9006225f403480b302a22df2070c007132e036c06280d900ce25fc0ac898f006225f400980e113122fd44c980ed0cc62602076c0db000e265c070898901b200c44be80cd130a03140348159131e11540bc40e1819a01aa06dc0d9019a26140ac898f006225f403480e101b6266c22a823f032e2632070c08b01b203344c28007132e05644c7803112fa02cc0318163103e264c4c4815b04d2098c070899b130e160c22a814c81b703640668985006225f403480b304ea09bc4c6898702ba0a8c5f540d9819a2614003899702b2263c018897d01120edc4ca80d902c6207c06289931312022c213815b04d2098c209899b130e1154117867d01d903660ac898f006225f41db8995019a2614003899700ce25fc0598013002e06440a8815d01b226044c684290a662284063899b1322115418881c317de264c32185f5168a036c4c541c3885201dc0458b3305da043c1f44191819a26140ee898d0322065e13385d88323064408481c313350646018897d019a26140c8898b03ba2634033897f005e01a40448bbb170e07343de898906060a24179898705622ec410882808323065c0ec899b021206420eec03112fa03344c2806901660a8c0cb81d91336042429041d9806225f403480b30a42070e0ac898f019a261422a84b9000e265c033897f00860114399898713220e0c1f5834b09420ee20cbc0cd130a001c4cb806712fe05644c7808b0322010c0228987132209bc1f5834b1336128422a83b90e650646018819112f903360ec80cd04ca262440f803112fa09c44c6815d04d503b6033897f02b2263c1ea83eb06662642063c3830ef1031600980170112023c0b1808d06fa264a003c007130a03144c4881f006225f40af801b03ba09ac2c64007806225f400382a3032e2632003c7bd131205644c780ed13361154063803112fa057c1dd80690166082c0038b8a832f065c4c087bd131205644c7806712fe00c44be80690166262c1818289130e010c0e180991141070e0af83bb16f9065e3de898902b2263c076899b08aa065c063c159131e00c44be80b304c6099c4c3898d0546031c3234197806225f40cb81630416264c15180951319065e0ac898f01da266c22a87bd131200c44be83bb00d205e611f898d13160c0c5d540ed8f7a2624018897d02be05644c783bb00d202cc13480ed16fa0426033897f0036010c022898713220e1424f820f02260d2a033c067032e2622033c1091336019c4c2803112fa055c0208159131e01a40598013002e022413480ed03860234057899306ce108c2908179132d070e084899b006225f40ab804102b2263c017806906c60e141c5837f0ae626444cb89930bee0c441dd87c70631065e033806a8213019c4c2803112fa08940848989103e070c45082a303f62632084c225011605644c78067130a1154018897d02ae02cc044826304ce261c4c681a1102a0acc1518811076e0ca40e18997132a168c0b185891326065c084422582b2263c033898508aa00c44be80b30026005c0448225011e058c40f820b011a264c4c482a306fa0de44c6898b132e26441818b8d0f3d089603389850bb200c44be8067130a070c4c582a3131a05644c7837502ae01a4020802f0ae617dc5cb86211776162422a80b301120c0c17982b10982042424883d511420a1c60e807913260d2c5e88990838705640e1898e841705644c7803112fa02cc00980170112023c0b1808d13260df41bc899706ba2642033c067019b006c0ee406780362de4228898d019a266422d846100cd070e1ba803112fa01040ab8191816601a4290406782b2263c4cd8375006225f40ab8041005e01a4059801b018a262440f858d0d522eec5cb808b130e162431082b302120f5462f834b00cd03360188159020211d4066827303b103362a484e908de13ac066415991420564018897d0026005c0e18985054626340c8815f02a2265c4c083870676226a0c8c03112fa05640e1898513160a8c4c688a103220c8c228802f00d2004c00b808903f61ef44c4864d0606264c17981630a0e1c2c0f481e31332260c22c845f09e2266c065897f00822e5c31084c109220a04169822a83f7099c44d41c391420c8c00d8467173e26640f78988832322841b1832302b200c44be8017003602240c88077038626640f781e913122f7c4c241c388ce117c4c2899b054607941b5898d131202544c94191811216344c281e903ca26644c4845f10c2266a0bcc2a30a6626320adc03112fa004c00b8089181a02bc4c68bdf0546) (ReplayFast.packedGroup 6 0x56e29c843102b610ba13fc195016109f641f875d02f6214a0fcc1a104ae07e2139c2d304021d42039c073059d09ae02382410d41098e02582ac84bf0ed40e6425d815e0e7a12cc51d0a3e1f3a0b7c4f5068904660b7811884a70b842e4820e847f0a3c0df8530846f0fec2bb4235898630ca119c4f908fa1432117c167019908ae081863e8453011c12042258a3e0b84336420f85c20ada0ebc28f037e075a105c17b0d1507ee43d84010ecd07de2618c5e81a7034c00e4093829e024a0adc0ad02b5067e09b819e83db079464141e986da33a20eec441098d076e04886bc8243048432c41d9807e1ab208ec16b023903460d380d0822f0bbc08b41d7895a21a20e8c50508e101ae1f5806a8127024c31741cd82ae1c120e1c3010a5506b6137849f187905860b08570834b05ec11a419f809e12dc65c419d879a0ec20cbc3cd032332c460483b082f30fdc08182c882c712dc623415b86fe008a0acc1bb037a1fea0a6c043171d04de2598cb8823713f408ac4f3173904260df84f70c96149c31a85c70211044625881c10c6216fc084c4df089103c601a84eb0d3d03b6147811081c3118434940db8a0e102c266853481b3045408d816f07d9035e1388c10819b2e1429c40cb834215ac0fb40c780e201ec0cc40c58c8a136422340a7884211dc1ee4095896610f2040c1bf01020a72044c2c50389020e25a820105a60922040ca57089501ce39482c680db01341c18c7080d705bc4244069844216dc14b4039896a08042544037803a110c10380358692305a018c4b3096e013a011c27518f1004e053822718d9002e1a38007896630ca002c2af0a2a03e2000c001114200144c2825104ba095c0f18989131a261c4c1898b06061fca002c00100da00144c6825300462622002c00100da001a000c00500e6000400587b518cd002e0008031000a02c4005899100262cec4c7400b86e20dbc00540318002004c4c7800500f201dc04480af10c2264c4cd8031130a21945e589988063004c4c7836906d6265c4cd846d1801004e1b3837506e6264c005c99b0026265a000c00b00022614003c00712fa00140478077114216340ef8b6d130607ac0f68989133202bc0558467132626044c780d7054d0006005800712fa00140478079114200b40f28989131602bc0558303132626040a880370ad215b42a985f3006a000c000852103a2190c0184037808601043e24035800a023c03c88a100760cac018cb49131d002e003897d000a023c03c88a1005a26340ae8031131202bc4c98035130a0a8c0f1800b130500d60188989131a008e45086171306008c002800712fa02bc4c9815d011e00b435489870fd6155c19b4031914207ac0f28031130606944c24031800a01dc45081e50b1a261200ac429018d002e00a85690ada14842a985a50002002c01d81d7065611440704015808604dc4c34007800e02240714011884e2caa002c00500d6001445081eb130606940e34005931203344cc800500222614233827e802300544c98989000a00e4044803500220dac1b2899b132209a4026808c802300d44c58989000a00e40448031133609a45f6808d00220c0c168403193120364018898704ae00544c98163114200b401b80430ada16941178035000a00e4003808900d22644026808d04ce020c4c6406993120364018898704ae00544c98163114200b401b80430ae6177c29f4037931626246078850806b00c44c381a104ae22844c580151326058c4c48005005a022c1b1838707020e244cb8991133600d422e815f12f900d60218b970b660202018c8a103c6031200ac989011203344cc800506f600544c280310cc20a0445081e30466260a00ac26508ce076a002c005002a00c61ac80da802b056400281ad131e0334002803113360dd403480d911420c4400a8099130200d418d85f1170e0a1c14082630422261c0d084dc806b2284197839f085a265200ac045019a0014018899b04be263c1ba88a1005a025414382811316098c1088851130e2e5c24a81a116850016034898f01b202244c98005132200dc4c3804b17ca2f7c4c28015006a25f445080cb01e2097407640cb82a205740654037931e03644508993000a26440a68037130a095c08487b101e100de0348089006e0994365414d800a26444c78993029a05665d28984829b03644508bd10be22e1c0d0825701e22fb44c5899b10a213741338bc0800b263c4c983671142058c034802d000e02240268bdf130a001400a8987050e2fb44c582671336263442887eb0b4a0ca4041c2a30f9100560448ad117c900160348089009a2f7c4c2898f06ce058c06c88a1005a020c4cd8269011a005401a897d0212261c24f820f05d600144c6410986ce22840b1802d13160c0c4c6885105461fac2d2822e81070d9c450832b02c60364016825f03c6260c4c5830f060626044c681530106261c42d87eb0be61fd2076c7d3131901a6045828306c6022c450802d000e022410880ed0a520a1c1148237130e260c021819f03c626144c58b29060626040a5898d0132054c12c8b97173e16cc3f081f700d103b6045828701b730644c540cb8196263206cc0db17da266c06c898508aa263c228832281c30c944c740db819a03644c280db132611444cc848d01c2263c17387d3080d0386066899908a21234192838701c2)) (q (ReplayFast.packedGroup 6 0x2ae41958abc841309bc10442a7894a129c0268336854b0a9466c891903ca2a5a152cab5059e2a2a147c919154e0cac55141f5851e07940fa428f95aa0a9c571422b84562494193892284570cbc19a8ac68447249c564832b1599074e46d88ef12262454189891a8003008400f80008237242c0e98906809f013c415804f104e32bc08d40c58a1a194432986310189013e0278801044621fa0ffc4fd03fd088e27e82a503ff143432885bf07dd07d64a38951092a24c20e5c81b0c7a14e208dc2a50cd1013e027811b07e2218a08dc2a507c5013e27e82a50a1a19442df851b009e0a3c0e5865f023607d419680cf0de61fea0fac28f0396013c11581f483970a3c02781ff07361fec1e784fd054a143432785c10ca216fc28d828d0a9e1bcc11181b9019e0ec41d585dd1922124c0e587a510690eae27e850d0ca216fc37980cf065b329c1968762873703541cd42478ea60fdc3f7404f854a146c123865f051e0eac1478247009e07d2147c2a5051d091e152828f0ff60a940ff828f09fa143432d85eb0ca216fc28d85090a9e0abc123848f07560ef41df8497084307ac4a743ab90ea0eac3b142238de6088c32b440387e219e442e42e785ce050e16a814287e30f1c003439b831a2e62147c4fd0ce507fe15283e31089072e1b884ef073607fc0e5853b051d0fbe0df860c87d309ec3d043ab87f20eaa1f1c4fd0cd10f760df81bd0ed50f0602c808c87370dc40ff8cc0867713dc2a1426b809609aa14bc2d30675087e020829682f313dc10f41178a3e05e2062c4f50189029e1fa80a6810f021c08b4385813e1fb21c0c3c70f05063e28f818e86ef1c3c1ee435d85e20bbc1c2422f845e14e21acc3f7103905c60b981710a710cfe27c833e82c30ddc0b0433f89f613f4409432d87ee21b20fac87f104e1edc41a884503ea1e920e7c3a3039d0c1e6378c010a6906660278198841b083425340d386e2034a16bc44109d6034e06983b084fb133c266808c847f131465e8381186508e6206839a84570b541734223874219d2084c61507c5001e084872d0212001c42a822310b21d741fc83f710a6213c11c857f060e1e641e0880f0c821f7a111c855044600dc42c835d101d088e084835905ae12ac2954109800e08fc084875d07f20fdc429832d109d0426111823f0df611d4115803710aa1f7c1f78108847f001c3ae823f07f20fdc4298333109d08fe42c885504560a7c01b8caf07de0452115c83f000e088c115883110aa09f43ef823f101d08ae0038307106221543ae87df101e213c170822a82b7056c29a4307874e314c34c84090acd088e41f830710aa088c1f783cd000e13d41e08037067e09f41f48852844721541838037067e0f3c42c884b10a60fe411183ef8956311c1ac433f800e1d72183c3d107820a7c42a883110b2144432885bf19be1f7a161cb490e85098e13185368317314c1d883a90585001e003813781aa0b6429582d906be062a003c137000d0b9e06a818d079e0fbc0a5424b86921fc2123c60d0de606e4067824a800f001c1e886fb08ea13b43cc883110aa1f7c25881c101d90446281815b0c45001e14f814310aa001c42c8143074e03541d4811107e2100a088c3a70752050c06a824707e20442003c0d518860f0442c85110ca218c419f80370d72091c33d802b089e111c21b885307ea001c41c883b060e20f2003c1b90a22196c2f586510b9e1744125842105ce16ac3c780070f2d0b9e3e082e70ed9108640387850c821f32201c4030b5619c41e2878e88071cc43ee4111806e14441d58651080604443c983f50f21092e5cc86250495100e3ee83f50fb5100626183da87e30b6c02f82c2848f14944188859048e203a1a1c2db0685090e5fb82428287050c1e7818d07df0d6c21a4239881208e21f4c68b0e9e085a101c7070405098e383826282b71c1c0ad40d38e0e034a036c70700d903de38380f680471c1c01143dd8e0e1c7a0a2c70702890f5e383857883131c1c0c4439f8e0e1c2a1c7c7070e2103ee38380fa87131c1c63043858e0e2f321bec70718690de63838b36811b1c1c046401d8e0e00721b8c707162104de09b885486bb0a7c08d42e9866e0ba2003c7930f2a130c0038095067a2c3c3c8435989621e621a9c40918a104de0b181370051091e41f803716260b84328865b08a6174430c85eb04fa0ad43cc82f903e609dc123434b869208d21a2c43f0ac10d0e25b805f04910cee100867700710c9627f8bb886330c64162869e863312cc1a48533094d0b0662882c109d60c3e1a480350c4e0fc2183c43f09860252089c40909d613941f6849b064900de18783a7149e0c1c18c87070d3e044c01b432d8a060f3419643378e0e308a199c409079e31241a6842e865b1c1c2048c9702b60c92194c4c30c650c962048534863705ec44b43198a36215a187c51d109d08e611c86de860f147c41843038a9a1092180c48b0df50bb6492891703c224f2175c1e3144d0b9e17085010569092e16d805f096e092a031c06300750b4621f84c307710b3e0f589268593081c16642bb894612a413786e685672a3c28a8a968407080c1d685e0855b1dc43b942a7892a2b6a14fc29f054b12042428854853f120c42c40098f5600242714297807e01144d4428f85a60b1a144c27b0f7d0a0e1db83b515d1097660e808b04b9) (q (ReplayFast.packedGroup 6 0x9e0138006826b039451441178aae076a068c355136102b60c089b0811f00b44904027804e015603c8b48804f09bc04780af015202b455789b114de248401f801f005a0514562802703d600ec54281530312113402a8ab9022e03442af8aad069a093c55d836d177501560a28ac5015e2abc49080df03d9009e05489b1015e2abc04785550abe248400f802700aa2a141088215026a2ab20c4c339065e2b0c06f8ab8830f1eb40138211042a2a140d68aac82a705540a98ac10a662ada0c0c1db124105a61628aac828b02bc5578255124200b405489b1003e00fc0568a6f011e0c7c55c8375028a2afc19785630aa615a40a88a29015a01d411d4145863e2ae41ba80af155e0954490802d015226c401f80ad14de023c0a28bbb0abe045a0a2c0ad14de053c0a88a5318b628a208bc3af028227aa089c5030c46304429b410f8c060602081c38904c503b604c8b7081af05a415240cb8456088a063c82f018a209a04ac30d0e361ee203dc6c504f607c2025c07b00960e9c27584e702ce1f64179805184e2044a025c07b0096014203ec1c1108901461e883a709d6059c37d87d905be0bbc1338bab00fa13340a2818902c6001c0e4809500fe014414b82ad018e00dc167821709ea0702063c3c3010b0524431407f851e1cec19a8327122501f60b387d90772188c3548b6d169a09040fb819880f7012c27584e70e46061c0ca826701b609f404683b90f860bbc06b4073921e2a441978a96809701fc03d83a709ce012c0638b330a460b54066404b89ce00640e383f1079a1e74631807d165201ec0cb800700fe13bc5a4804b03ee11441d483a709d60e842c682e7054a0744039822f0562032c076808504260aac35040ed87660cbc109826a8197013402481e501960cbc49481e103a5032e56581e1154901ce00c81c700fa163403d804b00920fec1ff8533045601cc08180ed064e0cd4471893311e6254c10980ca81db00640e383f101da1a5a081c7a30da21adc37784110dd903b602480ed022e040c44a40ed8f461b0c38a810f01d90006000803a8557257c1da88e2852f0f743ea81bb0f150a0e07080d684eb21143b1817b10e907964dd89f9146e07945df8a6083ff01dc60d400d8af617bc1dd8373001a014a0f2caed050628dc1d98a3282d307fc0b481e503c20f6c1db88dc83cb244c1db88da82d302140f581e51445059e0b38169080d07fe0ff83b7144a0bac46f426788be09663818b4884970fa442040d796c6035c311424781162f5211fc26716c508a6193893c83ff0f6c54841c184f61eda0dec3e70825029e1fe80a6812b197c21f872f0986002c04a8412831709ec3bb4149837a2dea09bc7af1551045611f82c28227022c13a84708203012c114408381aa062a02bc02b01060e6c02b4083818a0a04284848f09020abc0e48ae108422a7a02bc4810056031408f8509055e020c10882db00be03540a48c5b091e28ec4df8a0118d602d45ff80568107142406282af0392020c24783c7037e2a7a041c1c9018a1424157804f096600ac27a85110ca216fc0418741091e226454f82ad0bda0fd4080810f8fc61fba041c083052d040625983a704960d2434f8c51021e0cdc04a852d057503c607a80f31731031609b802a81070fbc155403989660efc3be402b890200ac0ff80828057020c27e81150a1a194402784f5018a00ac01c8247192a1fba01cc4b10eee0b4c5b2402b89660d2411a803900561ffa01cc4b100721dda062c1150106013c3a984fd0a1a19442e887d70fa203c4202820e81071f2c08080c480bb12cc169820101060174023839f06ee0b1c1ae83bf068e129a080c1150b56013c2598c470f0103163e58115009e12cc080802b018a20a41a582b482030454405804f0a4a040440e8caf10121d5c08181150a1a194432785bf0ba2173c2f18319077a0d4a080c75702260d244118caf102e05ec1e281010ae9045608a847f000d04562bf811507c6070408a85ab000e0e043bd41c18e4219a408ac57f022a16ac0ff8780822b045440084b319560a5c390850d0ca218c412c8685038109661d383490efe006c1668446822b096408a865f0e6904562598cab022616ac1d582c1067e1434328864f0b7e0cec26d811500561d141fb87a686770c643c44259900209643bb42c18986141c11a8b3b068909662598cab0962044c12c8721048e045214bc4b10eed070627a85ed0c1609640e083aa80730d2401c829709d60b0218ccb951726033c222833b074216ea062c4f3018a13542698c9c82130fdc084416184c2058210ec52504390b0618c82c0884b12043db442394ae336a204c1bb151d0f2604283db12250f1e1e383c90e6100de01b8891113a0cac44f440582061fba1e3c7e5078e1f720b9c17301f107de21f81f687e3012c023807100fa1e6a1edc085080a248a144c289108d0efe26584c901190ef631588168757147428f878686b3221c256888286a720cc42182e110450cb627a8b50861f0f6c59c8536859b10dc19642b586b21d5a155c4b10f0103c610780f105690a4614882e10555044e204811306a60c3c32a41f38f1a12c4422410187f63122078c1f3020203c2163c2c702da0b32189c3130f7d0cb62598c170412128a053c3a3014d0c4e258888283eb07d464f426584ca06c2167c93f15d60cac573426f9242) (ReplayFast.packedGroup 6 0x1022004c2810512072404a82af151d000e0ef85070361000600189eb12420084006831f16922af41b18387158200040d68abe800300345a4829b0646002453780eb001a0e1c5608921063e2af404e8ac508a200b40008abb1452057c0078aaf04aa1512007cac5001a0e1c5608921013a1144016800914de000455d8045001e058455b400f8116304a006c00914de0034075800914de00340b2800319620ec2006ca291572000455d800313d624840108011001e003432e400f8022000c4f58921004228a405a800115762ae4188836d00660024537804504de0cbc55f8067158a004c560815f00a6003c2be8585033617ec2fb8341063a124464f84bb16fa026c0488aaf1362089c37a401380122cb45374011924228a455c800914de0eec5608011165a09ba008c00313d600840008abb15720db40088abd013a2f1401d401195720024537800115760ffc1ea835b03d226c408b85fc801b17d42fb8b450ab6018c2704009811e00440048abd083602840008abb06de055402283970026005414d8ac504aa00345574015801209bc2ab8009157a028400189eb07be2482009c00900222af420d80a100022aec3038b30801b0934004800d1362009c130825b156e2ab4113835f03860a12004c01102aa000c4f58015002628a4012836116fe1674004824d00ca007a004c011002628a4012800313d602d40008abb06de0554022800916f900961dd8180802700540008abb00220dbc0aa8045124200b40128a5302d6004c1ea84bf023a01240768415033d01260248027049a02341bf8ac504c2096c0b48ab680270c7c55c802514a605dc00980011576248404c802d00220dbc0aa8045020d004e061816b0092000c013824d011a0dfc562825504c2096c5578ab7155a307463e82d90026052a012c9210132000c4f5802d002a000455d801106de055402283d9024216042c3856f0b32093400fc17d05ea09e460e8aae802b000c4f58127032d00460088177009900465608bf9002a09bc56080270021005600189eb1242008404c803b0aaa157c00a835b012500565608abd17f22ae400189eb1242008404c803b0ab618240008abb06da0e52006c00313d6049c00f400981322482000c009000627ac1aa89b116762ae41a68abd003e025c093812514de294c490826f0002154c0758a29001a0054560400981a20024537800313d6049c0124009800627ac0048a53024a00961a6801e80130cf40128ac107d60ffc19e802515820fac4908abf16762ae4197838301222af400f811f0c922ccc51483b706ce009c20a80ad15820fac0368119049a00242d4815d16ca0af455b40ad86ce00341cc4025957e2aec00189eb124200841a681c11579007e00189eb004a02d451480b7003d009655e8097000627ac012892117fe3192049c1411361013600180fe803f316c5294003875e2afc07e80031572013455e835b1362007c55d892103320ecc560842b0db1007e0018ab9075e2afc490832f009a2af4490835b1362000c55c81db0ab2167c30983af157e007c07e84150d9a0f2c51483b30176039456081d5012501360018ab9075e2afc19380b30c0e155c0268abb06aa02b2059c00315720ebc55f832706ce03f420a80b31241024e529809314dd02ce04e8392809b0ebc55f8327003e03f420a85f30aae19741d983b7158228a449080e503b629bc08789b080072484001831f1579000e00189b101660ebc55f833503b6156c30485590b3e15542af8091003e03f420a839306d20dac1b28ac1158a2aec0ea804d030e294c557809302a629ba001c3af157e007c013806106b60d5455e8abb06ca248404e83350182181c30285570bf61c2401d8a8500062e8c1168341028e037c0fa40b3875e2afc05980bb017a28a45298157017e26c40f880dd0b0a182449080c186b62af41d78abf01fa105404e8335025502fe05d8a29017a294c0ab80c1017e02cc1d78abf03e203745a285591242076c19a8339157a2b0c1bd8320803f007c4d8835b003e26c409f8a6f0272294c0a780fd082a047c55e80a102fe1684304810502570d540a28392820b007c4d8813f026603f200fc0fd023e24840828a6f003e2af4099812a803f007c529813b0e39007e0828a6f1242007c04880fd023e10546028092826710cc5fc826e820b047c07e8133030a064c529813502ae0414215842d15822afc12f857d0b121bfc1ec834d157504164908091005a00fc55e81cd020a0d9c1b28ab916762aea0e6c92101221574632410582ae15ec2c3856916ee041412682e305620bcc55b419786b626c2087c0a1004e011c0308355157601141b283930c0e18142ab85fb0ac61c240018a8506822e8c1168c9f155e0de40878ab68257028400f8bdc81fb033c0cb8abd075e2afc0e98ab903ca28a40f68921013a085406a80fd0fba1d6c0bb81f107961844309857b0ab207340ed8709083a04aa0f8c3b503e108560e98ab9032e2af41d78abf082e07c65fc8ac083cb0ebc55f8197157a07940f6c335124107961d78abf032e2af40e98ab917f22b0420b80d516762aec5608c49109a12fc33241d3875e2afc0cb8abd03a30c9c00341c186d206b620b877483330cbc3a681da832f0ebc55f8921063e2ae40c4c32f000d060618f8ab882a70dac1b48ac507ae2b02087c02d070a043a0a2c3651575)))) (q (q (ReplayFast.packedGroup 6 0x8c20683d30df6004464d848b073a09f2015c3d308620f4c01180110856326c088402380220f4c37d8a890a06326c0e381a9035610d4101823d0096122a008c3d30022008c05780ab0869008e008804907a62a2414340118a0604040088241004600ac1e9815a80571034020402380220e7413f401187a604042818111081a102c011807702060d0c08083330a060444206840b004600ac008800680570b4c043402386fa0234054843480230404088840b0df62a241418b4906b601fa000c057002221144138011009e1244003802b09fa047c01e803f00020b84201850f0f4a0a442b286510c9e196c01781510ba217042f582b705520be405c8251034207e404f85af0b6205345bf8581005a03740118315039d000601f8011005620d400087b6807f004402c403d80220b9c0154035807e00f443940158886006c1038293002a00d42cd4039879e034c221801b096608e40268039077e01a4046402b80d6114428484890056218c284806b08f611440038323062e0abc57a406b805621f402784b30a12141c247811480b3142402c406580ca009a02cc2110011008625a8020802b0a4c164400185aa01ac248811f0022142410884b504020ca400a82730492322c2448719055e2b5c4df800104ae0684337894e802b0b54023805901420434085801480d700440274069840a0a9a022c539071614da008c57f018a001c28480c70f6e0044146850b10c5010e36285e5175d008e011806e8083102c081403f90da0f4438b87ef15121bec23a881d0916104443780d30966130c0fb820703ba044a01ec05710d9008e034803d004600fc32882330e66010419480110d56011437040418de2010c01e86e10046154401f865109fa14342e581e7055100fe02081b900d600fc02e8068807f174401f8022808316fc0118057008101ae01e802305ea1424004403f80ae00fa034c023007a0bd4027403d804600f437e40418dba1834363403f8d8e0ae4375403d818a1caa011c0970dfa008c01e86aa8047008c0dd86c8804709ec0448023007e010c11085b50b722d6c2ca8c3900d205dc0208045053a024c36d40698b5a179c5d74041811209ec01f8043044216e42ca8c39004601040bb87f706660254049812e808b0a3401f804304f606ec034403d80460114048803d00d61a24346867f0d0e2c3c150861d0bae0ae4623868080d71cf401e8091012e01ac04c87130dee30e40bd85930b2a2d6c2f486d70de60bec06782df07a2101c20787d9166605ca04cc0970dfa00f439e872507ee01040228c3902f616442ca8b610bd2199c1f0406b8082011401f86c10d761fdc35f817b0746042201ec091004601ac01e80958d820fdc33f403d807a1cf4281806b079a056c1fd8091004602540b1868107ee1ba204ac73d0046025c0208045057202542ea80cf0c3606741d083e50d121bdc09482530dad01ae39e85030122008c01e8041008a00fc15083cd188e056c1fd80990c3a0f8434486c10dd20ae404a85d5019e1654096817700d502661508c470046025c02085970bae027404c82b901350266020803f0d0204b409781770127033c0354091812602440b186b48127024404b809302c61b92049c09301461cf404c8c3902f6164c2cb859516b618b42f486f305f6033c16f840707f60c2c2bb40a3866602440b18832813302441508c470d9d024e01180910d020a84623409181121cf404883330fee1a6c04a40918122010401f8c390cd616445c482b90d6502461ea873d0046025c020803f01221a0c1fc86bb057217542ca869b025d0226011869480d70bfc1e785bb06b60d342188309043d008e39e80970132067c056803d0082010c28180890e4e01ac04984070c46028c52e81ff004629240ec804100860d4452d841b0e49028e24f830e812701ac056808901260d540ec40938e4e140c187849f16c605d40de86e280d7022403584070b7a05b41794089815a022404980a3015a140c020804500862964187826d01660a8410640b3808a01040218a59015a028c5ab81a714a206d41728a550a060c3c0448499064a02ca051c0ad0112140c020804500862d8c0518a5905ca0c3c1048499060a29540d3832514a202ce0f08a5e814702b40448093827a024a044c503008a00fc02189b5043e0c3c044840716c6071424c830505750226281803f008a010c4da830f043e1b8c04489cd0e5e0c1c05189c30502267c1dd824b137102b616d809281432d3c100829505960bc400a409d8dca0ae435d409b841e1aca04cc1430125025e396873c812b174c15c4093854214aa048c6f706661be203fc07f019607840f182a504520f22047c7650eae10443a9408b82921eda036c925083e23f2029c053000d019e20c813680cb06ec0df87b680c7108c30740538646068a026c195073a0bfa024c269047d00ee13d87b2802f006c00b80d2806710e41f781bf08f22cf2005c00b058500b60ab86fe804f0044402400b898a002a012c3f90432086c098402189861dbc19481fd0225007e4ff8515142900561df82e880270afc295401180ae1fea007c4f706ad003654883b7144900260068009001e1edc3fd81bb0a9e209a007c00d0012052400787770a9e1e02007c009001a003c00887210a19004632886310e71003e00485ab001b00240e4842518b20abc02b828100fa) (ReplayFast.packedGroup 6 0x242948019003603dc0358021073e0e3c2788013073a00c4184807e80270d7c058400980d6015c0278019003603dc010807501360e7c2788191075a0012000c001004201d41d6819101f1001e0e48019003603dc053809f080206da000c0190d1e0e7c000852b010201ca001c021003602c41aa80d5016500060428021009e006c03a80e3000a033c01c806b00321a3c1cf800b00aa01dc00182d1035206cc23a80b9004a315c009834d06aa00240008033011e028a000c475015e02740038000806700cc056812314ca001c47b40338156048c054402d80221d4a012c07900ea01dc0238c1e804302940428021004a03bc1d84025875a012a00fc01f00660a92010c48b009d007e66983c903120bb2004c037003e03bc0798435003e00dc079800908ea01bc01287f7004212ac01683ad002e00ec01580fb05160a642e186350c7221d2010c01f004a00dc079800900ce0354295803b188e008201dc2ad009a00ec02840218fee11d4039802110ea208c208887680cf007c01b80f3005900960128037003e03cc004803700de007c07783ad0e0201b448b8a6b00ce06245fc8aa080db007c1d68099008200dc03780ef00da02ec0c481eb0112217c57240bb920a24f40f082f7124a1cdc4aa406d803e0eb404c804101aa00dc03780ef01ce09dc132808911ca2414036817b0eaa1d2437982a317a502260c481e314e62b1c20c8bf9159d009601b801f01e60024037896d075a1c0455381eb03c62bac1328acc8027004c012402d89160022013c0270059002e013800a8003022400040b9804e090a057c0af000100ae013802a816f099c00040218002009c01040b58fd20002002c02700090246048800080970004013804a814f0004013828280fb009c03e40a3804e09d204fc0270226000204dc02703fd0256013825c811b009c0f9408785660002042cb2f0001020e0138660810318dc000407f880e0002039c02705b901be289800080d7141400040698a060002032c0270eb10186013884480bf009c143405d804e202a02cc0270501015e28c800080a7009c3c64051804e210a027c6fb00010136013828103922a5200fc001009a286400f804f14120624467404f8646009c0268a19119e119c4f78b49048e2232026c04f009a27dc01382471691013e23a809e809b07bc4674041804e210201bc00107a2000401b85050a3100de1918af715de06244a4402987a20002008c0270fae009c000804907a2004437d87f707f205ec3f387cb0ff6026427a8041071a099c01b80290eee00840b18391044a1f42020c027000200443fb817b07f20c0c0d282df0316101c01083fb1002146c020404980020f4418040418722082c27a87fa807f009c3eb403d80020a340bd860d09ae171416f8629046e101a01cc011000100ce0e883c8805318643dd40278e5a000200ac00103922a2414083c9054a035c1258085152626b40cc890e80170334022824508d5002600085170a0a014a000c009010e00f400a8009090e1c34014832315ea000402f82db01e2020a000c059006600040138009090e1c341918af5001600e40eb804e8017002c024806f01322a0407a8b068073018401c4033802a0102004c059001213b401440098016002402b800b000212dc01f803300d20124037823501320cf40538094807f013401f804f00a21e8c0b7405181b60f3c11c850704fa0b5c04680510f8500fe2fc80388067000400a8057004e06fc0514015807e015c0008015009e0a7c0b7401580520b4c01f805d002a071a014c009001715fc005804f00d6146c00080330052015c03f40338016013c2bf806500020a7c0198507061e07242478a8d0102075c020400b8066123c005403d81360162019c027010e00042bf8073006600f201fc03f197102ce06c8034808b011423540af823624140e88902813f233c50c809f141102b64e38007117102ae05588b3013a2712055c1d1031222da054c0a914c6027447940a983a2062447a403f89da12cc01f4047808e0f02051c18f008101fe21d807f06590096012803501921aba009c0130069028601783b0800f0cac003409f8662001a04ec335000d026e18b800681330f0c003409787aa173201ac3f3006902561a4803481270fac01a406782ee019a048c011033d015e0488333006a0fdc02b409180ae0fe4024404382f6010a044ca790a2a29f2011c17b004500060008882810f0004442408180020e9203fc001061901ce000831280df00040fd406b80021b52034c00106b10186000873e80b30004433405780021d9a027c001110d0126000887a8083000441b403f800200a4441403d800220ba017c3a7006900b613d880a8057326c1f8402587da00d2011c02302f204c2011c525043a12f42c9859516b617a414e802505f900461e9802d0df603840158023165e2a24008803d02ce03a4017403d886210340c8802d08621bec0088a890056008c20680e1005f001c140804d091609f415283c901ae0cbc10986a0805b0c04311840d002e038c0088a890502001c5b1802b00461bec23a8503005a033c1d687370e9610dc16b802f00e6035c125402f994a1a94040869c805b188c20680e300222a2407c818d032a0184025819c80571bec06f825880470724008c3d30046188c00886fb17f22d8c5b6848b038e11041dc40238056)) (q (ReplayFast.packedGroup 4 0x8f411880a71981001e00480f5009d000601480710002034a002c0290022310c017851d05ce001402e805300a200fc1fa808d001d001600882e7000a1ecc41187f7016a11d400d40058022002c0148c43005e016400280070f410016008800b0052310c0178059000a1f9c003c3fd016a0724003800c800b004400580150052310c017841509ce03540dd8a8705be02d40028012802b004406a881700321f2a008c02d002a00e405a84750022208c00dc06310e90046004801101ce03bc06780b5002a016400d801f08ea1d84030401f87f209ec18d8022803706ec23a805900ca1d5c13d807b150e0a8c0e48a2480230054008875300321d7a008c015002200640208043102d00660dd80b5005207241d880a108ea01641fe800d004e018c03e400d9532021c3588bf90019005602987770f021e843a380390f66001c04c803c801709ec00582e70f65002e0148c43005e139c06a8415016a0014048800a800b00240c181710009004e022807e801300a4042400782b2022a001c05f003d0006027848b002a0004027806b00ae002403f8039000e13bc0098083004201e403a801b08d6038c01a8005069e000a00ac00100aa002403f8007002612dc0d7807500361ea404b809300b6038c00a4007800212dc03b8013000e013a009c0010106) (q (ReplayFast.packedGroup 1 0x29c01581cb016e0b5c07c847304060eb4267800100060d6c5938701012a090408081b30039001e0048007111e03bc00283b102c62c5c015804b06e2) (ReplayFast.packedGroup 0 0x40b18004800301a40248007007200a40028017016a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19376 : (runProg 6 (evenMask 217) (s19376,get4 s19376 0) p19376).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6637 := (m.poolC false [34, 43] [57] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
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
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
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
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h56 h64 h68 h76 h84 h90 h91 h98 h102 h106 h107 h120 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u34 := (R u98 Z1712 98)
  have u97 := (R u106 (R u102 (R u98 Z1743 98) 102) 106)
  have u100 := (R u106 (R u102 (R u98 Z1749 98) 102) 106)
  have u114 := (R u106 (R u102 (R u98 Z1755 98) 102) 106)
  have u66 := (R u106 (R u102 (R u98 Z1756 98) 102) 106)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u110 := (R u126 (R u106 (R u102 Z2391 102) 106) 126)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s19376 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5412 u56 56) u90 90) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1058,(R Z7135 u28 28),Z1058,Z1058⟩,Z2423,Z3670⟩,⟨⟨(R u71 Z327 71),(R Z5858 u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z7472,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R u20 Z2681 20),Z4067⟩,⟨⟨Z599,(R (R Z6783 u28 28) u68 68),Z599,Z599⟩,⟨Z1634,Z7823,Z1634,Z1634⟩,(R u57 Z3034 57),(R (R Z4478 u100 100) u107 107)⟩,⟨⟨(R Z783 u12 12),Z6886,(R Z783 u12 12),(R Z783 u12 12)⟩,(R u71 Z2016 71),Z3427,(R (R (R Z5219 u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5490 u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1097 u30 30),Z7197,(R Z1097 u30 30),(R Z1097 u30 30)⟩,(R Z2477 u64 64),Z3756⟩,⟨⟨(R u7 Z343 7),(R Z6713 u68 68),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1355,Z7547,Z1355,Z1355⟩,Z2764,(R Z4220 u107 107)⟩,⟨⟨Z653,(R (R Z6808 u28 28) u68 68),Z653,Z653⟩,(R (R Z1814 u97 97) u100 100),(R u62 Z3181 62),Z4658⟩,⟨⟨(R u1 Z823 1),Z6918,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2083,Z3475,(R (R (R Z5282 u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1123,Z7275,Z1123,Z1123⟩,(R u121 Z2548 121),Z3825⟩,⟨⟨(R u65 Z422 65),(R Z6733 u68 68),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1481,(R Z7594 u28 28),Z1481,Z1481⟩,(R Z2851 u63 63),(R Z4283 u90 90)⟩,⟨⟨Z692,(R Z6837 u68 68),Z692,Z692⟩,(R Z1894 u38 38),Z3321,(R Z4921 u90 90)⟩,⟨⟨Z882,Z7002,Z882,Z882⟩,Z2242,Z3566,(R (R (R Z5315 u90 90) u91 91) u100 100)⟩⟩,⟨⟨⟨(R Z294 u66 66),(R (R Z5803 u107 107) u114 114),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u7 Z1149 7),Z7350,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2646,Z3873⟩,⟨⟨Z519,(R (R Z6754 u28 28) u68 68),Z519,Z519⟩,⟨Z1554,(R Z7695 u28 28),Z1554,Z1554⟩,(R u57 Z2947 57),(R (R (R Z4359 u56 56) u91 91) u120 120)⟩,⟨⟨(R u7 Z725 7),(R Z6866 u68 68),(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R u102 Z1974 102) u110 110),Z3375,(R Z5042 u114 114)⟩,⟨⟨(R u20 Z971 20),Z7075,(R u20 Z971 20),(R u20 Z971 20)⟩,Z2319,Z3614,(R (R Z5361 u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5428 u56 56) u91 91) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1070,Z7153,Z1070,Z1070⟩,(R u127 Z2430 127),Z3696⟩,⟨⟨(R u71 Z331 71),(R Z5957 u68 68),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z7496,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R (R (R Z2714 u84 84) u114 114) u120 120),Z4091⟩,⟨⟨Z625,(R Z6790 u68 68),Z625,Z625⟩,⟨Z1643,Z7830,Z1643,Z1643⟩,Z3071,(R Z4506 u100 100)⟩,⟨⟨(R u76 Z795 76),Z6890,(R u76 Z795 76),(R u76 Z795 76)⟩,(R u71 Z2022 71),Z3443,(R (R Z5232 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5500 u56 56) u91 91) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1106,(R Z7217 u28 28),Z1106,Z1106⟩,Z2487,Z3762⟩,⟨⟨(R u71 Z364 71),(R Z6717 u68 68),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1363 u28 28),Z7558,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R Z2770 u125 125),(R (R Z4242 u56 56) u120 120)⟩,⟨⟨Z665,(R Z6815 u68 68),Z665,Z665⟩,Z1824,(R u126 Z3208 126),(R (R (R Z4682 u56 56) u114 114) u120 120)⟩,⟨⟨(R u65 Z845 65),Z6926,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u121 (R u106 Z2119 106) 121),Z3505,Z5288⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5674 u100 100) u107 107) u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1127,Z7295,Z1127,Z1127⟩,Z2582,Z3837⟩,⟨⟨(R u65 Z430 65),(R Z6739 u68 68),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1496 u125 125),Z7614,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u127 Z2865 127),(R (R (R Z4303 u56 56) u90 90) u120 120)⟩,⟨⟨(R Z703 u110 110),(R (R Z6843 u28 28) u68 68),(R Z703 u110 110),(R Z703 u110 110)⟩,(R u102 Z1905 102),Z3328,(R (R Z4943 u90 90) u107 107)⟩,⟨⟨(R (R (R (R Z916 u66 66) u84 84) u90 90) u114 114),Z7019,(R (R (R (R Z916 u66 66) u84 84) u90 90) u114 114),(R (R (R (R Z916 u66 66) u84 84) u90 90) u114 114)⟩,Z2259,Z3572,(R (R Z5323 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u7 Z309 7),Z5819,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1165 71),Z7404,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2651,Z3877⟩,⟨⟨(R u76 Z578 76),(R Z6761 u68 68),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1579 u63 63),Z7715,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u121 Z2957 121),Z4391⟩,⟨⟨(R u71 Z740 71),(R Z6870 u68 68),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u7 Z1986 7),Z3382,(R (R Z5193 u90 90) u91 91)⟩,⟨⟨(R u20 Z980 20),Z7090,(R u20 Z980 20),(R u20 Z980 20)⟩,Z2334,Z3618,(R (R Z5388 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5473 u91 91) u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1076,Z7160,Z1076,Z1076⟩,(R u127 Z2443 127),Z3725⟩,⟨⟨(R u7 Z335 7),(R Z6015 u68 68),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),Z7515,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2719,Z4106⟩,⟨⟨Z635,(R (R Z6796 u28 28) u68 68),Z635,Z635⟩,(R u1 Z1672 1),(R (R Z3097 u28 28) u64 64),(R Z4614 u107 107)⟩,⟨⟨Z799,Z6895,Z799,Z799⟩,Z2048,Z3451,(R Z5250 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5529 u56 56) u100 100) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1110,Z7231,Z1110,Z1110⟩,(R (R Z2503 u110 110) u128 128),Z3776⟩,⟨⟨(R Z386 u68 68),(R (R Z6721 u28 28) u68 68),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1447,Z7581,Z1447,Z1447⟩,(R u62 Z2790 62),Z4248⟩,⟨⟨(R Z678 u30 30),(R (R Z6819 u28 28) u68 68),(R Z678 u30 30),(R Z678 u30 30)⟩,Z1828,(R u127 Z3256 127),(R (R Z4698 u56 56) u120 120)⟩,⟨⟨(R u65 Z853 65),(R Z6961 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,(R (R (R u106 Z2185 106) u110 110) u122 122),Z3522,Z5294⟩⟩,⟨⟨⟨Z268,(R Z5689 u100 100),Z268,Z268⟩,⟨(R u7 Z1135 7),Z7314,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2613,Z3859⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z6744 u68 68),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R u126 Z1530 126),Z7625,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R Z2874 u120 120),(R Z4316 u91 91)⟩,⟨⟨(R u7 Z710 7),(R (R Z6847 u28 28) u68 68),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u102 Z1954 102),Z3341,(R Z4947 u90 90)⟩,⟨⟨(R u20 Z926 20),Z7042,(R u20 Z926 20),(R u20 Z926 20)⟩,(R u106 (R u76 Z2284 76) 106),Z3591,(R (R (R Z5337 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u71 Z318 71),Z5833,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),Z7416,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2664,Z3907⟩,⟨⟨(R u76 Z585 76),(R Z6768 u68 68),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u127 Z1595 127),(R Z7750 u28 28),(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4411 u56 56) u120 120)⟩,⟨⟨(R u71 Z748 71),(R Z6876 u68 68),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u7 Z1993 7),Z3388,(R Z5200 u90 90)⟩,⟨⟨(R (R u20 Z992 20) u28 28),Z7104,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,(R (R Z2345 u110 110) u125 125),Z3644,(R Z5395 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5479 u91 91) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1088,Z7165,Z1088,Z1088⟩,Z2461,Z3737⟩,⟨⟨(R u7 Z339 7),(R Z6563 u28 28),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1311 u28 28) u30 30),Z7519,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,Z2749,Z4114⟩,⟨⟨Z649,(R Z6802 u68 68),Z649,Z649⟩,Z1787,(R (R Z3120 u122 122) u128 128),Z4642⟩,⟨⟨Z808,Z6899,Z808,Z808⟩,(R Z2055 u56 56),Z3469,(R (R (R Z5255 u56 56) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5590 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1116,(R Z7250 u28 28),Z1116,Z1116⟩,(R u57 Z2509 57),Z3809⟩,⟨⟨(R u1 Z398 1),(R Z6727 u68 68),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1472 u30 30),(R Z7590 u28 28),(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2825,(R Z4262 u90 90)⟩,⟨⟨Z683,(R Z6832 u68 68),Z683,Z683⟩,Z1838,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R Z4712 u56 56) u120 120)⟩,⟨⟨Z864,Z6986,Z864,Z864⟩,Z2204,Z3533,(R Z5301 u114 114)⟩⟩,⟨⟨⟨Z287,(R (R (R Z5705 u56 56) u100 100) u120 120),Z287,Z287⟩,⟨(R u7 Z1143 7),Z7337,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2642,Z3863⟩,⟨⟨Z512,(R Z6749 u68 68),Z512,Z512⟩,⟨(R u126 Z1542 126),Z7668,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u57 Z2942 57),(R Z4342 u91 91)⟩,⟨⟨(R u7 Z719 7),(R Z6854 u68 68),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u102 (R u98 Z1962 98) 102),Z3355,(R (R Z4988 u56 56) u120 120)⟩,⟨⟨(R (R Z964 u84 84) u91 91),Z7061,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,Z2310,Z3609,(R (R (R Z5354 u90 90) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5848,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u20 Z1187 20),(R Z7446 u28 28),(R u20 Z1187 20),(R u20 Z1187 20)⟩,(R u20 Z2670 20),(R (R Z3963 u56 56) u120 120)⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R Z6777 u68 68),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7763 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u57 Z3020 57),Z4443⟩,⟨⟨Z773,(R Z6881 u68 68),Z773,Z773⟩,(R u71 Z2007 71),Z3415,(R Z5206 u90 90)⟩,⟨⟨Z1046,Z7125,Z1046,Z1046⟩,(R u62 Z2364 62),Z3656,(R (R Z5404 u90 90) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5413 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1060,Z7138,Z1060,Z1060⟩,(R Z2425 u63 63),Z3689⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5860 u56 56) u114 114) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z7479,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R u20 Z2682 20),Z4071⟩,⟨⟨Z609,(R Z6786 u68 68),Z609,Z609⟩,⟨Z1637,Z7825,Z1637,Z1637⟩,(R u127 (R u121 Z3045 121) 127),(R Z4486 u100 100)⟩,⟨⟨(R u76 Z785 76),Z6887,(R u76 Z785 76),(R u76 Z785 76)⟩,(R u71 Z2018 71),Z3428,(R Z5220 u91 91)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5491 u56 56) u91 91) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1101 u30 30),Z7202,(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R Z2479 u64 64),Z3757⟩,⟨⟨(R u7 Z344 7),(R Z6714 u68 68),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1358,Z7548,Z1358,Z1358⟩,(R Z2766 u125 125),Z4226⟩,⟨⟨Z654,(R Z6811 u68 68),Z654,Z654⟩,(R (R (R Z1815 u97 97) u100 100) u107 107),(R u62 Z3182 62),(R (R Z4662 u56 56) u120 120)⟩,⟨⟨(R u1 Z827 1),Z6920,(R u1 Z827 1),(R u1 Z827 1)⟩,(R u57 Z2095 57),Z3500,(R Z5283 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5635 u56 56) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1124,Z7276,Z1124,Z1124⟩,(R u121 Z2551 121),Z3830⟩,⟨⟨(R u65 Z424 65),(R Z6735 u68 68),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1484,(R Z7595 u28 28),Z1484,Z1484⟩,(R u127 Z2862 127),(R Z4284 u90 90)⟩,⟨⟨(R Z700 u110 110),(R (R Z6839 u28 28) u68 68),(R Z700 u110 110),(R Z700 u110 110)⟩,Z1897,Z3323,(R Z4931 u114 114)⟩,⟨⟨(R (R (R Z911 u66 66) u84 84) u90 90),Z7016,(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,Z2247,Z3568,(R (R (R Z5318 u90 90) u91 91) u107 107)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R (R (R Z5804 u56 56) u107 107) u114 114) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1158 71),Z7378,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2647,Z3874⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z6757 u68 68),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1564,(R Z7696 u28 28),Z1564,Z1564⟩,(R u57 Z2948 57),(R (R (R Z4360 u56 56) u91 91) u120 120)⟩,⟨⟨(R u71 Z733 71),(R Z6867 u68 68),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1977,Z3376,(R (R (R Z5044 u56 56) u114 114) u120 120)⟩,⟨⟨(R u20 Z973 20),Z7079,(R u20 Z973 20),(R u20 Z973 20)⟩,Z2320,Z3615,(R (R Z5382 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5440 u56 56) u91 91) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1072,Z7154,Z1072,Z1072⟩,(R u127 Z2435 127),Z3716⟩,⟨⟨(R u71 Z332 71),(R Z5959 u68 68),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1235,Z7497,Z1235,Z1235⟩,(R (R (R (R Z2715 u84 84) u100 100) u114 114) u120 120),Z4094⟩,⟨⟨Z628,(R Z6791 u68 68),Z628,Z628⟩,⟨Z1644,Z7843,Z1644,Z1644⟩,(R Z3092 u64 64),(R Z4590 u107 107)⟩,⟨⟨(R u76 Z796 76),(R Z6891 u28 28),(R u76 Z796 76),(R u76 Z796 76)⟩,(R u71 Z2023 71),Z3445,(R Z5241 u114 114)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5503 u56 56) u91 91) u120 120),Z88,Z88⟩,⟨Z1107,Z7220,Z1107,Z1107⟩,Z2489,Z3763⟩,⟨⟨(R u71 Z368 71),(R Z6718 u68 68),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1364 u28 28),Z7559,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2772,(R (R Z4243 u56 56) u120 120)⟩,⟨⟨(R Z673 u30 30),(R Z6816 u68 68),(R Z673 u30 30),(R Z673 u30 30)⟩,Z1825,(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128),(R (R (R Z4683 u56 56) u114 114) u120 120)⟩,⟨⟨(R u65 Z847 65),Z6939,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u106 (R u98 Z2164 98) 106),Z3512,(R (R Z5289 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R (R Z5677 u56 56) u100 100) u107 107) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1128,Z7300,Z1128,Z1128⟩,(R Z2584 u34 34),Z3840⟩,⟨⟨(R u65 Z431 65),(R Z6741 u68 68),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1497 u125 125),Z7615,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u127 Z2866 127),(R (R (R Z4304 u56 56) u90 90) u120 120)⟩,⟨⟨(R Z704 u110 110),(R (R Z6844 u28 28) u68 68),(R Z704 u110 110),(R Z704 u110 110)⟩,(R Z1923 u97 97),Z3333,(R Z4944 u90 90)⟩,⟨⟨Z917,Z7020,Z917,Z917⟩,(R (R Z2264 u12 12) u42 42),Z3574,(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u7 Z312 7),(R (R Z5820 u56 56) u120 120),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1167 71),Z7406,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2656,Z3878⟩,⟨⟨(R u76 Z579 76),(R Z6762 u68 68),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u127 Z1583 127),Z7723,(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R u121 Z2961 121),(R Z4399 u114 114)⟩,⟨⟨(R u71 Z742 71),(R Z6872 u68 68),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u7 Z1987 7),Z3384,(R Z5195 u90 90)⟩,⟨⟨(R u20 Z982 20),(R Z7097 u28 28),(R u20 Z982 20),(R u20 Z982 20)⟩,Z2336,Z3619,(R Z5390 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5476 u91 91) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1077,Z7161,Z1077,Z1077⟩,(R Z2449 u107 107),Z3729⟩,⟨⟨(R u7 Z336 7),Z6029,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1279 121),Z7516,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2726,(R (R Z4110 u56 56) u120 120)⟩,⟨⟨Z644,(R Z6799 u68 68),Z644,Z644⟩,Z1767,Z3106,Z4623⟩,⟨⟨Z800,Z6896,Z800,Z800⟩,(R Z2052 u38 38),Z3454,(R Z5251 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5569 u56 56) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1113,Z7241,Z1113,Z1113⟩,(R (R Z2504 u110 110) u128 128),Z3778⟩,⟨⟨Z387,(R Z6724 u68 68),Z387,Z387⟩,⟨Z1461,Z7583,Z1461,Z1461⟩,(R u126 (R u102 Z2806 102) 126),(R (R Z4255 u90 90) u91 91)⟩,⟨⟨Z679,(R Z6822 u68 68),Z679,Z679⟩,Z1835,(R u127 Z3257 127),(R (R Z4699 u56 56) u120 120)⟩,⟨⟨(R u65 Z854 65),Z6964,(R u65 Z854 65),(R u65 Z854 65)⟩,Z2194,Z3524,(R (R Z5295 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R (R Z5690 u56 56) u100 100) u120 120),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u7 Z1137 7),(R Z7322 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2623,Z3860⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R Z6745 u68 68),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨(R u126 Z1535 126),Z7627,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u57 Z2938 57),(R (R Z4322 u91 91) u100 100)⟩,⟨⟨(R u7 Z713 7),(R Z6849 u68 68),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u102 (R u98 Z1956 98) 102),Z3351,(R (R (R Z4949 u56 56) u90 90) u120 120)⟩,⟨⟨Z928,Z7046,Z928,Z928⟩,(R u76 Z2287 76),Z3593,(R Z5338 u90 90)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R Z5835 u56 56) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),Z7418,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2665,(R Z3915 u91 91)⟩,⟨⟨(R u76 Z588 76),(R Z6772 u68 68),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1600 u91 91),(R Z7751 u28 28),(R Z1600 u91 91),(R Z1600 u91 91)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4412 u56 56) u120 120)⟩,⟨⟨(R u71 Z749 71),(R Z6878 u68 68),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u7 Z1995 7),Z3390,(R Z5201 u90 90)⟩,⟨⟨Z1023,Z7105,Z1023,Z1023⟩,(R (R Z2346 u110 110) u125 125),Z3645,(R (R Z5397 u90 90) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5484 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1089,Z7167,Z1089,Z1089⟩,Z2463,Z3739⟩,⟨⟨(R u7 Z340 7),Z6637,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1312 u28 28),(R Z7524 u28 28),(R Z1312 u28 28),(R Z1312 u28 28)⟩,Z2757,(R Z4190 u90 90)⟩,⟨⟨Z650,(R Z6803 u68 68),Z650,Z650⟩,Z1788,(R u62 (R u57 Z3129 57) 62),Z4644⟩,⟨⟨Z811,Z6900,Z811,Z811⟩,(R u102 Z2058 102),Z3470,(R Z5277 u107 107)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5593 u100 100),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1118,(R Z7255 u28 28),Z1118,Z1118⟩,(R u57 Z2512 57),Z3822⟩,⟨⟨(R u65 Z415 65),(R Z6728 u68 68),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1475,(R Z7591 u28 28),Z1475,Z1475⟩,Z2838,(R Z4263 u90 90)⟩,⟨⟨Z684,(R Z6833 u68 68),Z684,Z684⟩,Z1843,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R Z4722 u56 56) u120 120)⟩,⟨⟨(R u20 Z875 20),Z6989,(R u20 Z875 20),(R u20 Z875 20)⟩,Z2207,Z3534,(R (R Z5307 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u102 Z288 102),(R Z5792 u107 107),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u7 Z1145 7),Z7338,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2643,Z3864⟩,⟨⟨(R Z514 u12 12),(R Z6750 u68 68),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u126 Z1546 126),(R Z7691 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u57 Z2944 57),(R Z4343 u91 91)⟩,⟨⟨(R u7 Z720 7),(R Z6863 u68 68),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u102 (R u98 Z1963 98) 102),Z3359,(R Z4995 u100 100)⟩,⟨⟨(R Z966 u84 84),Z7065,(R Z966 u84 84),(R Z966 u84 84)⟩,Z2313,Z3610,(R (R Z5355 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R (R Z5850 u56 56) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u20 Z1193 20),Z7454,(R u20 Z1193 20),(R u20 Z1193 20)⟩,Z2674,Z4054⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R Z6779 u68 68),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7777,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u57 Z3021 57),(R (R Z4458 u56 56) u120 120)⟩,⟨⟨Z774,(R Z6883 u68 68),Z774,Z774⟩,(R u71 Z2010 71),Z3422,(R (R Z5213 u91 91) u107 107)⟩,⟨⟨Z1049,Z7126,Z1049,Z1049⟩,Z2401,Z3663,(R (R (R (R Z5405 u56 56) u90 90) u114 114) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1062,Z7143,Z1062,Z1062⟩,(R Z2426 u63 63),Z3690⟩,⟨⟨(R u71 Z329 71),(R (R Z5866 u56 56) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1232 u120 120),(R Z7491 u28 28),(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R u20 Z2686 20),(R Z4086 u107 107)⟩,⟨⟨Z620,(R Z6788 u68 68),Z620,Z620⟩,⟨Z1638,Z7827,Z1638,Z1638⟩,(R u121 Z3046 121),(R Z4498 u100 100)⟩,⟨⟨Z788,Z6888,Z788,Z788⟩,(R u71 Z2019 71),Z3430,(R Z5223 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5495 u91 91) u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1103,Z7204,Z1103,Z1103⟩,(R Z2480 u64 64),Z3758⟩,⟨⟨(R u71 Z362 71),(R Z6715 u68 68),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1359,Z7549,Z1359,Z1359⟩,(R Z2767 u125 125),(R Z4232 u114 114)⟩,⟨⟨Z657,(R Z6813 u68 68),Z657,Z657⟩,(R (R Z1817 u97 97) u107 107),(R u62 Z3191 62),(R (R Z4663 u56 56) u120 120)⟩,⟨⟨(R u65 Z840 65),Z6921,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u57 Z2097 57),Z3501,Z5285⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5640 u56 56) u114 114) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1125,Z7283,Z1125,Z1125⟩,Z2567,Z3833⟩,⟨⟨(R u65 Z427 65),(R Z6737 u68 68),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1487,(R Z7596 u28 28),Z1487,Z1487⟩,Z2863,(R (R Z4290 u90 90) u114 114)⟩,⟨⟨(R Z701 u110 110),(R (R Z6841 u28 28) u68 68),(R Z701 u110 110),(R Z701 u110 110)⟩,(R u102 Z1899 102),Z3324,Z4932⟩,⟨⟨(R (R (R Z913 u66 66) u84 84) u114 114),Z7017,(R (R (R Z913 u66 66) u84 84) u114 114),(R (R (R Z913 u66 66) u84 84) u114 114)⟩,Z2248,Z3569,(R (R Z5319 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z5812 u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1161 71),Z7379,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2648,Z3875⟩,⟨⟨(R u76 Z573 76),(R Z6759 u68 68),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1574,Z7713,Z1574,Z1574⟩,(R u121 Z2955 121),Z4371⟩,⟨⟨(R u71 Z736 71),(R Z6868 u68 68),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u7 Z1981 7),Z3378,(R (R Z5051 u56 56) u120 120)⟩,⟨⟨(R u20 Z976 20),Z7080,(R u20 Z976 20),(R u20 Z976 20)⟩,Z2321,Z3616,(R (R Z5383 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5445 u91 91) u100 100) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1073,Z7155,Z1073,Z1073⟩,(R u127 Z2437 127),Z3718⟩,⟨⟨(R u71 Z333 71),(R Z6001 u68 68),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1239 57),Z7510,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R (R Z2717 u84 84) u100 100) u120 120),Z4095⟩,⟨⟨Z631,(R Z6794 u68 68),Z631,Z631⟩,⟨Z1646,Z7844,Z1646,Z1646⟩,(R (R Z3093 u28 28) u64 64),(R Z4594 u107 107)⟩,⟨⟨(R u76 Z797 76),Z6892,(R u76 Z797 76),(R u76 Z797 76)⟩,Z2030,Z3446,(R (R Z5244 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5504 u91 91),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1108,Z7223,Z1108,Z1108⟩,Z2498,Z3764⟩,⟨⟨(R u71 Z369 71),(R Z6719 u68 68),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u76 Z1439 76),(R Z7568 u28 28),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u62 Z2777 62),(R (R Z4244 u56 56) u120 120)⟩,⟨⟨(R Z676 u30 30),(R Z6817 u68 68),(R Z676 u30 30),(R Z676 u30 30)⟩,Z1826,(R u127 Z3254 127),(R (R (R Z4684 u56 56) u114 114) u120 120)⟩,⟨⟨(R u65 Z849 65),Z6948,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u106 (R u98 Z2171 98) 106),Z3519,Z5290⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5680 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,Z7308,Z1129,Z1129⟩,(R Z2585 u34 34),Z3854⟩,⟨⟨Z436,(R Z6742 u68 68),Z436,Z436⟩,⟨(R Z1498 u125 125),Z7623,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u127 Z2868 127),(R Z4306 u90 90)⟩,⟨⟨Z705,(R (R Z6845 u28 28) u68 68),Z705,Z705⟩,(R u102 (R u98 Z1951 98) 102),Z3337,(R Z4945 u90 90)⟩,⟨⟨(R u20 Z919 20),Z7024,(R u20 Z919 20),(R u20 Z919 20)⟩,(R u106 Z2280 106),Z3579,(R (R Z5328 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R (R Z5825 u56 56) u114 114) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1169 71),Z7408,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2658,Z3879⟩,⟨⟨(R u76 Z582 76),(R Z6764 u68 68),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u127 Z1588 127),Z7727,(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R u121 Z2962 121),(R Z4400 u114 114)⟩,⟨⟨(R u71 Z745 71),(R Z6874 u68 68),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u7 Z1990 7),Z3385,(R (R Z5196 u90 90) u100 100)⟩,⟨⟨(R u20 Z986 20),Z7100,(R u20 Z986 20),(R u20 Z986 20)⟩,(R (R Z2342 u110 110) u125 125),Z3620,(R Z5393 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5477 u91 91) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1079,Z7163,Z1079,Z1079⟩,Z2454,Z3733⟩,⟨⟨(R u7 Z337 7),Z6273,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1280 121),Z7517,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2735,(R (R Z4111 u56 56) u120 120)⟩,⟨⟨Z646,(R Z6800 u68 68),Z646,Z646⟩,Z1770,Z3117,(R Z4628 u114 114)⟩,⟨⟨(R u76 Z802 76),Z6897,(R u76 Z802 76),(R u76 Z802 76)⟩,(R (R Z2053 u38 38) u56 56),Z3456,(R Z5253 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5574 u56 56) u114 114) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1114,Z7244,Z1114,Z1114⟩,(R (R Z2506 u110 110) u128 128),Z3780⟩,⟨⟨(R u1 Z389 1),(R Z6725 u68 68),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1469 u30 30),Z7584,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u126 Z2807 126),(R Z4259 u90 90)⟩,⟨⟨Z680,(R (R Z6829 u28 28) u68 68),Z680,Z680⟩,Z1836,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R Z4710 u56 56) u120 120)⟩,⟨⟨(R u65 Z856 65),Z6976,(R u65 Z856 65),(R u65 Z856 65)⟩,Z2196,Z3530,(R Z5299 u114 114)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R (R (R Z5695 u56 56) u100 100) u114 114) u120 120),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u7 Z1139 7),Z7326,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2632,Z3861⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R Z6746 u68 68),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨(R u126 Z1536 126),(R Z7633 u28 28),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u57 Z2939 57),(R (R Z4334 u91 91) u107 107)⟩,⟨⟨(R u7 Z714 7),(R Z6851 u68 68),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u102 (R u98 Z1957 98) 102),Z3352,(R (R Z4957 u91 91) u107 107)⟩,⟨⟨Z932,Z7048,Z932,Z932⟩,Z2295,Z3595,(R (R Z5346 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R (R Z5840 u56 56) u114 114) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),Z7427,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2666,(R Z3939 u107 107)⟩,⟨⟨(R u76 Z591 76),(R Z6774 u68 68),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1606,(R Z7752 u28 28),Z1606,Z1606⟩,(R u62 (R u57 Z2970 57) 62),(R Z4434 u107 107)⟩,⟨⟨(R u71 Z751 71),(R Z6879 u68 68),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u7 Z1996 7),Z3412,(R Z5204 u90 90)⟩,⟨⟨Z1032,Z7121,Z1032,Z1032⟩,(R u62 Z2351 62),Z3647,(R Z5399 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R Z5485 u56 56) u91 91) u120 120),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z1092,Z7189,Z1092,Z1092⟩,Z2469,Z3741⟩,⟨⟨(R u7 Z341 7),Z6639,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z7526 u28 28),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,Z2758,(R Z4192 u90 90)⟩,⟨⟨Z651,(R Z6806 u68 68),Z651,Z651⟩,Z1791,(R u62 (R u57 Z3130 57) 62),(R Z4650 u114 114)⟩,⟨⟨(R u1 Z814 1),Z6910,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u102 Z2071 102),Z3471,(R Z5278 u107 107)⟩⟩,⟨⟨⟨Z194,(R Z5594 u100 100),Z194,Z194⟩,⟨Z1119,Z7273,Z1119,Z1119⟩,(R u57 Z2518 57),Z3823⟩,⟨⟨(R u65 Z418 65),(R Z6730 u68 68),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1476,(R Z7592 u28 28),Z1476,Z1476⟩,(R (R Z2849 u56 56) u63 63),(R (R Z4266 u90 90) u100 100)⟩,⟨⟨Z686,(R Z6834 u68 68),Z686,Z686⟩,Z1871,(R u127 (R Z3263 u125 125) 127),(R (R Z4723 u56 56) u120 120)⟩,⟨⟨(R u20 Z877 20),(R Z6994 u28 28),(R u20 Z877 20),(R u20 Z877 20)⟩,Z2209,Z3563,Z5308⟩⟩,⟨⟨⟨(R u102 Z289 102),(R (R Z5796 u107 107) u114 114),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u7 Z1146 7),Z7340,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2644,Z3866⟩,⟨⟨(R Z515 u12 12),(R Z6751 u68 68),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1547 u90 90),(R Z7692 u28 28),(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R u57 Z2945 57),(R (R Z4347 u91 91) u114 114)⟩,⟨⟨(R u7 Z722 7),(R Z6864 u68 68),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u102 Z1966 102),Z3372,(R (R (R Z4999 u56 56) u100 100) u120 120)⟩,⟨⟨(R (R Z967 u84 84) u91 91),Z7066,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,Z2316,Z3611,(R (R Z5356 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R (R (R Z5854 u56 56) u114 114) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1222,Z7470,Z1222,Z1222⟩,(R u20 Z2675 20),(R Z4058 u90 90)⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R Z6780 u68 68),(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7778,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u57 Z3022 57),(R (R Z4459 u56 56) u120 120)⟩,⟨⟨(R Z779 u12 12),Z6884,(R Z779 u12 12),(R Z779 u12 12)⟩,(R u71 Z2012 71),Z3424,(R Z5215 u91 91)⟩,⟨⟨Z1053,(R Z7130 u28 28),Z1053,Z1053⟩,Z2402,Z3665,(R (R Z5406 u90 90) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5419 u91 91) u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1067,Z7152,Z1067,Z1067⟩,(R Z2427 u63 63),Z3691⟩,⟨⟨(R u71 Z330 71),(R (R Z5869 u56 56) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z7494,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R (R (R Z2713 u100 100) u114 114) u120 120),(R Z4087 u107 107)⟩,⟨⟨Z621,(R Z6789 u68 68),Z621,Z621⟩,⟨Z1640,Z7828,Z1640,Z1640⟩,(R u127 (R u121 Z3055 121) 127),(R (R (R Z4502 u56 56) u100 100) u120 120)⟩,⟨⟨(R u76 Z791 76),Z6889,(R u76 Z791 76),(R u76 Z791 76)⟩,(R u71 Z2021 71),Z3441,Z5227⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R (R Z5496 u56 56) u91 91) u114 114) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1105,Z7216,Z1105,Z1105⟩,Z2485,Z3760⟩,⟨⟨(R u71 Z363 71),(R Z6716 u68 68),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1361,Z7557,Z1361,Z1361⟩,(R Z2769 u125 125),Z4238⟩,⟨⟨Z663,(R Z6814 u68 68),Z663,Z663⟩,Z1823,(R (R u62 (R Z3194 u30 30) 62) u64 64),Z4666⟩,⟨⟨(R u65 Z843 65),Z6925,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u121 (R u106 Z2115 106) 121),Z3503,Z5287⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5650 u56 56) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1126,Z7285,Z1126,Z1126⟩,(R Z2581 u34 34),Z3835⟩,⟨⟨(R u65 Z428 65),(R (R Z6738 u28 28) u68 68),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1495 u125 125),Z7613,(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2864,(R (R Z4291 u90 90) u114 114)⟩,⟨⟨(R Z702 u110 110),(R (R Z6842 u28 28) u68 68),(R Z702 u110 110),(R Z702 u110 110)⟩,(R u102 Z1900 102),Z3326,(R (R Z4934 u56 56) u120 120)⟩,⟨⟨(R (R (R (R Z914 u66 66) u84 84) u90 90) u114 114),Z7018,(R (R (R (R Z914 u66 66) u84 84) u90 90) u114 114),(R (R (R (R Z914 u66 66) u84 84) u90 90) u114 114)⟩,Z2250,Z3570,(R (R Z5320 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1163 71),Z7380,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2649,Z3876⟩,⟨⟨(R u76 Z575 76),(R Z6760 u68 68),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1578 u63 63),Z7714,(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R u121 Z2956 121),(R Z4386 u107 107)⟩,⟨⟨(R u71 Z739 71),(R Z6869 u68 68),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u7 Z1984 7),Z3380,(R (R Z5054 u56 56) u120 120)⟩,⟨⟨(R u20 Z977 20),Z7088,(R u20 Z977 20),(R u20 Z977 20)⟩,Z2332,Z3617,(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R (R Z5451 u56 56) u91 91) u100 100) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1075,Z7156,Z1075,Z1075⟩,(R u127 Z2441 127),Z3722⟩,⟨⟨Z334,(R Z6003 u68 68),Z334,Z334⟩,⟨(R u57 Z1242 57),(R Z7512 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R (R (R Z2718 u84 84) u100 100) u114 114) u120 120),(R Z4098 u114 114)⟩,⟨⟨Z632,(R Z6795 u68 68),Z632,Z632⟩,Z1649,(R (R Z3094 u28 28) u64 64),(R (R (R Z4610 u56 56) u107 107) u120 120)⟩,⟨⟨Z798,Z6894,Z798,Z798⟩,Z2035,Z3449,(R (R Z5249 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5506 u56 56) u91 91) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1109,Z7224,Z1109,Z1109⟩,(R (R Z2501 u110 110) u128 128),Z3775⟩,⟨⟨(R u71 Z370 71),(R Z6720 u68 68),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z7578 u28 28),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,(R u62 Z2781 62),Z4246⟩,⟨⟨(R Z677 u30 30),(R Z6818 u68 68),(R Z677 u30 30),(R Z677 u30 30)⟩,Z1827,(R u127 Z3255 127),(R Z4686 u114 114)⟩,⟨⟨(R u65 Z851 65),Z6952,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u106 (R u98 Z2177 98) 106),Z3521,(R Z5292 u114 114)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5684 u56 56) u100 100) u120 120),Z247,Z247⟩,⟨(R u7 Z1132 7),Z7309,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2586 u34 34),Z3858⟩,⟨⟨Z440,(R Z6743 u68 68),Z440,Z440⟩,⟨(R Z1499 u125 125),Z7624,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u127 Z2869 127),(R Z4315 u91 91)⟩,⟨⟨(R u7 Z707 7),(R (R Z6846 u28 28) u68 68),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u102 Z1953 102),Z3339,(R (R Z4946 u90 90) u114 114)⟩,⟨⟨(R u20 Z922 20),Z7040,(R u20 Z922 20),(R u20 Z922 20)⟩,(R u106 (R u76 Z2281 76) 106),Z3589,(R Z5332 u90 90)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z5832 u56 56) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),(R Z7413 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2660,Z3881⟩,⟨⟨(R u76 Z584 76),(R Z6765 u68 68),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u127 Z1594 127),(R Z7749 u28 28),(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u121 Z2963 121),Z4408⟩,⟨⟨(R u71 Z746 71),(R Z6875 u68 68),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u7 Z1992 7),Z3386,(R (R Z5199 u90 90) u107 107)⟩,⟨⟨(R u20 Z989 20),Z7102,(R u20 Z989 20),(R u20 Z989 20)⟩,(R (R Z2344 u110 110) u125 125),Z3642,(R (R (R Z5394 u56 56) u90 90) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1082,Z7164,Z1082,Z1082⟩,Z2459,Z3735⟩,⟨⟨(R u7 Z338 7),Z6307,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1310 u28 28) u30 30),Z7518,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,Z2744,(R (R Z4112 u56 56) u120 120)⟩,⟨⟨Z647,(R Z6801 u68 68),Z647,Z647⟩,Z1773,(R (R Z3118 u122 122) u128 128),(R (R Z4640 u56 56) u120 120)⟩,⟨⟨(R u76 Z803 76),Z6898,(R u76 Z803 76),(R u76 Z803 76)⟩,(R (R Z2054 u38 38) u56 56),Z3458,(R Z5254 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5584 u56 56) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1115,Z7245,Z1115,Z1115⟩,Z2507,Z3783⟩,⟨⟨(R u1 Z392 1),(R Z6726 u68 68),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1470 u30 30),(R Z7588 u28 28),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u126 (R u102 Z2818 102) 126),(R Z4260 u90 90)⟩,⟨⟨Z681,(R Z6830 u68 68),Z681,Z681⟩,Z1837,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R Z4711 u56 56) u120 120)⟩,⟨⟨Z859,Z6985,Z859,Z859⟩,Z2198,Z3531,(R (R (R Z5300 u56 56) u114 114) u120 120)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R (R Z5702 u56 56) u100 100) u120 120),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u7 Z1141 7),Z7332,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2640,Z3862⟩,⟨⟨Z506,(R Z6747 u68 68),Z506,Z506⟩,⟨(R u126 Z1541 126),(R Z7650 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u57 Z2941 57),(R Z4339 u91 91)⟩,⟨⟨(R u7 Z716 7),(R Z6852 u68 68),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u102 Z1960 102),Z3353,(R (R (R Z4963 u56 56) u91 91) u120 120)⟩,⟨⟨Z943,Z7050,Z943,Z943⟩,Z2304,Z3596,(R (R (R Z5349 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5847 u56 56) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,Z7437,Z1182,Z1182⟩,Z2668,Z3947⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R Z6775 u68 68),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1614,(R Z7759 u28 28),Z1614,Z1614⟩,(R u62 (R u57 Z2972 57) 62),Z4439⟩,⟨⟨Z758,(R Z6880 u68 68),Z758,Z758⟩,(R u7 Z1997 7),Z3413,(R (R (R Z5205 u56 56) u90 90) u120 120)⟩,⟨⟨Z1044,Z7123,Z1044,Z1044⟩,(R u62 Z2358 62),Z3651,(R (R (R Z5400 u56 56) u90 90) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5486 u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1095,Z7195,Z1095,Z1095⟩,Z2472,Z3754⟩,⟨⟨(R u7 Z342 7),Z6675,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1352,(R Z7529 u28 28),Z1352,Z1352⟩,Z2761,(R Z4206 u100 100)⟩,⟨⟨Z652,(R Z6807 u68 68),Z652,Z652⟩,(R (R (R Z1813 u97 97) u100 100) u107 107),(R u62 (R u57 Z3131 57) 62),Z4654⟩,⟨⟨(R u1 Z817 1),Z6911,(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R Z2081 u100 100) u120 120),Z3472,(R Z5281 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5595 u56 56) u100 100) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1121,Z7274,Z1121,Z1121⟩,(R u121 Z2544 121),Z3824⟩,⟨⟨(R u65 Z421 65),(R Z6731 u68 68),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1479,(R Z7593 u28 28),Z1479,Z1479⟩,(R (R Z2850 u56 56) u63 63),(R (R Z4279 u90 90) u107 107)⟩,⟨⟨Z689,(R Z6835 u68 68),Z689,Z689⟩,(R Z1893 u38 38),Z3319,(R (R Z4724 u56 56) u120 120)⟩,⟨⟨(R u20 Z879 20),(R Z6999 u28 28),(R u20 Z879 20),(R u20 Z879 20)⟩,Z2210,Z3564,(R (R Z5310 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u102 Z293 102),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u7 Z1148 7),Z7347,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2645,Z3868⟩,⟨⟨(R Z518 u12 12),(R Z6753 u68 68),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1553,(R Z7693 u28 28),Z1553,Z1553⟩,(R u57 Z2946 57),(R (R (R Z4358 u56 56) u91 91) u120 120)⟩,⟨⟨(R u7 Z723 7),(R Z6865 u68 68),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u102 (R u98 Z1969 98) 102),Z3373,(R (R (R Z5026 u56 56) u107 107) u120 120)⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R Z7072 u28 28),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,Z2318,Z3613,(R (R (R (R Z5360 u56 56) u90 90) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R (R (R Z5857 u56 56) u114 114) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1229 u84 84),Z7471,(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2680,(R Z4059 u90 90)⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R Z6782 u68 68),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1633,Z7787,Z1633,Z1633⟩,(R u57 Z3032 57),Z4462⟩,⟨⟨(R Z780 u12 12),Z6885,(R Z780 u12 12),(R Z780 u12 12)⟩,(R u71 Z2013 71),Z3425,(R Z5218 u91 91)⟩,⟨⟨Z1054,(R Z7132 u28 28),Z1054,Z1054⟩,Z2412,Z3666,(R (R (R Z5409 u56 56) u90 90) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19376 ok19376)
