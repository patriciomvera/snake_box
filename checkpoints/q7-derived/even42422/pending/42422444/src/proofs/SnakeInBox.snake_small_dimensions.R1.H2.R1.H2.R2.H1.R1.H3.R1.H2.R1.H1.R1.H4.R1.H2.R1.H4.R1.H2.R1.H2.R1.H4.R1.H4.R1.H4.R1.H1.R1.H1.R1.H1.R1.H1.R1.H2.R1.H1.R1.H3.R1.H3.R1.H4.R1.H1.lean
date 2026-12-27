import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s28028 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539297) (lf 90117) (lf 90117)) (node (lf 12819095703) (lf 12885590080) (lf 12819095703) (lf 12819095703)) (node (lf 15235375299) (lf 1103509465611436106) (lf 15235375299) (lf 15235375299)) (node (lf 136355080093896) (lf 972886382974910512) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 9740205152082650513412) (lf 123151745089547) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 57727112241189) (lf 9372062984415078187066) (lf 57727112241189) (lf 57727112241189)) (node (lf 14698520779) (lf 8191020978444014092300) (lf 14698520779) (lf 14698520779)) (lf 8523817079)) (node (node (lf 3288473609) (lf 981894679258415176) (lf 3288473609) (lf 3288473609)) (node (lf 12819226791) (lf 1117015860944076896) (lf 12819226791) (lf 12819226791)) (node (lf 16711950553) (lf 8560081965106489327636) (lf 16711950553) (lf 16711950553)) (lf 1157564758855778496)) (node (node (lf 50031738724379) (lf 13690830888) (lf 50031738724379) (lf 50031738724379)) (node (lf 846779546229620890) (lf 1103509462792863776) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6778806307) (lf 8560036935707285307424) (lf 6778806307) (lf 6778806307)) (lf 3440941))) (node (node (node (lf 1335429) (lf 3441009) (lf 1335429) (lf 1335429)) (node (lf 15100813469) (lf 13690912844) (lf 15100813469) (lf 15100813469)) (node (lf 98530627489893313900199942) (lf 972859992011096072) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941677) (lf 1044946176573243466) (lf 1941677) (lf 1941677))) (node (node (lf 80999653353768227677749252) (lf 1144008871808172043) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 102815948431523) (lf 9372062987713613070400) (lf 102815948431523) (lf 102815948431523)) (node (lf 1062962225558880396) (lf 6493974566855176880140) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 206716307144808)) (node (node (lf 5570207763) (lf 123151745466379) (lf 5570207763) (lf 5570207763)) (node (lf 105564995961004) (lf 1103490769484300296) (lf 105564995961004) (lf 105564995961004)) (node (lf 120410684874907) (lf 8560081966206000955414) (lf 120410684874907) (lf 120410684874907)) (lf 3178765)) (node (node (lf 8043492070650799079562) (lf 981894675969933352) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691405487) (lf 101166210834470) (lf 106115691405487) (lf 106115691405487)) (node (lf 56631493189671) (lf 8191102056431446442020) (lf 56631493189671) (lf 56631493189671)) (lf 3350935))) (node (node (node (lf 2483101701) (lf 3391869) (lf 2483101701) (lf 2483101701)) (node (lf 11476967587) (lf 16643981398) (lf 11476967587) (lf 11476967587)) (node (lf 40136939708425) (lf 8560036922513145774088) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449944113) (lf 1071984269159415912) (lf 7449944113) (lf 7449944113))) (node (node (lf 7527046286980775231620) (lf 14630871130) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103915728511147) (lf 1035937872303800392) (lf 103915728511147) (lf 103915728511147)) (node (lf 14966972619) (lf 7453277316283856453644) (lf 14966972619) (lf 14966972619)) (lf 2105581)) (node (node (lf 85771907383428) (lf 837755296490520604) (lf 85771907383428) (lf 85771907383428)) (node (lf 16577405095) (lf 134704671064076) (lf 16577405095) (lf 16577405095)) (node (lf 69825364451415) (lf 7305631313796454940698) (lf 69825364451415) (lf 69825364451415)) (lf 3227927)) (node (node (lf 86322065875085) (lf 11543412780) (lf 86322065875085) (lf 86322065875085)) (node (lf 175926223028272) (lf 1103490772168654896) (lf 175926223028272) (lf 175926223028272)) (node (lf 127008828350631) (lf 8560081975002093977638) (lf 127008828350631) (lf 127008828350631)) (lf 3195211))) (node (node (node (lf 13221798021) (lf 10469212171) (lf 13221798021) (lf 13221798021)) (node (lf 11074289796) (lf 139654620758136) (lf 11074289796) (lf 11074289796)) (node (lf 128106595131529) (lf 999917873659625480) (lf 128106595131529) (lf 128106595131529)) (lf 2023669)) (node (node (lf 1302667) (lf 1144016568389681163) (lf 1302667) (lf 1302667)) (node (lf 3288719399) (lf 8265123241897275113548) (lf 3288719399) (lf 3288719399)) (node (lf 5839151171) (lf 8781541968785162420236) (lf 5839151171) (lf 5839151171)) (lf 141304358887647)) (node (node (lf 12416458901) (lf 8486403079600620503068) (lf 12416458901) (lf 12416458901)) (node (lf 16711688377) (lf 1103486372377247766) (lf 16711688377) (lf 16711688377)) (node (lf 1144036915530023070) (lf 891813891624452122) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3326241)) (node (node (lf 2214846487) (lf 1116987273641639980) (lf 2214846487) (lf 2214846487)) (node (lf 9445602264933595545776) (lf 134706147819630) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7047274569) (lf 7305703380186586021930) (lf 7047274569) (lf 7047274569)) (lf 3424599)))) (node (node (node (node (lf 155655) (lf 3457381) (lf 155655) (lf 155655)) (node (lf 35736342749213) (lf 136352327729216) (lf 35736342749213) (lf 35736342749213)) (node (lf 97926090784102505085681668) (lf 134705745428584) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040960171) (lf 1071975470382039088) (lf 16040960171) (lf 16040960171))) (node (node (lf 900799099506311300) (lf 136348502523944) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26940786647049) (lf 918839883811356736) (lf 26940786647049) (lf 26940786647049)) (node (lf 1679437) (lf 7010438364923710062604) (lf 1679437) (lf 1679437)) (lf 8523800663)) (node (node (lf 401425) (lf 981896874993221643) (lf 401425) (lf 401425)) (node (lf 26941189365801) (lf 134701181263908) (lf 26941189365801) (lf 26941189365801)) (node (lf 52232909905995) (lf 999917874464931860) (lf 52232909905995) (lf 52232909905995)) (lf 3260675)) (node (node (lf 85232590957989897410068490) (lf 15033172008) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12685107357) (lf 134702523777060) (lf 12685107357) (lf 12685107357)) (node (lf 1859779) (lf 8781442900588476366880) (lf 1859779) (lf 1859779)) (lf 3178801))) (node (node (node (lf 1335431) (lf 3506547) (lf 1335431) (lf 1335431)) (node (lf 15100813457) (lf 126457528238156) (lf 15100813457) (lf 15100813457)) (node (lf 98531217821735768159698950) (lf 6125039683181291503624) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449927727) (lf 1044957171689521246) (lf 7449927727) (lf 7449927727))) (node (node (lf 112709673787525) (lf 12885426187) (lf 112709673787525) (lf 112709673787525)) (node (lf 12550758563) (lf 918844281857867848) (lf 12550758563) (lf 12550758563)) (node (lf 1695823) (lf 8781370831999322030092) (lf 1695823) (lf 1695823)) (lf 141303956185273)) (node (node (lf 14161191059) (lf 139647037456470) (lf 14161191059) (lf 14161191059)) (node (lf 105564995944592) (lf 1103503963624030216) (lf 105564995944592) (lf 105564995944592)) (node (lf 990912328639266970) (lf 1044936278686892054) (lf 990912328639266970) (lf 990912328639266970)) (lf 3326221)) (node (node (lf 1286173) (lf 1117004865827602472) (lf 1286173) (lf 1286173)) (node (lf 12953575583) (lf 134704671277094) (lf 12953575583) (lf 12953575583)) (node (lf 108203214782563847118798886) (lf 7305703376888051138596) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3506497))) (node (node (node (lf 4630618117) (lf 3506557) (lf 4630618117) (lf 4630618117)) (node (lf 12013854883) (lf 126458467762266) (lf 12013854883) (lf 12013854883)) (node (lf 7047028805) (lf 8560081958509419560968) (lf 7047028805) (lf 7047028805)) (lf 958547)) (node (node (lf 90119) (lf 15436144742) (lf 90119) (lf 90119)) (node (lf 103915728511117) (lf 981894676641169480) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040845519) (lf 8781442889593360089100) (lf 16040845519) (lf 16040845519)) (lf 2007261)) (node (node (lf 10256777031044682629126) (lf 10469687324) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12013854871) (lf 1103512759985618956) (lf 12013854871) (lf 12013854871)) (node (lf 123710025195727) (lf 828753601236353050) (lf 123710025195727) (lf 123710025195727)) (lf 3162395)) (node (node (lf 88521223348365) (lf 11543543852) (lf 88521223348365) (lf 88521223348365)) (node (lf 175926222913568) (lf 118759067967536) (lf 175926222913568) (lf 175926222913568)) (node (lf 135805189808295) (lf 909828290939273254) (lf 135805189808295) (lf 135805189808295)) (lf 3457357))) (node (node (node (lf 188423) (lf 918820090991050763) (lf 188423) (lf 188423)) (node (lf 56628003282983) (lf 8043681238323460374586) (lf 56628003282983) (lf 56628003282983)) (node (lf 1044945627757707400) (lf 5682263784414951669772) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 2023651)) (node (node (lf 1433735) (lf 105558888153099) (lf 1433735) (lf 1433735)) (node (lf 4228243499) (lf 9372062994310682837068) (lf 4228243499) (lf 4228243499)) (node (lf 119860928987282) (lf 8781559983183671934988) (lf 119860928987282) (lf 119860928987282)) (lf 140203773386943)) (node (node (lf 14564139157) (lf 9371954881531346681884) (lf 14564139157) (lf 14564139157)) (node (lf 34638576050203) (lf 765696606900404250) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025212121) (lf 1071957876719599642) (lf 123710025212121) (lf 123710025212121)) (lf 3211559)) (node (node (lf 4228112411) (lf 9372062976718496792620) (lf 4228112411) (lf 4228112411)) (node (lf 9445602263833815416992) (lf 1103490773510832196) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7047258153) (lf 999900283755282474) (lf 7047258153) (lf 7047258153)) (lf 3440987)))) (node (node (node (node (lf 548875) (lf 3408231) (lf 548875) (lf 548875)) (node (lf 87046201075363972919820304) (lf 13422477384) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 918844288368394372) (lf 1103509466953613406) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040681643) (lf 891820490707484740) (lf 16040681643) (lf 16040681643))) (node (node (lf 352267) (lf 11543085067) (lf 352267) (lf 352267)) (node (lf 10920940892388331929636) (lf 105559827841088) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1495237412451287052) (lf 8781325796003048243212) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 2040055)) (node (node (lf 10805715081) (lf 1144026463994478603) (lf 10805715081) (lf 10805715081)) (node (lf 35737416605737) (lf 1103473177297993736) (lf 35737416605737) (lf 35737416605737)) (node (lf 12765696389844702937114) (lf 7305604289999667413014) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3482023)) (node (node (lf 102814874558611) (lf 17046683688) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564735) (lf 1103490771363348516) (lf 1564735) (lf 1564735)) (node (lf 13134604255219359170596) (lf 7305793446681575456800) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3391803))) (node (node (node (lf 1597579) (lf 3424633) (lf 1597579) (lf 1597579)) (node (lf 1335331) (lf 14630469716) (lf 1335331) (lf 1335331)) (node (lf 927851487757353094) (lf 6125057697579801018376) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16040911055) (lf 8560181070686570725444) (lf 16040911055) (lf 16040911055))) (node (node (lf 95118293049477) (lf 13690830859) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055131661) (lf 981894675970031688) (lf 26941055131661) (lf 26941055131661)) (node (lf 909391) (lf 7453232280287582666764) (lf 909391) (lf 909391)) (lf 9445854497302812360888)) (node (node (lf 12013756563) (lf 1144034160575987723) (lf 12013756563) (lf 12013756563)) (node (lf 1466515) (lf 1103463281961631756) (lf 1466515) (lf 1466515)) (node (lf 15101305037) (lf 972886381230080022) (lf 15101305037) (lf 15101305037)) (lf 3260687)) (node (node (lf 18143888187405) (lf 126450683117608) (lf 18143888187405) (lf 18143888187405)) (node (lf 17114325179) (lf 1103478677137915946) (lf 17114325179) (lf 17114325179)) (node (lf 135805726957799) (lf 118759605174308) (lf 135805726957799) (lf 135805726957799)) (lf 3227973))) (node (node (node (lf 10000343173) (lf 3408255) (lf 10000343173) (lf 10000343173)) (node (lf 8338730055520019054755) (lf 126458870415456) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119310502125765) (lf 1044936277747367944) (lf 119310502125765) (lf 119310502125765)) (lf 974931)) (node (node (lf 647199) (lf 16643981323) (lf 647199) (lf 647199)) (node (lf 6936768500368374268044) (lf 8486511190180933402696) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 794701) (lf 1044936278015803404) (lf 794701) (lf 794701)) (lf 1810621)) (node (node (lf 10805764245) (lf 136349911810076) (lf 10805764245) (lf 10805764245)) (node (lf 16577257623) (lf 134702523645972) (lf 16577257623) (lf 16577257623)) (node (lf 140202833862815) (lf 828755800259641370) (lf 140202833862815) (lf 140202833862815)) (lf 3326235)) (node (node (lf 6936696433977169445004) (lf 8043645201829859950636) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115691323553) (lf 1071953476592713776) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076843046387410583718) (lf 1071957877524906022) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3244369))) (node (node (node (lf 1237127) (lf 327691) (lf 1237127) (lf 1237127)) (node (lf 10847144907794660253702) (lf 918836585276473402) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 99739700883462732043010058) (lf 6272559594774731063308) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1859763)) (node (node (lf 1695919) (lf 105559827677195) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 1144050653250650196) (lf 7449600047) (lf 7449600047)) (node (lf 1531287650685190164) (lf 8781650055176219508748) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 1153061708313116862)) (node (node (lf 14564139145) (lf 94563771711528) (lf 14564139145) (lf 14564139145)) (node (lf 105016045559979) (lf 1103472079396962336) (lf 105016045559979) (lf 105016045559979)) (node (lf 1153045214564942040) (lf 8560172040397571784730) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3326247)) (node (node (lf 6375858207) (lf 12482953274) (lf 6375858207) (lf 6375858207)) (node (lf 13356277955) (lf 1103509465208782916) (lf 13356277955) (lf 13356277955)) (node (lf 8121032745) (lf 909828291610361904) (lf 8121032745) (lf 8121032745)) (lf 3277151)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953329823) (lf 126457259802696) (lf 12953329823) (lf 12953329823)) (node (lf 112163609419908) (lf 7231790284410349322248) (lf 112163609419908) (lf 112163609419908)) (node (lf 130857723052202) (lf 999907981276201030) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1400971) (lf 94563771711499) (lf 1400971) (lf 1400971)) (node (lf 10994466657705893576714) (lf 981890278594658368) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 121509793800333) (lf 7305604284502109274124) (lf 121509793800333) (lf 121509793800333)) (lf 2039929)) (node (node (lf 1204243) (lf 136348502523988) (lf 1204243) (lf 1204243)) (node (lf 91880723694654925561987088) (lf 134702523547656) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 121510733373595) (lf 828752501456273430) (lf 121510733373595) (lf 121510733373595)) (lf 3227913)) (node (node (lf 120407194820755) (lf 1008911876090232872) (lf 120407194820755) (lf 120407194820755)) (node (lf 11732696719620923932718) (lf 1103512761596231716) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 61029942616135) (lf 1071975469308297248) (lf 61029942616135) (lf 61029942616135)) (lf 3162431))) (node (node (node (lf 7158066364012550996100) (lf 3539321) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3422871587) (lf 14630469718) (lf 3422871587) (lf 3422871587)) (node (lf 1035941177349128326) (lf 8560027915313891016712) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 140203773452495) (lf 8560289158177139441734) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 6346382602072256233604) (lf 1106006) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11068262641749675245580) (lf 1117002666804412488) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6375989319) (lf 7453250294686092181516) (lf 6375989319) (lf 6375989319)) (lf 1007707)) (node (node (lf 1243008891726479364) (lf 1144037459110920203) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12416606375) (lf 1103473177566429196) (lf 12416606375) (lf 12416606375)) (node (lf 53332690034775) (lf 1044953870872936470) (lf 53332690034775) (lf 53332690034775)) (lf 3195157)) (node (node (lf 88521223397525) (lf 102266124582956) (lf 88521223397525) (lf 88521223397525)) (node (lf 17114325151) (lf 101166881923120) (lf 17114325151) (lf 17114325151)) (node (lf 135805324288167) (lf 8560289139485441769508) (lf 135805324288167) (lf 135805324288167)) (lf 3260743))) (node (node (node (lf 11074117765) (lf 3539327) (lf 11074117765) (lf 11074117765)) (node (lf 10773096719422698307588) (lf 16643981412) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 119310502125705) (lf 7453376393276635529224) (lf 119310502125705) (lf 119310502125705)) (lf 811091)) (node (node (lf 1187975) (lf 864793387331960843) (lf 1187975) (lf 1187975)) (node (lf 8707709974640019669132) (lf 1144024264971419720) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728595) (lf 7453376395475658784780) (lf 1728595) (lf 1728595)) (lf 14093884496544902529118)) (node (node (lf 14563942551) (lf 900805693153017884) (lf 14563942551) (lf 14563942551)) (node (lf 1107986675349635222) (lf 1103509461987557396) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1008928926708908190) (lf 828759098794573850) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3178785)) (node (node (lf 8117414155484147122316) (lf 9371810775139363586092) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115288670369) (lf 16443441336) (lf 106115288670369) (lf 106115288670369)) (node (lf 7047274597) (lf 8560181054193896308774) (lf 7047274597) (lf 7047274597)) (lf 3424597))) (node (node (node (lf 40134926016521) (lf 105557411561483) (lf 40134926016521) (lf 40134926016521)) (node (lf 15503581351) (lf 1144016568389910586) (lf 15503581351) (lf 15503581351)) (node (lf 120410416455883) (lf 7231790286609372577804) (lf 120410416455883) (lf 120410416455883)) (lf 958565)) (node (node (lf 2214731789) (lf 1144019866924613643) (lf 2214731789) (lf 2214731789)) (node (lf 16040468655) (lf 1144050653250650198) (lf 16040468655) (lf 16040468655)) (node (lf 12618104422856248672326) (lf 828750302298767380) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 17249067201)) (node (node (lf 972878684649324680) (lf 1116987273641295912) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 102816351084699) (lf 1103486373048336416) (lf 102816351084699) (lf 102816351084699)) (node (lf 1153045214564909216) (lf 8781650062872800903194) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3195179)) (node (node (lf 14966595743) (lf 136351925076026) (lf 14966595743) (lf 14966595743)) (node (lf 13624729795) (lf 1103503967784779846) (lf 13624729795) (lf 13624729795)) (node (lf 136355080093896) (lf 7305793455477668479024) (lf 136355080093896) (lf 136355080093896)) (lf 3408225))))) (node (node (node (node (node (lf 155653) (lf 3375461) (lf 155653) (lf 155653)) (node (lf 14966579351) (lf 119859653066816) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 1103512764146368586) (lf 1613893) (lf 1613893)) (node (lf 16644907208) (lf 8560181059691454447664) (lf 16644907208) (lf 16644907208))) (node (node (lf 9740205152083120300038) (lf 9328951336) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 26940786663433) (lf 7527172407557188288576) (lf 26940786663433) (lf 26940786663433)) (node (lf 14698537163) (lf 8559955859918876213260) (lf 14698537163) (lf 14698537163)) (lf 8121147495)) (node (node (lf 139273) (lf 109957874253835) (lf 139273) (lf 139273)) (node (lf 16040452263) (lf 9372063005305799114848) (lf 16040452263) (lf 16040452263)) (node (lf 16711885001) (lf 1044936278552674324) (lf 16711885001) (lf 16711885001)) (lf 3162371)) (node (node (lf 85231410240267290920763402) (lf 688168) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855786745484361882) (lf 1103473179177041956) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892579) (lf 828755800662294560) (lf 1892579) (lf 1892579)) (lf 3457325))) (node (node (node (lf 1597573) (lf 3457393) (lf 1597573) (lf 1597573)) (node (lf 106113677893777) (lf 119860458373196) (lf 106113677893777) (lf 106113677893777)) (node (lf 98531217785703672605851654) (lf 6272586614173472079880) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906480301) (lf 122060287705182) (lf 15906480301) (lf 15906480301))) (node (node (lf 81000833945388945089052676) (lf 12483354682) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11611234467) (lf 918844280784126024) (lf 11611234467) (lf 11611234467)) (node (lf 1062970472097464460) (lf 828750301761896460) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 141303956300009)) (node (node (lf 1812127763) (lf 6711590923) (lf 1812127763) (lf 1812127763)) (node (lf 97318457409680) (lf 891787501265010696) (lf 97318457409680) (lf 97318457409680)) (node (lf 999920078253867210) (lf 882806692101259286) (lf 999920078253867210) (lf 999920078253867210)) (lf 3195149)) (node (node (lf 8043618172539944263818) (lf 109957874253864) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691405471) (lf 1103489671985922086) (lf 106115691405471) (lf 106115691405471)) (node (lf 61029808136231) (lf 8560036937906308562980) (lf 61029808136231) (lf 61029808136231)) (lf 3408193))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (node (lf 12013838499) (lf 17046683734) (lf 12013838499) (lf 12013838499)) (node (lf 7047028807) (lf 828759097586614280) (lf 7047028807) (lf 7047028807)) (node (lf 909361) (lf 8781695136252470034526) (lf 909361) (lf 909361))) (node (node (lf 139275) (lf 15033491552) (lf 139275) (lf 139275)) (node (lf 97318390292621) (lf 1117002666804428872) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 972874285930905612) (lf 16040714443) (lf 16040714443)) (lf 2105565)) (node (node (lf 1252017190627065862) (lf 94568469331996) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 16577405079) (lf 999876090942701580) (lf 16577405079) (lf 16577405079)) (node (lf 69825364451407) (lf 7453205266386399789082) (lf 69825364451407) (lf 69825364451407)) (lf 3277079)) (node (node (lf 121506572230805) (lf 11543429164) (lf 121506572230805) (lf 121506572230805)) (node (lf 175926223028256) (lf 891809491497566256) (lf 175926223028256) (lf 175926223028256)) (node (lf 135805726941383) (lf 855785095410728998) (lf 135805726941383) (lf 135805726941383)) (lf 3244363))) (node (node (node (lf 7231862348606289805445) (lf 837755296490422283) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 94569074278532) (lf 7527172404258653405242) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107668906121) (lf 1044953869933412360) (lf 128107668906121) (lf 128107668906121)) (lf 2007267)) (node (node (lf 1433739) (lf 900825483422728203) (lf 1433739) (lf 1433739)) (node (lf 4228259887) (lf 9150593979034708475980) (lf 4228259887) (lf 4228259887)) (node (lf 5839151123) (lf 972888579582279692) (lf 5839151123) (lf 5839151123)) (lf 141304358887615)) (node (node (lf 14563942549) (lf 9150503880653881835548) (lf 14563942549) (lf 14563942549)) (node (lf 2039993) (lf 909809595953266710) (lf 2039993) (lf 2039993)) (node (lf 1843297) (lf 909828290133966874) (lf 1843297) (lf 1843297)) (lf 3195173)) (node (node (lf 4228128799) (lf 981879283478380588) (lf 4228128799) (lf 4228128799)) (node (lf 9445602264933595545760) (lf 134704671473726) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7047274537) (lf 8560081977201117233194) (lf 7047274537) (lf 7047274537)) (lf 3490135)))) (node (node (node (node (lf 548871) (lf 3506533) (lf 548871) (lf 548871)) (node (lf 53330676293661) (lf 139650862661696) (lf 53330676293661) (lf 53330676293661)) (node (lf 97926681079912863791333380) (lf 127557845344360) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906463915) (lf 891817192172601406) (lf 15906463915) (lf 15906463915))) (node (node (lf 1138699) (lf 136348770959400) (lf 1138699) (lf 1138699)) (node (lf 57727649128485) (lf 8486421113790339317824) (lf 57727649128485) (lf 57727649128485)) (node (lf 5167996997) (lf 7453160222693544607756) (lf 5167996997) (lf 5167996997)) (lf 7986798679)) (node (node (lf 9731940489) (lf 1008918473160097803) (lf 9731940489) (lf 9731940489)) (node (lf 35737416622121) (lf 1103458883646619656) (lf 35737416622121) (lf 35737416622121)) (node (lf 52232909840411) (lf 1044953870738718740) (lf 52232909840411) (lf 52232909840411)) (lf 3318163)) (node (node (lf 87421711769747) (lf 819240) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953559213) (lf 101166076616740) (lf 12953559213) (lf 12953559213)) (node (lf 1859747) (lf 909828290536620064) (lf 1859747) (lf 1859747)) (lf 3260721))) (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 15101075617) (lf 136353133035596) (lf 15101075617) (lf 15101075617)) (node (lf 113812943986883) (lf 7305631303900850290696) (lf 113812943986883) (lf 113812943986883)) (node (lf 8523735087) (lf 1071984267011932264) (lf 8523735087) (lf 8523735087))) (node (node (lf 95118293082253) (lf 13422362631) (lf 95118293082253) (lf 95118293082253)) (node (lf 6862972516324592599178) (lf 8486421118188385828936) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 647243) (lf 8560027917512914272268) (lf 647243) (lf 647243)) (lf 141303956054201)) (node (node (lf 10403111059) (lf 139646433148939) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 1103509461182251016) (lf 1466419) (lf 1466419)) (node (lf 15101305051) (lf 8191210135125922136086) (lf 15101305051) (lf 15101305051)) (lf 3162383)) (node (node (lf 18143888236565) (lf 136347495596072) (lf 18143888236565) (lf 18143888236565)) (node (lf 17114341567) (lf 1103503965637296166) (lf 17114341567) (lf 17114341567)) (node (lf 131407277777123) (lf 972874287541518372) (lf 131407277777123) (lf 131407277777123)) (lf 3522881))) (node (node (node (lf 4630683653) (lf 3539325) (lf 4630683653) (lf 4630683653)) (node (lf 15235080355) (lf 136354072559706) (lf 15235080355) (lf 15235080355)) (node (lf 4899512329) (lf 882806691161735176) (lf 4899512329) (lf 4899512329)) (lf 958515)) (node (node (lf 253963) (lf 15435874315) (lf 253963) (lf 253963)) (node (lf 130304007577741) (lf 8486484168583169130568) (lf 130304007577741) (lf 130304007577741)) (node (lf 647241) (lf 891813890684928012) (lf 647241) (lf 647241)) (lf 2007229)) (node (node (lf 1237139) (lf 119857237147676) (lf 1237139) (lf 1237139)) (node (lf 12819161239) (lf 1103472078591655956) (lf 12819161239) (lf 12819161239)) (node (lf 140202833862875) (lf 7305658335394219212826) (lf 140202833862875) (lf 140202833862875)) (lf 3195163)) (node (node (lf 103914654638221) (lf 136350985551916) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691421873) (lf 1103509463866605616) (lf 106115691421873) (lf 106115691421873)) (node (lf 9076870068535266394310) (lf 118759605190694) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3490125))) (node (node (node (lf 319495) (lf 85767678558219) (lf 319495) (lf 319495)) (node (lf 10846892702916925472774) (lf 900822186766958650) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1044953874296258696) (lf 5903624713299868942348) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 2023635)) (node (node (lf 1695879) (lf 981890277923356683) (lf 1695879) (lf 1695879)) (node (lf 7449468971) (lf 119853479051348) (lf 7449468971) (lf 7449468971)) (node (lf 1531287650685304900) (lf 999917873928060940) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 1153061708850118878)) (node (node (lf 12416458889) (lf 9372062967922403770396) (lf 12416458889) (lf 12416458889)) (node (lf 11585104751532957909034) (lf 1103490770692259866) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 141302345490649) (lf 7453340374375221149722) (lf 141302345490649) (lf 141302345490649)) (lf 3227943)) (node (node (lf 6375596059) (lf 109963645616186) (lf 6375596059) (lf 6375596059)) (node (lf 4765294659) (lf 134704671522884) (lf 4765294659) (lf 4765294659)) (node (lf 66527500738633) (lf 1044936280029069354) (lf 66527500738633) (lf 66527500738633)) (lf 3490139)))) (node (node (node (node (lf 286739) (lf 3424615) (lf 286739) (lf 286739)) (node (lf 10625756967207516225552) (lf 119860189937736) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 918844288368394372) (lf 1103512766159634536) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15235375275) (lf 118760410644548) (lf 15235375275) (lf 15235375275))) (node (node (lf 614411) (lf 837764092583575563) (lf 614411) (lf 614411)) (node (lf 10920940892388331913224) (lf 1035933474257272896) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 112713566560397) (lf 6272586616372495335436) (lf 112713566560397) (lf 112713566560397)) (lf 17114783975)) (node (node (lf 11879456905) (lf 5772050443) (lf 11879456905) (lf 11879456905)) (node (lf 3288703017) (lf 1103475376321282056) (lf 3288703017) (lf 3288703017)) (node (lf 12765696388194831515674) (lf 8191048005539336503318) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3383707)) (node (node (lf 120407060603027) (lf 1144016568389681192) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356244527) (lf 134704671260708) (lf 35738356244527) (lf 35738356244527)) (node (lf 13134604253569890156580) (lf 972886381901168672) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3473723))) (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (node (lf 2617548835) (lf 15033172052) (lf 2617548835) (lf 2617548835)) (node (lf 8486430125394151096454) (lf 6493992579054663139336) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911023) (lf 1044953873959944260) (lf 16040911023) (lf 16040911023))) (node (node (lf 112710479093893) (lf 13691347020) (lf 112710479093893) (lf 112710479093893)) (node (lf 24741897609229) (lf 1008916274136907848) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 828755799320117260) (lf 5302214727) (lf 5302214727)) (lf 9445854497302812229816)) (node (node (lf 14161240211) (lf 123152013983755) (lf 14161240211) (lf 14161240211)) (node (lf 12550824099) (lf 666609718919331852) (lf 12550824099) (lf 12550824099)) (node (lf 15101304989) (lf 8560181045397803286550) (lf 15101304989) (lf 15101304989)) (lf 3293455)) (node (node (lf 1279039888305635340) (lf 136347495727144) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 140200551866543) (lf 1103503965905731626) (lf 140200551866543) (lf 140200551866543)) (node (lf 131407277777095) (lf 1044936279626416164) (lf 131407277777095) (lf 131407277777095)) (lf 3162439))) (node (node (node (lf 11074084997) (lf 3441023) (lf 11074084997) (lf 11074084997)) (node (lf 1351717) (lf 136354475212896) (lf 1351717) (lf 1351717)) (node (lf 128106595147973) (lf 7305793433487435923464) (lf 128106595147973) (lf 128106595147973)) (lf 974899)) (node (node (lf 647215) (lf 16644137080) (lf 647215) (lf 647215)) (node (lf 8707709976289488486564) (lf 9150593976835685220424) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 794697) (lf 7305766414088694906892) (lf 794697) (lf 794697)) (lf 1153055660864929980)) (node (node (lf 14563860629) (lf 139648446742556) (lf 14563860629) (lf 14563860629)) (node (lf 855785096216887446) (lf 1103486372243030036) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 140202699612367) (lf 7453250302382673575962) (lf 140202699612367) (lf 140202699612367)) (lf 3375389)) (node (node (lf 8117288054694580748428) (lf 8265006130714777223212) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 141300197744817) (lf 134703329247300) (lf 141300197744817) (lf 141300197744817)) (node (lf 9076870068535266164902) (lf 7305793449980110340134) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3260753))) (node (node (node (lf 1368199) (lf 102263641554984) (lf 1368199) (lf 1368199)) (node (lf 10847144907794593103878) (lf 9371864826031473524794) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12175202411205714526218) (lf 6493920523659648335884) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 1728691)) (node (node (lf 7600842271574581133446) (lf 1035933476472012864) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702699) (lf 1117012562409111638) (lf 11879702699) (lf 11879702699)) (node (lf 47834326425623) (lf 8781695091172493295628) (lf 47834326425623) (lf 47834326425623)) (lf 1148553160883421374)) (node (node (lf 828750302433935496) (lf 1008900880973791272) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 105015911276715) (lf 1103478676466827296) (lf 105015911276715) (lf 105015911276715)) (node (lf 1013431976714764448) (lf 7453376403172240179226) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3457321)) (node (node (lf 10805829787) (lf 119859250413626) (lf 10805829787) (lf 10805829787)) (node (lf 13624713411) (lf 1103512763743715396) (lf 13624713411) (lf 13624713411)) (node (lf 7047028777) (lf 118759605272624) (lf 7047028777) (lf 7047028777)) (lf 3318163)))) (node (node (node (node (lf 1106053) (lf 3309935) (lf 1106053) (lf 1106053)) (node (lf 123708011454623) (lf 136352864600136) (lf 123708011454623) (lf 123708011454623)) (node (lf 1630279) (lf 7305577260705321746440) (lf 1630279) (lf 1630279)) (node (lf 129757540335786) (lf 1044943977549987910) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1663115) (lf 981879282806915083) (lf 1663115) (lf 1663115)) (node (lf 10994520702000933650442) (lf 8486484164185122619456) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 130305886822541) (lf 7453178237092054122508) (lf 130305886822541) (lf 130305886822541)) (lf 1693419988264583272)) (node (node (lf 1543675923) (lf 139647037456468) (lf 1543675923) (lf 1543675923)) (node (lf 106114751783085) (lf 1103486371437723656) (lf 106114751783085) (lf 106114751783085)) (node (lf 122610245066955) (lf 828753600967917590) (lf 122610245066955) (lf 122610245066955)) (lf 3260681)) (node (node (lf 120409073901723) (lf 105559827677224) (lf 120409073901723) (lf 120409073901723)) (node (lf 11732696719620923834398) (lf 1103478676869480486) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 61029942616103) (lf 8781695102167609573408) (lf 61029942616103) (lf 61029942616103)) (lf 3244351))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 6644097059) (lf 15033172054) (lf 6644097059) (lf 6644097059)) (node (lf 1646665) (lf 6494001586253917896712) (lf 1646665) (lf 1646665)) (node (lf 140203773452463) (lf 8781650087062056714310) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7526974222789667537028) (lf 704523) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1351106279510458380) (lf 981894675970048072) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449731143) (lf 8191120057635816423436) (lf 7449731143) (lf 7449731143)) (lf 1007675)) (node (node (lf 10182981046450943836164) (lf 136348770959460) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12819308711) (lf 1103478675124649996) (lf 12819308711) (lf 12819308711)) (node (lf 69825498701915) (lf 8560289131788860375062) (lf 69825498701915) (lf 69825498701915)) (lf 3227925)) (node (node (lf 88521223397517) (lf 105564659515436) (lf 88521223397517) (lf 88521223397517)) (node (lf 9371810785588751483038) (lf 1103486374122078256) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 128108608413863) (lf 828755801064947750) (lf 128108608413863) (lf 128108608413863)) (lf 3293511))) (node (node (node (lf 13221601413) (lf 9060024331) (lf 13221601413) (lf 13221601413)) (node (lf 88255274378863047984037892) (lf 17046683748) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128106595147913) (lf 972886380290555912) (lf 128106595147913) (lf 128106595147913)) (lf 811059)) (node (node (lf 1302673) (lf 918836583665713163) (lf 1302673) (lf 1302673)) (node (lf 8707709976289488437388) (lf 9150620998433449492552) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839167571) (lf 972886380558991372) (lf 5839167571) (lf 5839167571)) (lf 14093884496544902529086)) (node (node (lf 12416376969) (lf 8043681221830785957916) (lf 12416376969) (lf 12416376969)) (node (lf 1107989974287171734) (lf 1103472078725873686) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1144037465621479582) (lf 7305703371390492999706) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3211553)) (node (node (lf 8117414157133615890572) (lf 8043681230626878980140) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 141300197695665) (lf 14497022075) (lf 141300197695665) (lf 141300197695665)) (node (lf 66527500755045) (lf 999917875672891430) (lf 66527500755045) (lf 66527500755045)) (lf 3473749))) (node (node (node (lf 9740061023700435124228) (lf 109960223064104) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1035923583015338118) (lf 981886980059775034) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893214411) (lf 7305577262904345001996) (lf 13893214411) (lf 13893214411)) (lf 958549)) (node (node (lf 3288473613) (lf 109960223178824) (lf 3288473613) (lf 3288473613)) (node (lf 11745452199) (lf 9150593986731289870426) (lf 11745452199) (lf 11745452199)) (node (lf 12618104422856248672278) (lf 8560027921910960783380) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 17249018081)) (node (node (lf 972878685320429704) (lf 1144008871808172072) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 855787295844221098) (lf 1103489671583268896) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1153045214430691488) (lf 6125057710773940551712) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3244331)) (node (node (lf 10671579287) (lf 139650460008506) (lf 10671579287) (lf 10671579287)) (node (lf 14161600707) (lf 1103509465343000646) (lf 14161600707) (lf 14161600707)) (node (lf 16644907238) (lf 972885283463266352) (lf 16644907238) (lf 16644907238)) (lf 3440993))))) (node (node (node (node (node (lf 286725) (lf 3391845) (lf 286725) (lf 286725)) (node (lf 14966841503) (lf 123158187999296) (lf 14966841503) (lf 14966841503)) (node (lf 55531042054213) (lf 122060287156318) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040960227) (lf 999917876343980080) (lf 16040960227) (lf 16040960227))) (node (node (lf 9731907717) (lf 126452897726504) (lf 9731907717) (lf 9731907717)) (node (lf 57727649128487) (lf 8043681241621995257920) (lf 57727649128487) (lf 57727649128487)) (node (lf 14698504387) (lf 8781316788803793485836) (lf 14698504387) (lf 14698504387)) (lf 8121147479)) (node (node (lf 3288604689) (lf 1144024265575612488) (lf 3288604689) (lf 3288604689)) (node (lf 16040583343) (lf 1117019159478976612) (lf 16040583343) (lf 16040583343)) (node (lf 136354476007624) (lf 7305793440084505690132) (lf 136354476007624) (lf 136354476007624)) (lf 3187075)) (node (node (lf 85232590831888008332066826) (lf 704552) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953559227) (lf 1103478676735262756) (lf 12953559227) (lf 12953559227)) (node (lf 15504007363) (lf 972874287273082912) (lf 15504007363) (lf 15504007363)) (lf 3506477))) (node (node (node (lf 1138823) (lf 3482023) (lf 1138823) (lf 1138823)) (node (lf 123708011454621) (lf 123158993305676) (lf 123708011454621) (lf 123708011454621)) (node (lf 98531217821732469624815622) (lf 7305604282303086018568) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1957999) (lf 127557845844072) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017446539126980612) (lf 12482723851) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550774955) (lf 918844280918343752) (lf 12550774955) (lf 12550774955)) (node (lf 8707854107422429315212) (lf 7305631306099873546252) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 141303956299993)) (node (node (lf 10403094675) (lf 126452897726550) (lf 10403094675) (lf 10403094675)) (node (lf 864788446912544912) (lf 1103492968507588616) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 999920078253867162) (lf 891813891356016662) (lf 999920078253867162) (lf 999920078253867162)) (lf 3244301)) (node (node (lf 8043618171440365453450) (lf 1117002666804314152) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 140200686117051) (lf 1103490771497566246) (lf 140200686117051) (lf 140200686117051)) (node (lf 65427854647335) (lf 8560054952304818077732) (lf 65427854647335) (lf 65427854647335)) (lf 3440961))) (node (node (node (lf 1409392645) (lf 3441021) (lf 1409392645) (lf 1409392645)) (node (lf 15235063971) (lf 123159932829786) (lf 15235063971) (lf 15235063971)) (node (lf 4899528713) (lf 7305703361494888349704) (lf 4899528713) (lf 4899528713)) (lf 860209)) (node (node (lf 385041) (lf 15033524320) (lf 385041) (lf 385041)) (node (lf 95119232770189) (lf 1144024264971305032) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972615) (lf 8191147079233580695564) (lf 14966972615) (lf 14966972615)) (lf 2105533)) (node (node (lf 10256777031044682629126) (lf 109961632350236) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12819259559) (lf 1103503963892465676) (lf 12819259559) (lf 12819259559)) (node (lf 105784551419033653416149022) (lf 7453223280784909303834) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3293463)) (node (node (lf 103914386186381) (lf 119858310889516) (lf 103914386186381) (lf 103914386186381)) (node (lf 1441187619047604256) (lf 1103492971191943216) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 135805726941351) (lf 882806693175001126) (lf 135805726941351) (lf 135805726941351)) (lf 3342667))) (node (node (node (lf 1105927) (lf 864776894657298443) (lf 1105927) (lf 1105927)) (node (lf 11544076420) (lf 900822185693216826) (lf 11544076420) (lf 11544076420)) (node (lf 1044953874296258756) (lf 8560289124092278980616) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 2007251)) (node (node (lf 1695883) (lf 918839882200645639) (lf 1695883) (lf 1695883)) (node (lf 7449485359) (lf 9371954907919625748556) (lf 7449485359) (lf 7449485359)) (node (lf 14698569923) (lf 8191264172823892541452) (lf 14698569923) (lf 14698569923)) (lf 140204310388959)) (node (node (lf 12416360585) (lf 1116978477548601372) (lf 12416360585) (lf 12416360585)) (node (lf 16711688377) (lf 134704671146006) (lf 16711688377) (lf 16711688377)) (node (lf 6510338081) (lf 999900282681540634) (lf 6510338081) (lf 6510338081)) (lf 3309861)) (node (node (lf 6375612447) (lf 9150593961442522431532) (lf 6375612447) (lf 6375612447)) (node (lf 9445602264933595480224) (lf 118760007491646) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8121032805) (lf 909828291207708714) (lf 8121032805) (lf 8121032805)) (lf 3359067)))) (node (node (node (node (lf 155659) (lf 3539301) (lf 155659) (lf 155659)) (node (lf 10625612834976808796176) (lf 112163608428616) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 112713432342661) (lf 134706148081774) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040878283) (lf 909831590682116158) (lf 16040878283) (lf 16040878283))) (node (node (lf 106507) (lf 139647037456424) (lf 106507) (lf 106507)) (node (lf 57727112224777) (lf 9150503900445091135552) (lf 57727112224777) (lf 57727112224777)) (node (lf 5167996941) (lf 8191029985643268849676) (lf 5167996941) (lf 5167996941)) (lf 17114800375)) (node (node (lf 10805715085) (lf 112156897542155) (lf 10805715085) (lf 10805715085)) (node (lf 3288719401) (lf 1103469878763061256) (lf 3288719401) (lf 3288719401)) (node (lf 12765696389844703002698) (lf 6272586621870053474326) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3350935)) (node (node (lf 102815008792731) (lf 15435874344) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953559197) (lf 1103486373316771876) (lf 12953559197) (lf 12953559197)) (node (lf 57731139018789) (lf 1044936279357980704) (lf 57731139018789) (lf 57731139018789)) (lf 3309873))) (node (node (node (lf 1204363) (lf 3375481) (lf 1204363) (lf 1204363)) (node (lf 123708011454609) (lf 139651667968076) (lf 123708011454609) (lf 123708011454609)) (node (lf 127007083520195) (lf 972865489569316872) (lf 127007083520195) (lf 127007083520195)) (node (lf 13503584176538181550126) (lf 1044953873557291070) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 112710479126669) (lf 13422878792) (lf 112710479126669) (lf 112710479126669)) (node (lf 1417261) (lf 9150503904843137646664) (lf 1417261) (lf 1417261)) (node (lf 647239) (lf 6272640659568023879692) (lf 647239) (lf 647239)) (lf 136904835801273)) (node (node (lf 12013723795) (lf 1008926169741606923) (lf 12013723795) (lf 12013723795)) (node (lf 1532083) (lf 1103512759717183496) (lf 1532083) (lf 1532083)) (node (lf 14832853197) (lf 7305793441184017317910) (lf 14832853197) (lf 14832853197)) (lf 3211535)) (node (node (lf 18143888236557) (lf 123152013983784) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819325103) (lf 1103509463195516966) (lf 12819325103) (lf 12819325103)) (node (lf 128108608643271) (lf 8560081973902582349860) (lf 128108608643271) (lf 128108608643271)) (lf 3547567))) (node (node (node (lf 4630814725) (lf 3359103) (lf 4630814725) (lf 4630814725)) (node (lf 12013887651) (lf 139652607492186) (lf 12013887651) (lf 12013887651)) (node (lf 57729259970569) (lf 891813890416492552) (lf 57729259970569) (lf 57729259970569)) (lf 1007735)) (node (node (lf 385035) (lf 16643981319) (lf 385035) (lf 385035)) (node (lf 103915460010125) (lf 9150566955237920948296) (lf 103915460010125) (lf 103915460010125)) (node (lf 794703) (lf 909828289194442764) (lf 794703) (lf 794703)) (lf 1941725)) (node (node (lf 1302679) (lf 123155772080156) (lf 1302679) (lf 1302679)) (node (lf 16577454247) (lf 1103473178103300116) (lf 16577454247) (lf 16577454247)) (node (lf 123710025195679) (lf 7453232287984164061210) (lf 123710025195679) (lf 123710025195679)) (lf 3244315)) (node (node (lf 121506840682637) (lf 139649520484396) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691389105) (lf 1044931878828441648) (lf 106115691389105) (lf 106115691389105)) (node (lf 9076870068535266394278) (lf 999900283486847014) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3178833))) (node (node (node (lf 581639) (lf 94560953106443) (lf 581639) (lf 581639)) (node (lf 88859811084653856798556166) (lf 8486403096093294919738) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1044953874296242312) (lf 6051198665889813790732) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 2023603)) (node (node (lf 1433759) (lf 1008911878707740736) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 1035947767908483156) (lf 4228243495) (lf 4228243495)) (node (lf 1531287650685304852) (lf 1044953870201847820) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 1153061708850118846)) (node (node (lf 14563942537) (lf 918828887084204072) (lf 14563942537) (lf 14563942537)) (node (lf 11585104751532957909018) (lf 909811794976522266) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123710025179297) (lf 8191210137324945391642) (lf 123710025179297) (lf 123710025179297)) (lf 3260711)) (node (node (lf 4228112407) (lf 112162668904506) (lf 4228112407) (lf 4228112407)) (node (lf 5033730115) (lf 118760410144836) (lf 5033730115) (lf 5033730115)) (node (lf 66527500738601) (lf 882806693846089776) (lf 66527500738601) (lf 66527500738601)) (lf 3162463)))) (node (node (node (node (lf 548883) (lf 3457383) (lf 548883) (lf 548883)) (node (lf 10805829789) (lf 123158724870216) (lf 10805829789) (lf 10805829789)) (node (lf 109964384813188) (lf 5460866824533992112136) (lf 109964384813188) (lf 109964384813188)) (node (lf 130857723248842) (lf 1044942878038360132) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1155211) (lf 864785690750451723) (lf 1155211) (lf 1155211)) (node (lf 1400875) (lf 981890277923536960) (lf 1400875) (lf 1400875)) (node (lf 121509793849485) (lf 828747003226963980) (lf 121509793849485) (lf 121509793849485)) (lf 2089207)) (node (node (lf 11879587985) (lf 119852807913483) (lf 11879587985) (lf 11879587985)) (node (lf 4362477613) (lf 1103478674856214536) (lf 4362477613) (lf 4362477613)) (node (lf 122610379350171) (lf 8559982887014198624278) (lf 122610379350171) (lf 122610379350171)) (lf 3178761)) (node (node (lf 120409073885339) (lf 105558888153128) (lf 120409073885339) (lf 120409073885339)) (node (lf 69823350956091) (lf 1103503965503078436) (lf 69823350956091) (lf 69823350956091)) (node (lf 13134604255219358924836) (lf 999917875270238240) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3506491))) (node (node (node (lf 1597587) (lf 3473785) (lf 1597587) (lf 1597587)) (node (lf 2885984291) (lf 16643981396) (lf 2885984291) (lf 2885984291)) (node (lf 1035937878814244998) (lf 828752500516749320) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 17114718415) (lf 999917877820375110) (lf 17114718415) (lf 17114718415))) (node (node (lf 112711552835717) (lf 1106004) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055082509) (lf 109957874352200) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 7010528436916257636364) (lf 6375989323) (lf 6375989323)) (lf 9187586568371679461560)) (node (node (lf 7748434236364146507923) (lf 1117015860944044039) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 1103469879031496716) (lf 12550824083) (lf 12550824083)) (node (lf 14832738461) (lf 8560199059796312801302) (lf 14832738461) (lf 14832738461)) (lf 3326223)) (node (node (lf 1279038238836817932) (lf 139646433263656) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 140200551866527) (lf 1103509463463952426) (lf 140200551866527) (lf 140200551866527)) (node (lf 131407277777063) (lf 972886382169604132) (lf 131407277777063) (lf 131407277777063)) (lf 3211591))) (node (node (node (lf 13221568645) (lf 3473791) (lf 13221568645) (lf 13221568645)) (node (lf 55528088969251) (lf 139653010145376) (lf 55528088969251) (lf 55528088969251)) (node (lf 110514274869385) (lf 972885280778911752) (lf 110514274869385) (lf 110514274869385)) (lf 1007715)) (node (node (lf 81605370723245044590002182) (lf 17046757502) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8707655931444491223180) (lf 1035937872303915080) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 794641) (lf 7453340366678639755276) (lf 794641) (lf 794641)) (lf 2089087)) (node (node (lf 10805764233) (lf 7379562406379015110684) (lf 10805764233) (lf 10805764233)) (node (lf 1107989974287270054) (lf 909808496441638932) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 140202699612319) (lf 972870988335497242) (lf 140202699612319) (lf 140202699612319)) (lf 3490077)) (node (node (lf 8117414157133615939732) (lf 864785693166534700) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115557171377) (lf 134703463465030) (lf 106115557171377) (lf 106115557171377)) (node (lf 9076870067985174806694) (lf 972886382303821862) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342673))) (node (node (node (lf 1630343) (lf 102258474024971) (lf 1630343) (lf 1630343)) (node (lf 11745419427) (lf 102261292957754) (lf 11745419427) (lf 11745419427)) (node (lf 12175256455500821782538) (lf 828743704692031500) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 1108019663920054450)) (node (node (lf 1187857) (lf 1116998269764829248) (lf 1187857) (lf 1187857)) (node (lf 11879702695) (lf 1117015860944044118) (lf 11879702695) (lf 11879702695)) (node (lf 52232641372183) (lf 8559964871516177481748) (lf 52232641372183) (lf 52232641372183)) (lf 17249067257)) (node (node (lf 972865490509791368) (lf 94564711235624) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 105015911276699) (lf 792721503602212896) (lf 105015911276699) (lf 105015911276699)) (node (lf 9445746397716005191840) (lf 972888580521803802) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3522857)) (node (node (lf 10805829783) (lf 123157785346106) (lf 10805829783) (lf 10805829783)) (node (lf 14161584323) (lf 134704671539270) (lf 14161584323) (lf 14161584323)) (node (lf 66527500509225) (lf 1044936280431722544) (lf 66527500509225) (lf 66527500509225)) (lf 3342687)))) (node (node (node (node (lf 1138821) (lf 3375473) (lf 1138821) (lf 1138821)) (node (lf 10805813393) (lf 139651399532616) (lf 10805813393) (lf 10805813393)) (node (lf 56630687899719) (lf 972858892499451912) (lf 56630687899719) (lf 56630687899719)) (node (lf 130857051963562) (lf 1071965575314260038) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1155085) (lf 1008900880973791243) (lf 1155085) (lf 1155085)) (node (lf 102816082665643) (lf 1035933474257403968) (lf 102816082665643) (lf 102816082665643)) (node (lf 1062970472097464516) (lf 8191048000041778364428) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1693419988264583272)) (node (node (lf 1812111379) (lf 119852807929867) (lf 1812111379) (lf 1812111379)) (node (lf 106114751766673) (lf 1103489669972656136) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610245066907) (lf 8191102048734865047574) (lf 122610245066907) (lf 122610245066907)) (lf 3293449)) (node (node (lf 120409073868947) (lf 1116998268757737512) (lf 120409073868947) (lf 120409073868947)) (node (lf 11732696719070832476190) (lf 101166210785318) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 57731273252903) (lf 6494001601647080685604) (lf 57731273252903) (lf 57731273252903)) (lf 3277119))) (node (node (node (lf 872488965) (lf 3219847) (lf 872488965) (lf 872488965)) (node (lf 3422904355) (lf 819286) (lf 3422904355) (lf 3422904355)) (node (lf 4899528773) (lf 828753600028393480) (lf 4899528773) (lf 4899528773)) (node (lf 1144045712428351662) (lf 1044953874362597450) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 7527046280383705464964) (lf 14630838362) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1351106279510409228) (lf 1008916274136924232) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449862223) (lf 8560054939110678544396) (lf 7449862223) (lf 7449862223)) (lf 25502367860)) (node (node (lf 10537312403) (lf 1144050653854679160) (lf 10537312403) (lf 10537312403)) (node (lf 12819308695) (lf 134702523580428) (lf 12819308695) (lf 12819308695)) (node (lf 69825498701911) (lf 6272613645666841002010) (lf 69825498701911) (lf 69825498701911)) (lf 3162391)) (node (node (lf 103914654638235) (lf 109962706092076) (lf 103914654638235) (lf 103914654638235)) (node (lf 1581121) (lf 1103489672657010736) (lf 1581121) (lf 1581121)) (node (lf 131407143526599) (lf 828759099599880230) (lf 131407143526599) (lf 131407143526599)) (lf 3342663))) (node (node (node (lf 11074183301) (lf 136348502523915) (lf 11074183301) (lf 11074183301)) (node (lf 94569074278532) (lf 136354877866086) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107668906181) (lf 8191246156226359771144) (lf 128107668906181) (lf 128107668906181)) (lf 679987)) (node (node (lf 1433745) (lf 102260353220619) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 112156897607756) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 8191246158425383026700) (lf 6107603027) (lf 6107603027)) (lf 14093884496544902398014)) (node (node (lf 14563860617) (lf 8265042150715703230492) (lf 14563860617) (lf 14563860617)) (node (lf 1107989973884518550) (lf 1103478675795738646) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 9371954918371161129118) (lf 7453277323980437848090) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3244321)) (node (node (lf 1302559) (lf 981879282807242796) (lf 1302559) (lf 1302559)) (node (lf 141300197630113) (lf 134705074077790) (lf 141300197630113) (lf 141300197630113)) (node (lf 57731273498665) (lf 8560289140584953397286) (lf 57731273498665) (lf 57731273498665)) (lf 3490133))) (node (node (node (lf 9740205138888510980100) (lf 5771689995) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26940786663461) (lf 1008908577824047162) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410282221763) (lf 7453151215494289850380) (lf 120410282221763) (lf 120410282221763)) (lf 2040053)) (node (node (lf 139277) (lf 981894675969933319) (lf 139277) (lf 139277)) (node (lf 12819226795) (lf 1117012562409193562) (lf 12819226795) (lf 12819226795)) (node (lf 136904298930377) (lf 828753600833699860) (lf 136904298930377) (lf 136904298930377)) (lf 17249018049)) (node (node (lf 972878685320413320) (lf 12885426216) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 855787295844221082) (lf 909815093511405600) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1859683) (lf 8560027928508030550048) (lf 1859683) (lf 1859683)) (lf 3309867)) (node (node (lf 12819095707) (lf 109964048269376) (lf 12819095707) (lf 12819095707)) (node (lf 15235342531) (lf 1103512763877933126) (lf 15235342531) (lf 15235342531)) (node (lf 15638249672) (lf 8560172052492199690288) (lf 15638249672) (lf 15638249672)) (lf 3490145))))) (node (node (node (node (node (lf 548869) (lf 3424613) (lf 548869) (lf 548869)) (node (lf 1318945) (lf 12885721152) (lf 1318945) (lf 1318945)) (node (lf 55531042086981) (lf 134705074339934) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040960203) (lf 1044953872617766960) (lf 16040960203) (lf 16040960203))) (node (node (lf 13490069641) (lf 126453166161960) (lf 13490069641) (lf 13490069641)) (node (lf 57727112241161) (lf 8265042170506912530496) (lf 57727112241161) (lf 57727112241161)) (node (lf 8043708269824413548682) (lf 6272568601973985820684) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8523800679)) (node (node (lf 270353) (lf 112155958018059) (lf 270353) (lf 270353)) (node (lf 1450033) (lf 1144050653250650212) (lf 1450033) (lf 1450033)) (node (lf 1794139) (lf 972886381095862292) (lf 1794139) (lf 1794139)) (lf 3227907)) (node (node (lf 85232590957989897477251082) (lf 14630469672) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12685107373) (lf 792723702625468452) (lf 12685107373) (lf 12685107373)) (node (lf 15504007331) (lf 8560081971703559094304) (lf 15504007331) (lf 15504007331)) (lf 3522861))) (node (node (node (lf 1204359) (lf 3359091) (lf 1204359) (lf 1204359)) (node (lf 12953329809) (lf 13691027532) (lf 12953329809) (lf 12953329809)) (node (lf 98531217821735768226848774) (lf 6051252706886319079432) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8523735143) (lf 130856380727406) (lf 8523735143) (lf 8523735143))) (node (node (lf 95117487743109) (lf 12886007872) (lf 95117487743109) (lf 95117487743109)) (node (lf 12550791339) (lf 8043699260418551283784) (lf 12550791339) (lf 12550791339)) (node (lf 1062970472097415308) (lf 7453205258689818394636) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 141303956185305)) (node (node (lf 12013707411) (lf 136348502523990) (lf 12013707411) (lf 12013707411)) (node (lf 105564995960976) (lf 134704671031304) (lf 105564995960976) (lf 105564995960976)) (node (lf 999920078253801626) (lf 118759605059606) (lf 999920078253801626) (lf 999920078253801626)) (lf 3260685)) (node (node (lf 8043618172539877081226) (lf 112156897542184) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953575599) (lf 1103492970520854566) (lf 12953575599) (lf 12953575599)) (node (lf 108203214782563847118798918) (lf 828759099465662500) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473729))) (node (node (node (lf 2483134469) (lf 3473789) (lf 2483134469) (lf 2483134469)) (node (lf 11476983971) (lf 14630551642) (lf 11476983971) (lf 11476983971)) (node (lf 57729259986953) (lf 972874285662470152) (lf 57729259986953) (lf 57729259986953)) (lf 202317522337840)) (node (node (lf 647185) (lf 819211) (lf 647185) (lf 647185)) (node (lf 97318390243469) (lf 8265123239698251857992) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 8560081960708442816524) (lf 16040714439) (lf 16040714439)) (lf 2007277)) (node (node (lf 1252047977422446598) (lf 112160655638556) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 12819259543) (lf 1103509461450686476) (lf 12819259543) (lf 12819259543)) (node (lf 105785658228184424664121374) (lf 6272640667264605274138) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3326231)) (node (node (lf 121506572230797) (lf 123156845821996) (lf 121506572230797) (lf 121506572230797)) (node (lf 1441187619047604256) (lf 134704671359024) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 131407143297191) (lf 891813892429758502) (lf 131407143297191) (lf 131407143297191)) (lf 3391821))) (node (node (node (lf 73735) (lf 900805696709787676) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 900822185827434554) (lf 1368103) (lf 1368103)) (node (lf 972888033719779464) (lf 5534689831825006821388) (lf 972888033719779464) (lf 972888033719779464)) (lf 2007219)) (node (node (lf 1302663) (lf 918839882200645643) (lf 1302663) (lf 1302663)) (node (lf 3154468903) (lf 1117004865827799116) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 8560199054298754662412) (lf 14698569875) (lf 14698569875)) (lf 140204310388927)) (node (node (lf 14563844233) (lf 85768618557468) (lf 14563844233) (lf 14563844233)) (node (lf 1531963) (lf 1103509462121775126) (lf 1531963) (lf 1531963)) (node (lf 193520556818464) (lf 1044936278955327514) (lf 193520556818464) (lf 193520556818464)) (lf 3162407)) (node (node (lf 2080595991) (lf 9371954890327439704108) (lf 2080595991) (lf 2080595991)) (node (lf 9445602264933327044768) (lf 1103509464806129726) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7047258185) (lf 118759605223466) (lf 7047258185) (lf 7047258185)) (lf 3391835)))) (node (node (node (node (lf 286731) (lf 3359079) (lf 286731) (lf 286731)) (node (lf 10625756950164884652048) (lf 13422461000) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 112163609419970) (lf 130856380227694) (lf 112163609419970) (lf 112163609419970)) (node (lf 16040878251) (lf 118760007991358) (lf 16040878251) (lf 16040878251))) (node (node (lf 221195) (lf 139646432772107) (lf 221195) (lf 221195)) (node (lf 57727649128457) (lf 9371864829330008408128) (lf 57727649128457) (lf 57727649128457)) (node (lf 5167947789) (lf 8559964867118130970636) (lf 5167947789) (lf 5167947789)) (lf 16712130791)) (node (node (lf 11879456909) (lf 1117004865827602443) (lf 11879456909) (lf 11879456909)) (node (lf 4362477615) (lf 1103472077786349576) (lf 4362477615) (lf 4362477615)) (node (lf 12765696389844703002650) (lf 7010456384819777716246) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3449251)) (node (node (lf 120407194837147) (lf 16643981352) (lf 120407194837147) (lf 120407194837147)) (node (lf 12684992669) (lf 1103489671851704356) (lf 12684992669) (lf 12684992669)) (node (lf 13134604255219359170628) (lf 8781505950983259668512) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3359035))) (node (node (node (lf 1335435) (lf 3408249) (lf 1335435) (lf 1335435)) (node (lf 8265006124671624773776) (lf 704596) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 127007486189767) (lf 8560009900915381501960) (lf 127007486189767) (lf 127007486189767)) (node (lf 17114718439) (lf 972886384317087812) (lf 17114718439) (lf 17114718439))) (node (node (lf 112711552868493) (lf 13422362635) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055131685) (lf 109956934828104) (lf 26941055131685) (lf 26941055131685)) (node (lf 778319) (lf 828753600296828940) (lf 778319) (lf 778319)) (lf 9445854497302812360920)) (node (node (lf 14161207443) (lf 119853479051275) (lf 14161207443) (lf 14161207443)) (node (lf 1466531) (lf 666609718516678668) (lf 1466531) (lf 1466531)) (node (lf 14832853149) (lf 8560172038198548529174) (lf 14832853149) (lf 14832853149)) (lf 3244303)) (node (node (lf 15944730714125) (lf 1117015860944044072) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325087) (lf 1103512761730449446) (lf 12819325087) (lf 12819325087)) (node (lf 128108608643239) (lf 891813892295540772) (lf 128108608643239) (lf 128108608643239)) (lf 3195205))) (node (node (node (lf 9463472261) (lf 3383707) (lf 9463472261) (lf 9463472261)) (node (lf 15235113123) (lf 15033204832) (lf 15235113123) (lf 15235113123)) (node (lf 7047028745) (lf 118759604944904) (lf 7047028745) (lf 7047028745)) (lf 974947)) (node (node (lf 385055) (lf 16644104312) (lf 385055) (lf 385055)) (node (lf 130303739076749) (lf 1008916274405441608) (lf 130303739076749) (lf 130303739076749)) (node (lf 630857) (lf 118759604977676) (lf 630857) (lf 630857)) (lf 1941693)) (node (node (lf 10671546515) (lf 10469802012) (lf 10671546515) (lf 10671546515)) (node (lf 16577454231) (lf 1103478675661520916) (lf 16577454231) (lf 16577454231)) (node (lf 140202833862863) (lf 6494019610548032061466) (lf 140202833862863) (lf 140202833862863)) (lf 3277083)) (node (node (lf 103914386137229) (lf 864785692227010604) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691389089) (lf 1103512762401538096) (lf 106115691389089) (lf 106115691389089)) (node (lf 8781695141208057757862) (lf 1044936279760633894) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3211601))) (node (node (node (lf 1122439) (lf 1105960) (lf 1122439) (lf 1122439)) (node (lf 10847144904496058220550) (lf 9150485882748046737466) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1663051) (lf 6124985642184786214924) (lf 1663051) (lf 1663051)) (lf 1859795)) (node (node (lf 1695903) (lf 1008911876090232843) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 136347495727188) (lf 7449468967) (lf 7449468967)) (node (lf 12544308434414017740820) (lf 1071975467966119948) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1153061708849987774)) (node (node (lf 14564139169) (lf 94563637493800) (lf 14564139169) (lf 14564139169)) (node (lf 11585104751532957843482) (lf 1103509462390210586) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 141302345490593) (lf 7305793443383040573466) (lf 141302345490593) (lf 141302345490593)) (lf 3309863)) (node (node (lf 6375596055) (lf 12482936890) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 1103503967650562116) (lf 5033746499) (lf 5033746499)) (node (lf 8121032777) (lf 891813893100847152) (lf 8121032777) (lf 8121032777)) (lf 3244383)))) (node (node (node (node (lf 548899) (lf 3244399) (lf 548899) (lf 548899)) (node (lf 106113677910173) (lf 13422592072) (lf 106113677910173) (lf 106113677910173)) (node (lf 112163408068740) (lf 7305541231908302716936) (lf 112163408068740) (lf 112163408068740)) (node (lf 130857723248810) (lf 118760544862278) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1269899) (lf 918828887084204043) (lf 1269899) (lf 1269899)) (node (lf 90067113590792198824411146) (lf 8265123235300205346880) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886871693) (lf 7010456379322219577356) (lf 130305886871693) (lf 130305886871693)) (lf 2023655)) (node (node (lf 792721505079361672) (lf 123154362794068) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 4362477609) (lf 792708309462679560) (lf 4362477609) (lf 4362477609)) (node (lf 121510733439131) (lf 8560009908611962896406) (lf 121510733439131) (lf 121510733439131)) (lf 3211529)) (node (node (lf 102815008776339) (lf 981890277923356712) (lf 102815008776339) (lf 102815008776339)) (node (lf 11732417495893935505438) (lf 1103509463061299236) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1892455) (lf 1044953871544025120) (lf 1892455) (lf 1892455)) (lf 3522875))) (node (node (node (lf 1597603) (lf 3506553) (lf 1597603) (lf 1597603)) (node (lf 2886000675) (lf 17046683732) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177416278150) (lf 8191093033839028895752) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 17114718383) (lf 1044953874094161990) (lf 17114718383) (lf 17114718383))) (node (node (lf 112711552966797) (lf 688139) (lf 112711552966797) (lf 112711552966797)) (node (lf 1351106279510458404) (lf 1035937872303784008) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449731147) (lf 7305676342096147333132) (lf 7449731147) (lf 7449731147)) (lf 1040507)) (node (node (lf 1220629) (lf 1117015861950873696) (lf 1220629) (lf 1220629)) (node (lf 12819308723) (lf 1103472078054785036) (lf 12819308723) (lf 12819308723)) (node (lf 1826911) (lf 999917874599149590) (lf 1826911) (lf 1826911)) (lf 3178773)) (node (node (lf 1279039888305586188) (lf 1117019159478976552) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 17114325167) (lf 134702523875376) (lf 17114325167) (lf 17114325167)) (node (lf 135805324288199) (lf 999917875538673700) (lf 135805324288199) (lf 135805324288199)) (lf 3227975))) (node (node (node (lf 10000375941) (lf 3506559) (lf 10000375941) (lf 10000375941)) (node (lf 55528357437477) (lf 15435874404) (lf 55528357437477) (lf 55528357437477)) (node (lf 128107668906183) (lf 8560172030501967134728) (lf 128107668906183) (lf 128107668906183)) (lf 1007699)) (node (node (lf 1187979) (lf 17046683659) (lf 1187979) (lf 1187979)) (node (lf 8707709976289488486540) (lf 1117002666804543560) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12396644405983100600336) (lf 8191210129628363997196) (lf 12396644405983100600336) (lf 12396644405983100600336)) (lf 69826438225983)) (node (node (lf 12416458903) (lf 900805693018800156) (lf 12416458903) (lf 12416458903)) (node (lf 1107989974287270038) (lf 134704671129620) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1144037465621479630) (lf 8191120065332397817882) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3522845)) (node (node (lf 8117414157133615939724) (lf 9150449846254446313516) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557105825) (lf 14497022069) (lf 106115557105825) (lf 106115557105825)) (node (lf 1908841) (lf 8191246172719034187814) (lf 1908841) (lf 1908841)) (lf 3391829))) (node (node (node (lf 1122313) (lf 102263909990440) (lf 1122313) (lf 1122313)) (node (lf 15503515811) (lf 102261292974138) (lf 15503515811) (lf 15503515811)) (node (lf 12175256455500754599946) (lf 7010429357724455305228) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 991349)) (node (node (lf 1140957193) (lf 1144019867529101376) (lf 1140957193) (lf 1140957193)) (node (lf 12819243183) (lf 136347495727190) (lf 12819243183) (lf 12819243183)) (node (lf 65427317907479) (lf 828747003763834900) (lf 65427317907479) (lf 65427317907479)) (lf 17249067233)) (node (node (lf 972878685320429716) (lf 1035922479140667432) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 105015911211163) (lf 134702523744288) (lf 105015911211163) (lf 105015911211163)) (node (lf 1153045214564941984) (lf 8560199061995336056858) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3162411)) (node (node (lf 12819112095) (lf 12483067962) (lf 12819112095) (lf 12819112095)) (node (lf 15235326147) (lf 118760544362566) (lf 15235326147) (lf 15235326147)) (node (lf 136904835915977) (lf 7305766433879904206896) (lf 136904835915977) (lf 136904835915977)) (lf 3375457)))) (node (node (node (node (lf 1204357) (lf 3408241) (lf 1204357) (lf 1204357)) (node (lf 12953329821) (lf 13690896460) (lf 12953329821) (lf 12953329821)) (node (lf 56630687883331) (lf 7305586267904576503816) (lf 56630687883331) (lf 56630687883331)) (node (lf 1941709) (lf 118760813297738) (lf 1941709) (lf 1941709))) (node (node (lf 42334217805837) (lf 94564711235595) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745468587) (lf 1116998268758032448) (lf 11745468587) (lf 11745468587)) (node (lf 990904631520952460) (lf 8781343810401557757964) (lf 990904631520952460) (lf 990904631520952460)) (lf 206716307161204)) (node (node (lf 3422724115) (lf 123154362794070) (lf 3422724115) (lf 3422724115)) (node (lf 864788446912544912) (lf 891787500862357512) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610245001371) (lf 972874286601994262) (lf 122610245001371) (lf 122610245001371)) (lf 3326217)) (node (node (lf 6862900449933387776138) (lf 1144019866924613672) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953575611) (lf 134702523793446) (lf 12953575611) (lf 12953575611)) (node (lf 61029808365639) (lf 828753601907441700) (lf 61029808365639) (lf 61029808365639)) (lf 3309887))) (node (node (node (lf 1409359877) (lf 3375485) (lf 1409359877) (lf 1409359877)) (node (lf 11208532131) (lf 15435874390) (lf 11208532131) (lf 11208532131)) (node (lf 57729259987013) (lf 8191102041038283653128) (lf 57729259987013) (lf 57729259987013)) (node (lf 909417) (lf 1044957173837004894) (lf 909417) (lf 909417))) (node (node (lf 7527046286980976582794) (lf 14630469643) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318390292645) (lf 109957874368584) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 8781415867995595816972) (lf 13893198023) (lf 13893198023)) (lf 2105589)) (node (node (lf 10537312389) (lf 10469310492) (lf 10537312389) (lf 10537312389)) (node (lf 12416508055) (lf 1103490769752735756) (lf 12416508055) (lf 12416508055)) (node (lf 53332690001951) (lf 828750302701420570) (lf 53332690001951) (lf 53332690001951)) (lf 3211543)) (node (node (lf 121506840682651) (lf 112161729380396) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738356162593) (lf 882802292242808880) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143526567) (lf 972874287675736102) (lf 131407143526567) (lf 131407143526567)) (lf 3162443))) (node (node (node (lf 13221666949) (lf 10470088732) (lf 13221666949) (lf 13221666949)) (node (lf 11544076450) (lf 139653412798566) (lf 11544076450) (lf 11544076450)) (node (lf 119310502109321) (lf 8560181037701221892104) (lf 119310502109321) (lf 119310502109321)) (lf 111830139851395718072385586)) (node (node (lf 1695889) (lf 102261292744715) (lf 1695889) (lf 1695889)) (node (lf 3288719403) (lf 1117004865827668044) (lf 3288719403) (lf 3288719403)) (node (lf 6107619411) (lf 8560181039900245147660) (lf 6107619411) (lf 6107619411)) (lf 14093884496544365527102)) (node (node (lf 14564139159) (lf 900805694092541980) (lf 14564139159) (lf 14564139159)) (node (lf 1581241) (lf 134702523662358) (lf 1581241) (lf 1581241)) (node (lf 1144037465621381278) (lf 8191147086930162090010) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3277089)) (node (node (lf 2214846491) (lf 1116987273641623596) (lf 2214846491) (lf 2214846491)) (node (lf 7121298999747529801888) (lf 134705745166440) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8121032807) (lf 8781650069469870669862) (lf 8121032807) (lf 8121032807)) (lf 3408215))) (node (node (node (lf 79791760605864921497911300) (lf 123154362794024) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 22542605918217) (lf 1116994970223149114) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758980291) (lf 972858892767887372) (lf 13758980291) (lf 13758980291)) (lf 2023543)) (node (node (lf 2214731785) (lf 981894675969933323) (lf 2214731785) (lf 2214731785)) (node (lf 16040452267) (lf 9372063002007264231514) (lf 16040452267) (lf 16040452267)) (node (lf 15101272265) (lf 972874286467776532) (lf 15101272265) (lf 15101272265)) (lf 17248821441)) (node (node (lf 1269787) (lf 13422362664) (lf 1269787) (lf 1269787)) (node (lf 855787295844155546) (lf 134704671227936) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6913040483) (lf 828753601639006240) (lf 6913040483) (lf 6913040483)) (lf 3391789)) (node (node (lf 14966579355) (lf 112163071557696) (lf 14966579355) (lf 14966579355)) (node (lf 14161633475) (lf 1103503968053215306) (lf 14161633475) (lf 14161633475)) (node (lf 136355080093896) (lf 7453376415266868084784) (lf 136355080093896) (lf 136355080093896)) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p28028 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x391a0d0c0970341067e04b819e834b025c0d2443580ea10d221bc075086d39f61fc8e7c9f47014c7364fa18dee1b4a3bbc77705313d1e7a3807a9e27162401c4783904a1e0a0e9c1011e2507460e986d103a13e7e1718105077e0c627cec623093910e603a84389f3715b40fc855e9f333bf43cfc7f30f3d0f9e36186d107c10f7e1f386c507bd1f163d087c49f2f1c843a4c83b0e91050e08d81429f2b0b647c9c10f064d3e461af83269f1f07d40794f8d847e09827c5c0db01be15823bcc77905351cc603780530111035639880d49f1313fc2bd47678ece02927c3c2f9064d3bd603380d500ce3bd272cc3bf041914262848e589f0b1ecc38a4f8380ce024c3858f6e9f03055c1ae4f339e66084a7bfc3ef08ed3b4e1738ed28f8320f43e047b781320bcc079472b80ce0354395883b0e2a01fc0028f628e5f0354395872f107620ac38a87b700fa001c2104f7d821e3dee03982f501e53de622584d69e3b07a40478f1c9eef037c078832292ab0efc4aa4f75807a02927b9c0df064d3dbe255806707de3dba7b8c0671edf11142114f6d81aa1cbc38c807e8e6b1cd406a4f6b80ce05127b4c0db01da0c8a3cec7190fa10e7606a873110321e741ce4f678e5603527b2c36907393d8e132826c9ec30fc42084f5f80ce09fc020807a9ebb03fc14182e10edd3d6e0338043089a01f27acc1dd01b603b436b839b1dbf0ef4193476f80ce3bf43f9876f04d6004c0028ede9dfb019c38e87451df93d5e40c879c9dc3035477082128efb1fcc3be47b190561ec27aac24105ad1ef63d087bc9ea70f3419347678ece03527a8c0591e9f0b147a6c24104b91cb639680d49dd30da406a8ee903051ce601f806701fe06ac03e873902713d2e3d283c89e93043c18f4f479e2a08327a2c06701ee028403e8f438e321c927a0c4df0a72143a79fc1fd1e7b0bdc1dd4f3181da3cc214bc091052d3c8e33b8f229e770c441e44f39872a0f0279bc8510f23210c3c84f3580ce03fc0f0820d02863cce3a0875c9e63036c1934f2f821e3c9a796c115064d1ca63ea87a10e513cae17a83269e1f025408782c71e1d3ca6115857a8f4b20c43d24f27858e0c8a34ec69d1e4b1af4417884310811dce41287729e471a0434e4f2190a21f9e42187e69e3f0c5c1e04831906620c2399c73301a93a563f187ff10ad1f5e42187d68eef1ddc74a83188dbb1a2429e86dc9d7f176c72a484d909e213475f47398e7220f438b4f1d8246052278dc4c90ab91c36085870c9dcf0a643bcc0d51dce1de278cc83b0eed3c5e11b85a304e51dae415876a9e2b1d7438cc82b0e313c4e03582831e253bde0348142829301a406a8ef702911e3e427878e9e2700fc03d4723907a1c8a72cc65f0d7a39644134f118e261b72401ce4b10053c3e02c80b89e1b1da4785c83d0ef13c2611283e89e0301ac7804ef383be06b406a80a30ecf1cac41d87208e1b025402780b88e171ef406a870d0e691c163b3876f0e0a1c2c38a87bb1de53c1e39780d49de73bcc03f4f0581aa108c3978f0390561eda780c23704d93bfe1f784f508513bf603d800302853bee77b80d49df33bd406a474190561d0277bc74110561cba77ac7311d12050a3c6c70b0f193bce00384228e7b20ec39e4ef180d2010407f8eef80f63b4606a8ed10e291d3e40c874e9db73b6c3b34eed83ce050a775c83b0ecd1d2e41e874a8f6720ec3d94ee98e963b9e41e872c9dcb0f441dd4ee38eb2083a770ced10eb1068e04b81a28e871d0c40c876c9dbf050c03d8edd8e7a3b6e41d87149db31d6c76bc83d0e713b56385876e84cb1dbc06a870b0e65097e12f802104c9069e04b81a69da708dc13541a78256069a3c4c31901aa1e24768c83b0e553b3e42a88238c8e1c4638888229d9b1a0436d8ecb9c9a1a6a764c07507e210d2763c6db0e272134389883f907e1af2762c097034d3b0e124824b0ce93a961c685351d493b0605684a69d7f1a04756470f90621c3c3d283c09d7b0c1c1e04ebb8cf6136c2764eb9840a0eec75bc0f10abd3ad63488eb38cfa1bf41b086b29d63091401c47fb8cf6136c3fd87d909d93abe18b8e629d5b1adc36e469f8cee1a7a3ecc8330fb11f963f2884f0ea53aae34686ec9d531fac3ff87949d4f213c3f24ea5844602b40eb4ea3871a1b4a750c2fd05553a7e30f852d0902127274ec6f50d613a6e33d84db09d53a661d2837c8ab70fe42ad4e978886316a74ac83b0f113a4e1c383809d23036c06f85588f3320ec3cc4e8f8df23a361c586d2886301d42184e8b8f723a2640c87429d0f10cc742c5ad0b6e19d2741c0e501d600e2740c6790b2a39fe35e880710662112122c243048a19d273ec075097e10c273dc68d0aad39e626480f29cef14c42514e7583f21562739c68f0d691fb641d87ec9ce314c42534e6f8cfa1a343594e6d80de044c0444e6b822a0c92734c3d9064d399e26b87b310761f32732c2f90c79156e04d84bf090d155e2ad80ef0aad398e35e83c11082210c3d14e618a6a0e3c3694e5f8a6a1b4a72ec50d1cb71af43f28e59909e20fa72bc2470555395633b869d0b2220bc402c84310090ade15b8e538d7a1e0c41288469ca304a409981d49c9f19dc34086b70ba217542eb86250d3a1b6c726c82d1c97213c4264e498cee1a1434f4e478266068234dc6770d35391626784d315c5) (q (ReplayFast.packedGroup 6 0x13b43ec8852a0fb1bf4369507b824a067a83cc39520ef1af43cb836ea0eb132431e507386ca1aca838c3f9086506d63ab81b488331884369440f881e008c20c506f80b6124c836c3f3082141ae3ee8844a0d31f5c402858f0cb213aa833c4070921419626d87d709d5418e2018e9ea0c30e541b7505f854a3a4a82cd05909d9411e2969046a0bb14bc0ca8524a0b718fc36c45118a76144282cc7dd106e1a7a82bc7d909d94156340869ea0a70bf41dd505189d6413e20184a6a09b0e1c369504b8d0a1a7c3d283c2a0930c5415d50478902148a822c3910785410e15286168fd71fac28950418d7a193434f503f854a0dea81ecf250d3d40ee047808d2073082c0d947e99e821fa4418869ea06f1374289503580d61eec7818ed51e0e003c1365033812a043407950318d9e1b4424e502f8a5a14a27eac3f108a210c26b6c20d1faa0282695c05b0175344e02e82609a1f343c0f38d2a9a1f344c68781ef1ad9344e0f681e903e2344a695c1eb03d234aa816c3ef088e40ae2118e8b9f0a01fa41dc06909ea20ec7458144a053011403480f9204e050c39e8720a04f06c4050502585c60efc1cb444d80860404147844d00fd408e2c18614a04314cc0ed501f80861104211901d9f0a01f280dcce90b46336280cc52b0a62068400f80baa02f013c05d501583f604ac0cf4e478a3a391a809c0df0b063eda2bcc4ff0ae715e43618572a0230bdc191500f83da3bda806c0fd0092123c052500b833e068c0998522a013014c2318088a00f010403f4f138b163c4a2dec5070ab10ff62de85c30ce90fee1fe83fb0ce93ba604882e91dd11de604882e906d21de21eecedb04d90f5e1ee83d70da5401617b811507a20c7a801c2331f063d7a800c1151fd13ffe22984329ffb12bc3df4ffb80e208040794ff987aa1b4a7fbc03d0896123c03e8ff59e86028a7f9c61f0c353fc631a86ea9fcf0eec1c48fe69fdf0be41914fed88c605da7c7c0711f1d3fae1758f069fd30f44193418386d20ba43a48f190306004c14d418386d207a40c14fe7865a0e027f2c3cd05ee0c9a1d1c3a301e53f8e1028e789fc318f47efc5830c353f761f584209fb7188416c4fd980c210427ebc20f01463f56391875a9fa73c5c20a4fcb89923f2a7e8c4c5087139e61828e789f9f131421b4fcd8b0617427e5c6e91f6d3f26107875d0e82050a7e3c48f01453f1622984309f8716cc21c4fc18e8609ca00cce8900313efe35686029f7b1d047764fbb87e210c27dcc4f502893b8e3df8ee29f6f0c1431e4fb5835205027d9c3f108713ec62cb84389f5f0d9c0c14fad848a098a7d5c71900fd3ea62638fa787e210ca7c1c7151dd609aa7bfc3eb08450b5626380f285a30b5436782d09ef30fc422984149eeb1f3426b4f718c3e1b4a79ac3bd1e69197e3f1865e9ed71cf47764f678246077c7b1c7250e823bda7aec3f108293d1631082d68eef024415782350eed3c7635e87ab07853c5e1fb83f50ce90b3e02c82cf093602f2788c1eb0f7d3bfe03d8ef39dba3bb2737c6f51cdd1c4e38986d886b71ab4300435386a619b41ad477785be1dda3b3c08d0ecd3bc60358f629d9b1adc7884e8781f23bca427c0751d0d212e2598f828e0b01b4382484983c23bc2423c1031ef1210e0498f7e90830bb478e483d80da3c5a41dc4b51dfd1ce608e8738906702347a2414383c2050a415c1e11ed520960f08f5c903712b47b84819811a3dd240ac6b71d9901fe033807e80f7019c03d408180ce020203ec06700f9020e03380828a231ae4288450d8d7214322c9c6790b25060e047818284d701ac13540a5811a029214cc0910531061604781848313023c0c4442580da1092211c06d0845028604680a088e7024c239442180da1082214c06d0851109e0368426830f023c0c3426f80d609ba139c06b04e509b6035826c84e301ac138414580d205120a3c069028d11c6049847088eb024c23a40a3811a028a278c67b09e113be33d84ee89db19ec276429b81220a6a23bc09308ed1b6635b86d886d71aec1b545138d72144a287c6b90a1d0dbe35d836e86db1aec1b646a18cee1a82275c67b09d51b6e35b86da8dbf1adc36f45958cf216522c7c6790b1d164633c8590902720cc40947e190661f82403c833100d1ffe42188408f8f210c3e3477f90861dfa383c82b0e0d1cee415873a8f7f20ec7b3470390761c0a3d6c83b0f7d1eae3d687aa8f2f1eb43cb47878f5a1e1a3bac7ad0ee91d5e3d687568ffb1ffc3fe47eb8ffe1faa3f1c7ff0fc51f763ff87dc8f971ffc3e547558ffe1d52407c82510291f2641287c8901320944044709909e1c223fac84f101d1e863d087f48fab1e843ea47f38fe6206a3b2c7f30ec91fc640c87f08ebf20643af47af907a1eba3b1c83d0ec51af642586bc908b212435e484190821af2414c8470d79209e42286bc8cbf20a432f4709904e197a00cc70900311c1e38380188e071c0c00c4f4781fe019c7a34fa586d207a417483969da701ac7694eed824601a47764f418d723d0236ec6b70db93a8604c8ea09d3b19f474e4e738cfa39ca243c09b090d030604a80c0817b025405e427b80e609ea155c0990555395e04c8e568d5f19f4357443380ea10ca05dc095017502e604a80b8817f025405f408980de0222358c67d0d611ad633e86b48d6719f43594e47812e) (ReplayFast.packedGroup 6 0x44ea60ec2830edd08ee225823a923f0ad4052423b80ea21fc2228e11047605a468245a78f8211ca1edd15907b63fe22b7c6270b4d08ee2b7853700ea00a46168c1d22ee058448f8c4b1baa364c2b2823a923f14dc8bb8161123d45de0b08572a2db08cc13e826a9a0f040414182e10f7e052438a800300f5307603a8c1d088a341a60ec06f183930b603a916d088a385a610c44b17d1247e222807100de30b4610856509ea247a625c07500de316a2b7d13b088a15ba60cc2371de1245e119826a8adf306448b8c4b227615bc03a843b1c2e112c717917722f13c061738f00a00709fc801456f8dfe15bc222807522b238022b7c4451baa45ec03a88250add45ee03a80711a6115be71a856f1b2545e60b0857aa2ef00ac00d8531082145b60378c4ea277312c037913b189d457e6128387033d44ee625887f087601d40378c5b18aa10fc63183630c05444613e913a98973064888915f02d210f4037887f1895457e8888c1900ea01bc0b48c4ca223306421d80750056006c0b491109b2311146c84917a2da245a6dac43b0a09245e6da806f22be245c21e8c54922f134c6ef8937122e01bc8af8071184236d403a84031d2e1a8441787d709de13cc48f515f888a36d603a806f10fe45b462d8d13889638ba11dcd13047636d26eac07500e63752743c44f1c6d21fe21d901e8e130a0c43f423b84fe21fa11cc23b04721c2260cc43b0056006c60c4d418f723c0c7448f07001a0512620d15f188132960478e868ba70bb43b745cf8ba619a42e74c99993235040d78ca4993306c40d58c98a2eb1cf477b517390b61efa8b8c4810c2945be31180b7094d45b621d8ddf0a0945a61c483baa2cf0fbc2384ddf9bbe459c356916922d710ec03a806f0056006c8b58c4d22231054888516b887601bc015801b088a10f420a8c4aa2d3377c28188aca057005c002902aa2cf0d8c8b38e9d8d1a3a728aec38922b9306e021807d08161ebc38b4c19882a01d460c84450896341260cc07500de306c21e8c18a22311142258e10a03f00ac00d84149c871a441b091109bbf390c1b18dde9c870d8c7114c45864e311271dc317079138e61f5901e98c301bc6304ddf81d6039c6ef86f50abd377e07580e70d661a342af474384e61d0c0a24dd79c7237746eb85991bbd38e67218e390b3638ea721c59d0b46390a8b3c0e901ce01cc03883530d220d64888832d0775459631386d8a2c70f048b0c7ab10b1457e13e8c48a1130e3c844515d8a5e06540ea515b823605228acc0e901b20c9a8abc52f0da54556141827f1b4d454e03a806f189a0a0c6f7515180e601c41d58352a1f71b2c87d514f8e361ee42228421000e01f28a6c6110c26172a812c1e3204944ee1708ef08e0b1c1413642518cde19cc1284f9781fa07ac0d7850b1f8e3e5c89d514b8a5e076a8a4c23305de09b27d5c4d71f561f428a3c7b10f8545162638432a28716ec86a51418c62160c2e5513f892644f61f98486a27704740d78184a2731a5437651378a3a3b1272fc3891cbd06262858188a26b01a40f78732a267100433a513181b2035c1f9805f007144be28f855aa25b0b9c139507b838241ea895c10b011144a60928ec4a1170e1484547e580e609ec01780f283671f940d95127870a1b4a892c6930dd5448e341869a9d1b1bfc74651218a6615da87ec695075643f288fc1f72149447624084a48f971f2c405511b871e188c05b82d6a233095c18882bc9fbf026c04c8fdea22f0c1c3235115900e2082889c68f22231bf435843dd87ba01fa6f5cdeb19a20ac46fa510f87221bb2886cfef07d142a68548566a21708ac0bb51098fba13aa67cc535094533de67c8cf7035a31d2882c52b2209441e04a809921ea0b4287fc38d012a025c87f48838be2179444141b5836a1af2881c6772205441604d80970a96149a881cf25220317c434d50ff8a6608940eb488b8bd2222a87ec6f90ddd16ae2d586749b1f082c6c750fb84c20b6287cc823105143de41488090b1d40b6259902ca1eb00740178260a1e71aec3ff50f18a76143a877c03d00fa3d0c40c50ed843e0f8a875c0e301ae0c8a874c7111051415e82b8826a1cf41ac27550e58cee1a6c41788050ffe19542c850e385f6091c13d50e19eb6437e76e8ef6a1bb0bd486a50db8c9e196427c50d98d7e435e126824f0ce9435611f827a9fff0fc47ff50d3812612d43df50d1851e373a867c2ed03e23c1a866c10f058602f2865c1fd06ee067a864c6870db5431e08a90c583ee03ca861c115218307e407950bf898e10da85ec2f3064542ee17982bf21730904155484d909a20b285bc4dd0a1d42d6246848b18f142ce18a8e62a163191c3888834a03b40742104f219e42143a745c4ad088a3a2c21350af807a123405150ad8a1611c2855cf43014142a63fe8844a14f040c2558148a14b026417e80f2a147187c30b50a18236048c634509f82623b1284ec3f100b6126c20b509b80c2098284cc0610071425e37b86eaa12b161434b8674a1270b7c11a82af0531424625d85990845423e07880df04f600840445071897e41c277dc1e11df6051a846c3771d410ca608780bc86430ca406e8320a1170e7c196837aa11314d405b81daa10f42144c785e914b142162f885e51315420e2bf8590a10315fc38444ed89b613b283fc6dd0ace1ff442b44ed8dba))) (q (q (ReplayFast.packedGroup 6 0xd7c1a951378d6e1ffc4178f22915b00ac456512d85e60c9a895c82f0d35447630886f0a22b1a343775111824a0502117c1f3045d43ee79b86daa07b1adc340903c9e4b3c9435050cf8d0a40f2863cb7f0aca301a7d5c1031f5542ae03084169dd307a4774477983d21de260fc105183d2dae07c8b6aa1071b1c87d456f8d0e15ba815c103229d409e03590ce9d17040c745483b83de20ea7b2c2e91ec9212e081884a9ac302546b04cdb8c42336a48fc047123d06260f58188a03f14b488e4fc781fa3f1a80cc2f7218d405e02290269fef03f47fb483d85d620f2419c03d10653e5e2978f969ff301846a54d2d895634b266fc1ff19bd3fa60ff83c698bb043c62e4b23808a2c8a7ebc53522dd3a662ec9082828701a40a1481981ee2062743c3851d3135b637c8e86993307fc6b645af8b5e32627e4c04f2255391e0ff8e469d571bd47554e5785f6395a7dcc5a30e093e5e0ca85269ec7132417f80f29ebf13147ea4f358d7620a2768c66d06f5394e18383e48577394c15d4ecb865a0d5215cc2b90c42224418988708f031a1434d42b990e2188430f82b91122231c458878104ae17a44038ecb0b290ae6046809105713b2e20388b68573188444888c704ae0ae274bc3a50dd93a1e1d591389cf3177412b90829c6300cc00f82608e5f1cbc000801120393846815826e9c1704043824dff8ce60d626fccedd00f937de1578f9e8e0b40ac3824de189920814374855c9bb308dc8964dd58dee1bba2f9c5e70be517be2f385e10bde2c126e9c44507b5364e6c98e969b6b044c1934daf98c6364e2228e86934717cc56b85f1134517ce2f985ef13652b6e2ec85e70bca2b6a6c8cad70bbe2b52689c03d1a2535be88a86469adb04cc89b4d6180de042c73c4d5b8216405a6a5c2bf1e9934ce07e84b10ecd34c63408ecb0db134b61f6848b08e134962d991449a2703dc855807a9a2304cc2908ec49a0b0134224858d0815337e260851f0ab9250e30f858908fe185249fc93f1286095c4a74cdb854a0b4a665c21f071a1be41f14c998cd2198c3378ec305ea09ea62ec2c318b7016c05c4c59804610c262bc53503b5312e3908c458f5a11ca60fc1b1183d30ae0dd80ba984b13742754c178db2393434f4b6b808a341243fc233222100ae43f802a878f147c0d0402b878e00ac8b5843b1f7e312a49bc0f91ad923b62748674805700ac22288ec924f0d8c49348ed887601bc015843d203e3152384c7fd0f5113de022811b03c23d8c59143c7888a00aa11dc3ef08e5074e0f78fb8805713dc03a8c170056113c70d402b80ea305c27b80731b8e006c014810300561c547af82611b5d00ae60b823b00e201d4692811b005630940e9856d1c3207bc8ba41d389ee305c03a823b00e2349408180731b8e01941e38e1903de12bc3848def16d60b840e991730e291c2660b802b0e1203a406c8fe88e1301c40398352878f305c01580710bae01cc29b8ddf09a624dc38483c707220d4a1e3c0751bde081c70583d111da0f1c3d2c7a50d411c2627b8075182e134c03987091b8d309603a8c171c2d30862448412982f21fc60b4c1f856a028260ec1ef1ded305e27b8075005605bc6894b1f862a0f221edc44b089e38c20e5c1cb0da500ae27b83db00ea10ec015801b089610546c843db89ee10ec03a807107b62c7c60b81e10896407c6964c1789ee08ec07f843b00ea01cc22584d3041e1d7438c8c1703a6407c6e94c1780ea407c6fc4b6b80ea01cc8a98dc6963f305c21d823b09ee0f6c2278b6b00ea01c458f4b6b82363cd48ac43db89ee01d421d8071089e0f6c6928b1f9a623efc69943db89ee113c03a843b00e60f6c6ea8dc71f7e37621edc23b035213dc225844f16d606c403a843b07b62c7c66544cb8a5a128a1edc0e7004e068427b806f047604dc06c8071003602ec05c8623099605cc296843b203e01d461083da8997132c06c801b0176112c03a8493104a37e2265cc2503c203fc03a8c1d0996307a60ec093183a37fa612c075004e0b8417682e71bee432c6f04c1f83c2046c07f80651df12dae0d581a901fe01d406c807300e2019400d8b6b1932352c6b08d111ade02ec0f084990926126c6b983db012612ac6ad81d305c23b4260bc23b026e01c40378172963f336c7df8cde89ef01d4037823b189a13dc62d8b1f1856315c2b1806f00ea01c460f81e1023605143a0875d0e8e1e8459080e701b2009c00d8107041e364c0d481b10356305c61280bb0172068480c86230a0e1b4c2b58c5d095e1512591c1b101f2028a58fc07500de05bc62d44f780de01d462d806f00ea315c626823b087603ac07380d90056009c00d816f09ee36d42b4852b0a6214cc62e81a10822121c05d8c2518a6316460b88f580963e5a27bc06f00ea313462b816f185601c460f85010ad6317427b8c570dee1bfc037807516462c7c07480d9188a190c81e87ff11ea24f442883bf0db536d611d806f00ea315c2b18c2b020e364c59080d900361b4c6da81a90362305c05d8623017136d611d806f00ea041c0388c1f03c2315c2b180651f91364e037807500e2307c0f080651f9201d403781b1182e039c06c807500de009c00d81a90356457c05c4d0583623f5a62bc06f00ea31341b1806f00ea36d462d4c4b80ea01bc6258c530892317a625c443185b10f462b423b8476) (ReplayFast.packedGroup 6 0x1bec1b192989eb30bc47ac4ef98cf242a26a0c0691df112860348d40893f1284366849ea03b112c021807c905740ac2228e8910560054001901ca53b19e43ff431b863a0c6c07952918dee14ac94845858b0a10c294dc3911e3d445634686eb060a445231dc6930c761bb294cc5010d650f1618a83c4a52f177c34e529587c24a4e17c90c2a523152c2bb51eb870a47aa947c20b0acd4a369388322a517025c04d85288297052c1ac40258712025c04c80e101c63f9c0125289821602f23a5c74b0e2d4a1e2e28674a0430e341129020a50b1a5c2e85283a0a607dc0fe81d6a50300e40c891eca4ff02240ba527d8d7627ea93dc09701320e0293cc6c503b549de1ca831080c704fc0315269813649a22aec55d19be49d6102837ca4e70e541b6523b832648ea938c2f305f2185a937c2f3055549b62b28d849f8f01247e3526b83fa3b12934c3f3007144de33b9136a4cf00343df4afb87fe121a579d1d115e614f457d5265989e37cc1418dcaa4c70d540af835ca4c30c0413d525f837607040be43c3872a0f0a707ce0f1c461b5c713487b8056455443d525d8d2e494433a5247807e01f28aad247186a45546cf525b86b204bc33a525781ba036c1dd4c4d8886113c6265251865e495a91ec07301d248f2923d251248d49667208e2d0dae38fa92bc33100714956181827a8db71a0436d4c178d02305a683c06b1a0d494e6e58db104fe313a79bc3951d5a3cdc1b75251851209f461e524f98a237d41418dcea49b14dc698524b816e33e2924c67306a943ee1ca90fb06dd0dae1ca836aa48f36f48aa8c428e5f01b439752458a66464a10ec127025219d210ac21d042948e691c8dbd050e310a921c52f0a4549061b183548ef308dc3bc523f872a457a91ec07101ce0eec1a9523b89ce149291cc285051e30f291bc4d309a22a9a1d1c2a521150e861d083a2a46b18842998e8ca4670e3c055831d05ad38ae71586431be948c60ca8528a45f0ad4689522d9be6190c71352018bce286a387c6850e1d2706342869c9307260c4e04e95a40220fa36cc6891d2a1b62357c68f0df613f42fb86ae9e431a242a084df1e421b62839c6fb0a0241ca763c6891d8d48ae1c483b5031a0df2914c407080a2a9a867c677219d489e1af83e29d2b3a5427d484d8d0221323f4c17f0fd148960ca91aaa4471dfc3d152218e52135a8fdc5e523f5487e1038b1ea40f19e48c2480d901a20143d5881f0782481c323521d8d12137c2a08f211d59486e37a911524221562059c0b318ad201e4038e98a4330d8c3585217862e17a432352158ffe1e8c58f5213862a42cc3ff91d78722207c8eb8eaaa4231bd475584c92229483e260855885ab01d416a520d87f610e28eed18f0b2939361c491dc8db71a7c72686daa4171c443d347e98d0a1fa2904c6930dd9481e31283911d5540f633b903ca40b0c4c3235203862a43e2900cea70a1d277629e916492df0c5c4b749d3862a27724ccc3150c8d25ce4cc89d3062e25ca4ccc315062626628ffc0df0abd47f641a880f0b51396e72d90b6a1e3137487851fb862a1c3a188c311078147e626d90e6804b025c01291eca3ef365c2b28e3ea3eb0ccc1bd51f389a247c62698a0ca3df130426187ca9e4b19dc79251ed86fa0dfc04c8332866b025c04c837e86670ccc19a803883b3025c04a81d8a14f024c85351eb874a0f8a820c839208147a636086eca3cf183c33a4ed982763b6410751e58df20e9437751c7873e471a791d0b11e45478e2e885cd23c3131c218519f89be467a8efc6890db547760ca832d07620df28edc32d07620dea8ecc5031ce546f635c91bca3af1894323511d8dea46923e5c6f50f953b461c2911d0df23b428eac0570171474e2c38674a3a3150429d8af48d3b19dc34e51cf8ce20dea209c05f082540e604f9038a39b39f42e751cb8cfa0cb48e4c6910ce9471e1af8eca8e1f1c3c34d51c5865a0e0a8d7c307235d4426884880a9d8314d476051c38cf61ffa8e0c40721cd46fe20284eaa37b137487351bb880e41a28dcc10d017146de33086630b9546d627a8c809da30e9476851b38a7a1b623fac7f510593afe2bf86831d7d3af61c88ebc9307095c4c151b18a4219d2873c67b21cd46be10383c88f971a34375459389221f2c2c9513387fe44ca8d6c6650da546ae1c2832d073e0df28d4c0590175448e2ed9122a34f1d5c3d5820b070e3a4c1bd817f072240e41e2809d060e0b5a8d2c3b10d2a1bba8d1c53d21513b4676886ee99e739fc2c84cc99992191467951a18d1e17528cfc5410a1946761c5907ca3371bd488a519985fa465e0fe83ba8e131c241e45195a0a21a828c9c67d0df61b4a7a5cf4b0d3d085610a80f2a3230ec48c850518a6a20bc3eb9050a3231a54379518f8fba202a8c6c6930ba9462e1ab918983f604ac0d0511d874a44728c3c5e50c8d46162f28f24a30720bc35051818afe176487b51658d0e45928bfce990c8e45f613e85a8a2f70ebc1ab4daf8d1e172a232c50308c9364e6c98daea2f3008c130517783e60f9282cc4db20b1447637c911ca0fb19f483e484d909a1a7a53fc39514fd41fe29e8395041641fa8bac4051d3545ce2ea85cd0bee10c2840c68b210145be2fb85cca0b31a1482c516b8cee19ec51a515f8c4e432277dc0691df5454e2ce8d30a29f177c3138d30a277)) (q (ReplayFast.packedGroup 6 0x472a93dc38524f54b863108fde9cc3188c73043db8bae111c1ed488ba5c2222a883c327220d4b8634885d706c61ac42eb8e9d01ca038c04d80990d824b7e7f08618a5bb0a1c147828d1b39143e26f850ea5b70cb493d4e938132025c1968e92a5b3157c2958528a5af06b410752d58132025c49d52d38132025c1c3837e92770e141bf488b911624ea93ac6930b0649d28e9c32705a140be34991d29a4f00d4272902f1a4e148a968c38705860bdc1c081fd01e50a861c392d1054247d2968c039033a47b2967c4790a92148a966c2a5070e247c16c810f01754b269648b2a9f6f130c7db52c5a58a28d295cc44508964ae2965c23f213611a295cd2b917f54b262228bfaa58f05641ab52c5880e28aa961c1031c714b0628f8e7484df08cc13f826ea57f26245278257138d4af633e8602927f06c449f52bb80a60984120825f0d961b1c7e48fa305ad4ae65f880611eb94ade11992b585c209b220bc493082d4ace081901ca56301547ae52af8cfa234a956c10f03b54aae36486bf045215ea954c69706b94a5631085830c2d48461d2921123363aac1c286f9252a47aa953c583254b18bc30b52a38d76398a895c3a507c1443e1e08625221d41a6834912aa52719d41a285d4a5130a8474952758c5e172a060c057018149263178d6ca3631ae4413516389924a4a8a9c62f0f953e5e2408f969b83132426090229b4707fc93a4c418d2618bc2e64c399b46310461c4da39b460a0c13f8dac9b47368c1448dc084231594108515180ce040416f80d4a28f1b3436781d69db3046c0f08ed8a1cb14ac29981a0a0bb0fb423991470815416e0279288a0ab46c41c04b058c420a941bf837b0ce204c47f4861a936f41544db8b04a0ab06c4582503585da09c27e6c66b24913ee625d8fb89a7f03dc03f4ca39f9a18f2582cca3035632524dbc1af1a7d26ce4d88b05136617644db4fc184ae29624d8c5f10bca177c4d84b058bd2178c5824db7808236da7b6c28f01053cce020807c8f171d7c3c54f2b807a0282772c12303093b861c681d69d33435c1554e5f8982147c89e4e3583fa0ddc8054e0ba1ae3a82702c6990c05376e1718ee09b6f0a2403d4d9587de12cc2114d37807a01f2693c1ff033d3476048808f19251dde6398c6d0eee31c2684c1e11e663bda682c05304c133ae1c78621248931860898f2a980b12fc1fc8438927b40d42118011002e3bc2494d15f062e458a493c2f91ee63992492c4bd0c59246e240902e84c7018413149198bca241633c90e50c9e193467948fb8982121a47bc61f20f923ce10c83a907bd235624285229007457c4018e9891930d7c10f83de8f13042425787889187018493448bd90a2416a451c2e11c15217e30f8e5e839b07cc0cf41cb839a072a42ec1f71dc921360e081a0906f019c7b6482d8b763ffa3a5c03f023a06ac07f81850e9601f23fcc48b1a091fde19c834124191fa625983ef08411a7e08e81df0309093e155824f0c291a061af915084bb140c7374239820201fa00cc69f118601d40398071003222e4724882d1c96235429e86dd182e0e44312835d0ce217548b288c882c303fc0a1803f1bf103ae2c1904280570d7c1ac40198032230c01588cf1bbe140c47d4065895a350200cc161003201c403781788033058407580e70abe230c03a807300e2097435b80190cee1a0482a882d1c9622e429e86dd1c6a376c69b8d0905da13cc8a9811b03da3bdc11c8fc0803309740b080eb01ce157c49388c300ea01cc038806f00ca14f46ef8c611c6a376c69b8d09180a217401f811b02ea081c48c84f30d1214f435b85670ff21fdc3eb8e4b04723a6c36e83eb0032403a12ec69f01d2036403a80711252097449e8ddf1d6623dc193888d062e347c27a8e0084bb00ac482892900ea01bc724882f0fae217c48d416182c224a409b88c300e201bc48d8ebb0fba1f5c41b87f904ba05ec10388a30acd09764948e4906c624f20b0c13701d6039c2af88c300e601c4013801b005205040d488b90a7a31846ef8ddb1a6e388c0b0802b1b2a03fc3f482ed104a400c7028db704ba0ab4163883319d51fa629e884d09da246234fc7e91bbe1a7c46748a380ea01c470b84f51a4d217e9528e9a8d3f1a7c3f4c8c30d2a4a9c45c469f9186347433f80eb01ce1a7c4168e4b124a1a5c34a855f0fd223cc8b288f68fd31a5433f869f106e1ff4947866d0cd6235442f884d072a0e44451838920ba0df43f488bc89c7046c27184fa924b1a5c951914f12494a8e34a89289e8306541c4837c9da306047a04e199da2148a68ec695118622e407580e70abe235429e8d1d00ea0d7c70c4d1d918622e446a853d01d6039c2af92a9255601cc0388d1d11720d7c95152aba2a61a5c46451538b46454a954c8c3119e22e46ef868d254f14f446a4f1581fe083478a807ca54b100c23348fb91f614f4482512781ce009c89386d3071a067a951c07500e6371c27a8dcca54301cc03886710cd20d6294fc4f5105545fe03a807300e21a5c942867106b940fe1c3903e90ab15fc428885310aa2014409871122fd4a6682182a5239d410e310904298370fac60d52318b8e495260fc045183d3d960f48f64a3d71be48f54d618a5e48c266dc2051ac1247e1c38cda81f703ec48f501f8c3e407a80bc0f9202d445637a9114a47714bc91d502b8d22) (ReplayFast.packedGroup 6 0x1d1c3de8426802307740768c15002243548718c6d1eca31c49948c8501220bac6338c75067612846359341020607cc8508d408023111c6418c150b2e16d42dd85b9190a31ec25d801118ce07d463580ff1c7231e407380e1166209dc9948349029e42646364011888e320c2da8c850b7631ec25d8c150022320410281f9094231aa008cc7b09ea32142cb81dd028e1d1c3de8f5b085201e400880151a820bc49ab4447982a036c076828f18ea31cc19f833b18ce0e6c7348c6a884b03b413d85b5246231ec63f8c83029a319c21284f5190208140fc8c6b26160e6a212c0ed029a319c641827b0b2e07740a387471d121ef438d930b182a111c040800708493d96636828d05123bee6418efb18e53d667ac8c729eb713d421347f79eca31c2250c39b1906305407f8c7701de2cc43208c6d051231cc63a8efb190a128463d85bb0fed3bee06d80ed0b6a3fbc19390e307163f6a250c1dd05e212ec25084f5190207fc63490a10ff3023c6a044a189423bec048872f802231c4214859721c519061cd8c83182a03fc076823f2286435463d85970b6a321425d8e39213631e21cdcc1501fe31dc3208c8507361fe41468c6d21ba4d8c2cb8c7b088e1cbc64081ff18d23bb43a38e890f7a1c6c03e800710351fe63208c85182a03fc0ee80ef1eb631b40208eff00f631a438a871703fe1cf43d78c81028e3bdc27a801518f631fc2e38fd5180a31e43fc8c7c9eb719046428c1501fe31dc9b18c7b088e1cbc0418c810e2a07fc39e87779dda31a21cdc641190a305407f8c7703ba03bc0768c7305c60efc147839b1dfa1b543cf878d204a3e7c1b382ad1cae18f463885c706d231ec3bb8c690e5e07fc64046418c82305407f935f18d207fc64084bd26b631dc0ee80e701c2019c5988f99051a31b463a823f0e5e43741a0833918f6170433a8133213231e47ad90e124ce1c527cccc77190203fc0ee8efd0f3e3d621cdc0ff077e0a3c7cc839aa6c703b42e390d48e5f03fc0ee80db01da111c27a84b90e5e0b8c1748c7318e24d8615f8322a6bf4d6c60a84b126bb048c04781dd1de94d6e60a80c505d60bc41728c7118ee31cc10081fd18ce31a485d8c6d00820a3477f50bb875e42ea99ec075110603cc17b8640a36b040c41b40cf848e31c411f8c6d005e00a499e85c7019e46d463d533d848e31c411f8c6d006e00bc014924f18f613d46408c7f09923f8c374933d1f36045a9acc5c7249d4d5e9888c769c23111c143859d1c214d5677b8c7f03c205bc635535382260bd47c8cf9118e94d4608a8f8ea69f12ac1f68472a69b184463846418c8231ca9a5c3ed0ff11d0e006800f0e854d261df87bf0eb21ccc3cf833f204a3e94633836718d2350497c8119266121260f0934a846b4d2463340cf8b6a320c06f80db01ba035c0678c15266e4c12067c5c718f616d464180f50082111c146807f0e2a3c64067909318e5033e06784ad096231ec2e38c84819f045463580f50e7a1ecc2cb8091046a31ec40d80151092033c1748c7706963bdc633484980ce21243df934b98ce078c9a4c34b18ed08d602085bb1906113c04085970e2a3bac11a8c6f0b8e16ec64293478c7e320a11ac23505ce09fc13653439db601fa99ed34101ea044c60a933d18de03749a38c7b268609ea9a3c11518d6044c60a81e10122019c07a8445105613d47998c810e2a1c643df932d05d631dc9a2cfcb19094d0e01b80df08714d0625584ad267f31f46028c7aa67b0b9c801533b867a31d299cc2050dd2184496c8560a66f01bc08980f2a66b31c4999c2bf06414cc60d4819ea65f078c17187bea65b02441748f06a65709ac76d8082a65309fc63a833f18dd426678b90989b6f01cc5988db700f631b401d823f008600e478b8c789dbf3b7c10945bd8b7a34b2993d2ff18cd4c9698c8c7302120a24020807f0e2a1ecc9908c850992130c6408c7d0fd213d4633932382b231fa990c64318e54c7e0888c1526320a240208080a63b0f3463a51b59fc646d298dc64319094c662229317982a4c560b68c7ea6270cfc63a5311867631d2987c45525d9005e03587351de21f1400b84769833024460c530d98fe4c2e0b88c74a61304241778283260f11147dc50358b2e0b841ee888300ee0c1c39584ad096212bc63d8c85190201d498381171fc640d463b43dd8002003c1ee5035850a165c81a8eeb0e2a3db2983c0750b66320c4419163260b19146395303a1c631c2980cc7502be31fa97fc15b18e90dc61b8838f1d4116ae2d885aaa5fb114c6924d83871e02ac0ed4cf78aca360a54fc9b719ed29fe53f8a9ea5f72a441ca8a74a5f303fc10652f78a6a127297ac48f091631f2848c3eb21212c9658e841716494bce26392310b8e00dc21c52f182363502877c0f721dd4b7602b8140882f016c1f98416a49f131c21c5239a1c6437416c4d7b80b63d7261dc015084130d661a8db31b9e09fc6284c3598760a1c1408c349877367c1468c3c987348e49274c279af60a1c6134c29851a0a046144c318262067a145cc3905164b746188c3905164b74619428b98720a2c1468281187530c61428c30a4331a4490c52ef86c60d4a7decfbd0e4930b62228c2ca5db015404452eb8a02155a131c415006e098a974c021006e1052445c3952545220e441888aa5cf14dc87e52e59d7619ec83552e389d2)))) (q (q (ReplayFast.packedGroup 6 0x31ec073812b18d2023c06281e9262631bc035812d025e1d4439a87c507de01ac0088b3108ee141c42e86750c1e1de242ec6e50ac11fe60c480e7025631a404780c503d24c4c637806b006a04b409787510e6a1f14640885d18fa142c23b83ef0ff12176634883b80d618443bcc77918e11d463a88c8109721fe69278c7a8ea32cc49278c7b0ea212cc63e47518c7a183437286748313039c6428189025631a404780c503d24c4c637806b096e1cd43e287330fe600d43a88c810ff2168c2cd8c7b1906301421a8c7d08a6142c6968c788ff31b5c06289248ea312dc01a8fd118f64c4c63785a300d604ac634808f018a07a43998ed5003e37641398c710466190c6368d4b18e512de25d84b7267d062634b812f025a2cc42c1867481a717042e48674818b1d4464287f918f60314069811900222cc4198883b0b2e16d431786310312320c09784e718ce158464081d30e8e1ef42218f5a9077031416e803304f51d46178875118ed1fe60629357018a00d4178935919091d4698880c4888f111422345bf9076319a0c4c5bf250d031663782e718e20bb463b80c506ee1fe41778c850022062464086e92672139c2b0418998de0b9c63882ef190a184463e82ed18ee03141bb8c6906ce1fe406981190a1606243a887c508ee11d41f790b5108331ec7ea8c7e818b31bc1708c73002200b416e87f9266e30541768c77004e406463580f305ce31c41778c8501a6031401a803316623a8418e905306621ba4373862f190204bc9278c67253e31ea3fccc6f05ce31c41708c7305da31dc1778c85018a0b7408c80111662132464087f9108221741dd833118d60ef41e6860f0aca496c1a78d0918cd21061778c85098631f42638c7b07de132464082e718e20bb463b80d302320d9c1bb8c690a1606243a887c508ed1fe6177863519091b9e37391e68fef1bac33486148eef07c419e8c768e5707bc0f28c670c834c8c6354601806e493c21a8601190908d60f781f1046918069a385b988ae31fa250c5fb1366320a212c1e10232000c85093311e8d00560f6806901ce109425087150e321ecc39e8ef7001a00541cd8c8525e631ec256881b265a165c98144a181ce2cc480e8c791e2e01f421d8445089e31ec64185bb086910960f6806901ce0004003800300823bdc63687470e8243743de8597103631ec2e38c85073712c41788f0686b731dc0f68c6703c6055e0ab8c6a84930a0c11c42018b6630120facc3b03a5053e175829881c33b546ec4011829e00441008c7b01de112c1cd8c7e8023039c1008c7b002231bc07084b1095e12ac6428c8118fa080c0ff83f918ce31a40fa8c1504923bb41438e8919061c6c97e901d18f107d607084ab18fa080463d8c7f036f116473e40e181c2053e60a820118f6053c63f40e181ce03840478001001a31a40fd81fd18ce31dc6fc900e81c306dc63580e701c2004463781dd165e2ccc0fa8c83050e09243958c8105da0b842b280830e361d7c731821283ef1f5426b41f5840231ec0fa8c850b6631d463f845706b507d6073820118f60044637806b03ba03bc1778f070e32407463c83f11f8906de073801118de07740fa81f303ee16e463340e78206041c07340e18b2e080463d80e1182a06dc134c45918fd06de1008c7b01de10da070c597040231ec0088c6f03ba03bc07081b7086641c41f88c7d18f2024c0218c7f0eee20da070c01118de0bb41348c77084a03820dbc59718fe080463d801118de077422b8451190631e41438043106e024c0db4201802231bc03581dd01de03b425684a118ce08040fd820303ea31dc6348c8118d60bb40478565020e3c1c06a87bf1e063d5c3e68641182a111426b860118fe1fe464288410b2e167431e8c830daa117463c92f50c221fda420c70508460a1c1f58c8308ba31e23fcc641182a11140088c6f00d6128463381f518d6041c25681fb18d2023c0ee820118ee0bb478387191e06168c3c6c07d000e108a300c01118de1284633820118ee0bb40fa8c6b020e190460a8445095a31fc3c685a30c0232123c6c7050eef0a1c63a8fbf190518062508c67002231bc100820301de03b42cb859d0c7a320c8cd86008c83128499344bd887a3f72250c4ad002231bc0ee84a118d6041c25e84f5190208140ff85b998ee31a485082ed0ff112f62508c6b095a041c4158446894312b40088c6f262a07cc0fc81f7182a31a46408c77020613d44204429897210a463d4447a61a3052214c4bd096a321463e83f91a49109676e808287373f5463c43838b0618442e64249802231bc0ee8203040a319c2e98c76836f301463e4145820a0404073d31718d5038610081fd0eee319a008d313261a0042067c5bb04f500466338c15019e31ac0fb8c7703f232040f98c69002203842128c851dda12f4178874526ba1e7c0808f5881c331ac0fb8c7703e631a400880ef01da039c0708b2f166609241238c7107060da410a8941036e1d5c35e40cf982a004407f8429190a109411f824718da31c4020807b0e2a1c7439e878d019e31dc1cd8df71df5033e0ee81fd019e42840a24429982a03fc0ee84b10852000400180411a8231b417282eb0c8231cc85d8c708853004407f81dd085201ec00690de8853019c00881dd01fe3bfc7778c6905e207f463b414f81de036c22c8c5901110046986801080f3) (q (ReplayFast.packedGroup 6 0x3a47a947c58bae45fa2e2c84f18dd16fe761827a86930d2431f8c848693220c9868c1500220be407980e70952131c2618c7b18fa3dbc3dd8ed5069216fc816804118da43743e28c6e8b7f4c3460a8287051a31bc86e8c6c8693220c9868c15098631f42638c7b1ede1ef438f87bb1daa132464084a9089e039c3e28c6f0b8a01f49868c15002e2cc40018043008231e4636823f21320d242df47c5a61a384460a479f87a231aa3cccc7318da0bce17993608c030b94783414f86460ab40a74447847e3412220c45b0b76423c21b4429895a10f47bf442598f631bc2148c6d084a4c6a214c2e100da039c25480df0c86321426184c918fa320404984470e5624f439987bf0b3a3b5438a8c8318fe1f148048c14884b0b8418384c318fa132464084470126039c254930d182a0104992883703ca31aa11acc85098631f42648c81012601b407384a9047e091c6368c7105be08d4399877d2125033e30080ce86a3213c2628c73087200dc92a931a802b31d41a8801518e50d4617482950122212407f807300ce005c008830706a20a3c1448c75190631b49a4823f095210943cc807d085231e403084408f3312a403980170076010c63c8441a4d220b463e84b318f510961df8715084a1e641b39024885310ec220842918f632042dd8fce884b005c00887150e361e643af8fa525f24cc46344351909231cc0a2801700224c4463b83bf0f3e0d4463a833f06820ce46338db7084a437a3cfcc7718e2025c63491c506d221da1a8c849028a005c1b3832d204a1e6c3cf87191dfa36dc1a88c66909f31d400ac33f06760d0419c8c67002a31da3a8c2e10e321dac3a8483b85060b840a280670b2e0f743df903509621fe664185b319091cbe18185b50fc916e61f892fc869b188c19140c798d6031663f816f18e901960f290d2802f031c63d84ad01ce031c63d801718ce31fc3978c6f069a32040328c69023203140f081ed18d631dc98a856d107630543a18c8518fa168c1f7881b0f723a249aa8c74818b005c63380c502321fe42dc801718ce031408c8d41018e31ec3978c6f0b4618941a68c8100ca31a4013802d0022024404988cb18e231f4260851f01e63e2c309918c8b731cbc637834d1902019463480c718f6004407885b90122024c6388c7d05fe147c64285610c26168c8c688ca8b73005c2dc8c6690870244132c2651bb11cbe073801718ce031408c872f182a4c5463581e110861fe664287f91a81210e9a993208e5f005c63380e7018a04643978ef503da4d5a41dc4c90dd23e6a3a1c4c125811cbe0638c7b088a0d34640806518d200d40088093000231f403e84c10a3e121c38f855909121f542b184d6869b1d0c637872f002e319c0f780c718f613d40328c69026604c406281191662039c0a48091012631c463e8613069a19d2397cc77018e31ec08c801718ce074c3a387bd0e821d0c63781ef09ea01a406280e702924cb43974743818e31ec41d8c850b46005c63381ef09ea031408c80e70e86052241dc01718ce07bc0638c7b09ea031408c80e702921fe6048809318e2184463e4065802e319c0f3808f018e31ec062811901ce01923a2cfcb190119063748f8a8b7304640628d408537037c21842698c864d120abc37718e1031e06384c51902005c63384a903de039c08c80c5097e31f40498d40818f00d421886411d121c6c1348c15018e31bc14d8c7318fe114422b815718f111de4168c82853700cc14d82f508ed031e1348c150c823a2438d87451daa10ec06287510b7231cc063829a8b7310ec06287c5050e16e464147c58e6a01fa3a8c28304921cd6002826a8c83005c633864101a2079c634813102660a6c6398035166210e41fe931a8c83005c63384b782323bda14dc01718ce01a40628035096e0bd417b82f318de31dc63881ed01220a6c0738f06896f005c63380c5023200d4013802d00222cc4079933701ea045460a8c6b03c23bdc6a08e89011e000438d8c6900fa04c4099843b089e213c6414477896232142e3827a85371dac7d88dd882af11346414017802e055c642830318de0a6c17f8c7105f231cc769828325fe305214dc01702ae32141818c6f025631a41828c7705fe31c41b48237018a1fe20abc477002e04ac634808f025e04b40628b310c8631cc17982f518e231bc14d876902ae165c78092ff182a0a1c64184b71d0a31ea25bcc6f00d612ec39680ff0c81055e14d80170c8631cc17a8c6f00d604ac6348477011e031425b872d25fe31d460a80ff02ad0a6e0958c69002e190c63982f718ee0bcc638836905ea31bc11b80c5053511de00b80f101ba04ac634812f025a00d4013802d03d6077c0f48c8118d631dc7f1931520320c046428c1518e631bc23b930918f511de0088b31267a320c7428438831331f42cb8c04802f005c99d8c76802f4c4c637806b025631a404780c503d2062407380170952131c26484c30e6a31ec6408c7d0f8a142c42140178312039c0958c6903d24c4c637808f025e04b4062802d00222cc423b859707fa16ac63d8c830ef220ec63887510c22320463e84b90a16005a41dc0c5046e0da478087f98ed20a6e785829a8ef30044142828718e64cdc60a47518c1e1844317867525b2217223bc18901ce04ac634931318de04bc09680350ea211dc41d8c7c88ef00d40c487f9249e) (ReplayFast.packedGroup 6 0x4c446374003800612b463d80d12602319c00a80f501be037406b930d182a001463784b10956321463e83f90ede1de47e18c82800b12b463d930d182a12bc2588c81190a171c1a84003800631bc98880128007004c9808c67002a03d49868c1500ce2cbc59980cf077a000c38a871b01ce1d7c63581e125f21efc04781b48007000c00a80f5261a305403d814500020012073c3cf18e9033e0678c730006004c9808c67002a03749868c150022039c00281e703de31a464081450e2a3bac0c48c7b2612321437483bb1da6055a0c4d30118ce07bc64080130c8a190c3fc8268828b00549808c6703c231ac0f78c8101ea4c3460a901d010631e498c8c7b1ebe31fa002c0cf18e6000c9808c67002a03d406f930d182a019c3df8f071dde341c38a876b000a020c136843b083a165c21b8c7a81cf4c04633801501ea4c3460a80cb0edd033e001930118ce005407a930d182a045463581e10edd000e9808c67002a03d49868c1500ce0a0c13f8c7318da045463581e1019e1efc38a80e700063502067d30118ce005408a8c6b03c2033a073c01501ea037c9868c15203a01f463c84451081004e63b801318de039c0c48c79002e02446388247012631f400a80d9118631b40478c69001a00049808c6701be4c341a48c73022e31fc0a287150e7a3f5463d81d3190208d62b68742828b4c3460a8289002a03d406f807f263e05120c4c0e7001a00049808c6703da005407a930d182a112c86f807c81cf4c0463381ed002a03d406e930d182a019c3df8f070e2a3c0c1a480e718e631e4132844d0512320c636914321aa31ec2cb842881cf4c0463381ed261a3054033801501ea1efc38a80df01b2035c00b8b31069231cc08b8c7506720d040738c6d00820a2498f8837028b31ec227847681cf08fc84c4013a602319c63b81ed002a03d406f930d182a019c2e99003050e0a0c6368c8318e6033c3df8f071a821c543b580030026407403e827318f211142cb8fff18f5033e00a930118ce03d49868c15012200346388ef71ff23a2463c871b203900560678c7b03120054262872b1901005611a80cf18f6039c00a8c6f05c24c3460a8283028a1c54775826b04e200142cb8c051f6631f43cf8c78828b033c63d930d182a039c00a8c6f05060514132808318f210ec7dd4189846a033c63d80e7002a31bc170930d182a0a0c0a282d518f2010c225883707ba024c0c442d585e631c404c8235019e31ec03a80e7002a31bc170930d182a0a0c0a2806700220fc416a8f07012631f425f80f305fe321417d859707ba10ec73e42fb819e31ec0498c7d097e00546378fff1196166c64142d5819e31ec16a8431019e31ec07384c726350bce11a80cf18f6039c00a8c6f05c24c3460a8283028a019c0488c191e0e165c38c826518f20fc416a914526350b569868c1501ce0054637843b0ea10996021844b010108d663f8235095e320211ac0cf18f63d7c63c930d182a010c06880cf18f6039c00a8c6f050612ac225808118fa1c5441d8c04819f106c073801518de0b849868c15050605140089309084a11142568c850e0a165c0678c7101320bfc079807118ce08d442d80671e0e20dc3b58734846b07b463b81ef0e89053e28a81a0819f00546378237261a305422280e7002a31bc1708283028a4caa063cf03085100569868c15019e0bec638830118ee005406340cf81ce0c1c06793051905033e07380cf0b6a4c6a067c0cf18f6039c1838011264209ec11a87e4819f16ec06740e7a61a305463985c518e616bc03a8011029e039c25884ab190a31f417c809b01e5039e17982d518e20b9c048930d182a039c63984a100ce0992179cc7518e63f941ad414f85aa31c411b82e7261a305463a80e718e616bc03380f1095213142638c81190a053c3bb81ef18cd053e04887330efa053a16ad30d182a0b5413f879885ab039c63985af00ea12840088c7505aa1edc17984a9098a12fc2638c6d190231f46428233012645241778ed50e5e3bc216acc7501ce31cc2d7807509420b54641930d182a019c0088c7101220b9c780876b1daa1c742d680f3095213143998c810e5f1ddc89a8c668b5b026c2d688868e3b31c404880e7261a305403382f905ee321463b835b073516b62d685b30c390bce1798c728b5f217463d84a1002220b463e85af18e202643db8f7b18de21dc0388c67261a305438e884b05da212238ec1e103da1c722d7cc7b09424c3460a882d18fa3dbc3dd8ed50b5e376463745af852a20b442e82d5190600442d7872f0c3920b663d84ad261a3054073885d00ce004404d8f7b18de20b443b8c71064e3e1c63a82f7190a31dc1ad883c90ef00448ac87b6905b2174008809b1ef631bc63d84a1105a32149a684ad261a3054073806718ea0f3463b835b265a1dac6ec482d895a4c3460a80e700ce0bbc416827f18da31d41ec83cd18d631dc0f182f318e220f6996876b107921760788f9090934c7463b482da61a305407393068f8b1114040479f88964bd41f680810ecb311438a471d8f3e31da250c71d0b2e12842818c7e8e3b0b542cb85fd1905096e13f82330082020412d87650e390b569868c1505aa17121a4d30d109e305216ac349110600442cd859d190a31ec17c82d486934c3460a834900e631bc14387c5110909be137804126851f1663a83490f8a))) (q (q (ReplayFast.packedGroup 6 0x8dc17382989a9f18842c582a30c2d352e1c382a51e89351e04c8f629a83023c7884c318956041c0328f7495cb07f41ba8c30914711144514ac58a7614e456249e7874a0e141bd4969a4b233b48fb89e712d2027c5724d1783ca07bc68b49cd9322095c4e6478b8bfe1e2a69bcd3703a134fe0e881db0a5e49aa69bd14b034d349e0308f8c9a4b024416f8f06996f02440468cb698b7128c62d849c9a470e3c4a84d1d8d2a152c6ea4d1989020012686c76f0ba9342635c86bb13e5341e33c90f2997b07fc0d14cab9d521442642c62f2045320e0888730990336c46f9827d1b9531fe261848698fb081c78e4179860a0eea013c01b004e01bc0bc4c7b80c23de20bcc14102f11e2e03d8e248633041418c878b042531e624684ab0ecd31de1ca86b7107e3b343c7865324e531d66948d190b1a348a639c5e5240131c610583c29847191431f8d88904b353c69e8d471a1a20946114c6fa4aa0d724a7ca4f129e082c5034c6d8c2619d2174c2ed05d236ea635c48d21dd31a609881a495ff2bcc57f4ae189a6133c5704a8183be2a0241ec5831079128619884a08e97077c3a54c678d1246ca616c443185911f623e8d26960b0e1c5824c6581224542080c1011ed9316614190d0988b12cc8b34c4189164d3a040c44f010111de1b18476897b12b425e4c3f8a564b3a61dc0951ef930de2c18c40985f03dc69b4c2b807a34fa479c4ff25551a7e0d5869e80630d7c47940258062009238ec1b90e3930a60468d1c834f07ec0d3455d89821572613c3892501306633b9040982b1a3c8b94025803a0092599c5311f112cc673e84a2965f043461543018a3e0c0256dc05d1d612a0607c92d687a70ac4795408180820a3404041c383fa42920a7c1ff024a070c0a743cb87960f4c36948878cd637fa2edc57f0bb6221a53cc40720d11436245850c932711bc97b49418d064a5a1f0c6f907c124f62ed869c910f1fdc74d488585de09ca236c46d1f6611aa43bc5f722251cd61c6873490bb0d8490848558c4e21548b2485b8d120e5479c91611d59213e2988fa0909b060474a4849a1621a6a3fbd18f0b1d1d8e2fb91d8839b0cb409881cc84b309f411982b5008e1da43b182588aab15543fb85270a4607f433586f2908321043fbc6cd0d861fda420c5272322402a2d7c3130b5d20f631790230c3a20ee3108e56906f19e433d8ab4905b186c30a882b85fe18f2410c0911dcd1fe602f84148fcb1a9c36947818afe11323bec67b20ad1de60d590a887c30f843774777874a0f848f246df8df20e1489545d380da174a36ec2030abd14761ca86dc8057147435f86e90ef213240158f89058100ae28e86630cc21afc33e86c700561ddc3bc87e5060a0814374877d1f960e3404b86e9040a0c142648f8b0a3e06547f0835f07d20c6c3018e57211a00dc8f1451d80561ddc18282050dd21de43be87e5071a05fc04b83910992189429b839f19320b0437f8fcb0d2e404c33a832b068a0cdc1f4830702260c6c2bd851d060e0e7c1c8902b0bae1e0476786de8f03191c40f88210f2220c41b68a790f022a0228ece4304be147461a8647103e20743c88e4b0dbe0db44c9451d84be30d42f984ff134617944d2402b840a1ba4264855f1f961f943fc807300e216c428e8667005514763f286ff060a081437487790efa0e3406c91270c42443418282050dd21de43be87f90992158428e83370b551fe67e5807500e61ba418284c90d2e328a3f2c305040a1ba43bc877d09920eec0ca85608f3f12b4415479983c2083a3bec1d71dc245a23bcc52f0a6637823bbc6e9040a0c142648fe3214a025c7f38ee121fe14bc78d43e18df20f8c1f091630dd91dbe1fd84308ea3285c5068407141d1d1608680be8e87016c7e9473586be43b2399c4b5215907560eb805703a91cbe41386550b1d1cae09281a08e3b04940f981a08e17015c05d45ef95e62c0a03dc5ef00f51c1630f91708c03162c13645d3a12212ec38545c586ee32622d7c5e90c4e35bc73c45ad8c420a941c382d8850316b41408c270aca36841438c36850330a414682810aca30fa2d6c5ad1afa15946dc45ad8b5a09fc6c085651bb916b6617856518c912868d5908b073e04ac871835c88ef140c34886b4829b0534196917a889b101c2c744258caa395220ec6c3094d0f763428a38879f0e3c0ea43cd845215e21adc64d1e490d4604d84c1218103460688cc719560abc65e43498d821b3c1f04341870a0f8a180c1ff241d0bee92a861685e7188494a82d30c4a445a16ac4db080e13aa160c2050abd09c631082a50c3509b62408ff284d71ae4134c67b1cb5091e311924a836b19c43348354831312bc0f887be82af0c148624145824a2132073c1050c0103460688de3056636b2068c2b505623692067c6c324f103160838ffc80f72b6c6c8401780b649a200ac63d0986186a009c10f058642f2002c61f2045000e0028003069231ba008c37721964234762852f1b05000e63a930118ce4c3460a80c5002a03d403d8c6d0082000c1768c7705c231cc1e682e718e2004c00b801106420b0477f8c6906ee432c8a58ec480f7000c1768c7705c231cc1e682e72669004e001930d182a004c63782e105da0b9c13f8c7318ee31c46368c75079a4cca009c003261a30549888c7705c6213c639400598e6000c1718c7705c2) (ReplayFast.packedGroup 6 0x348c867895892030a948e7827091ff49c47a4488d902e0ddc48d48178c3e120413686190b063f2a316d0471f2e19bc40b45c18f5630621cec4c90abd031e06386b71439031e06389011d5618bc312862d111a23fc582839d0a9617044fe8a15142e25144de8a19041617644d148ff873a393444648178a5a12041368e350a4d18b6063911d1119031e47f8505073a1adc4ad85970d26160c3178705181e103c5f684b112021bb45f286c105e2408c3168e7d102e031c5fb495b80f617e460548d58032323c46a803891ff0e7437b854b234a223247ec6751113006478945718a9615c242ec62f01d51fee2a590968dbf1fec947439d8dbe22341ce83c187623aaa1cec6b9159a2174326869b10721eac35c85c1150a23fc47e86bb0d6e268418b83c1073a0f2242ec6b90dbe22244ed863f10b9222635c888d01d62224565485d8dbe1ae42e08a85055a0c541908bd08dbf1ae444686df159a0ec442e46df8d7218bc56586250bbe1b7a42ec6b90c5e2b2c42e88898bc6268242ec9e70d7218dc312885d158e1704542888d18f2036c0fc81ff11120a9453489db064a48ac18a8b750416256a444c6b9111a0dfc1c4888912b6082c4d14c7990ba486a534c32d1119279e35c862f0c4a29a48cd86df1599217634a86f7111a279c42e854f1fe1279e1d986370dd9268e58f920b1331217635c885d20562b32480c3b11119217637b86b910ba1794564485d80321ae42e08a8512022234326869b10721eac36f86250dd61bb4102839101e60f04183831513b618841528d4b20861864057858911f51b7e32686b90b822a1442483171341170600c888d0c9a1ae437c8385074a4b544d185c10a9615442a7885d159a1a5437686250c5e18dc56580f30bbe21241168e528b831ae42e08ac71346223436f866d0cd21b9474383010c2a187c91b46df8d72170442e8acd134622341d283850df2193437686250c5e132456585df10920c1c73a83e48b83268c446855306be00641d292d50b821b7c8f5866d21860a9c4f3485d803221744464c5f803221761d292d510b929a68cd86b9159a177c56549a3911a1be48d248cfa3ca19ac2958e189173152c87e48ad8c5e4492453c3ab1995223635d89ea91131aec35c89db070e29a243dc5830c5e185c3609124873b078c42482f10962041c1ce48738d7239720d1c377034521be08a912c8e1f160c310861d1cae4682204c3eb08111a0637f822b07c5108670b8dcb0b46389a074c6ff071a3c2200cc0191159009e13e8b108037188430b4019804e006c3408018804f009c1af801a81b31ae434e407589fa3ad2039c317230d01c67758715049100a6091802880df12b421040298a0e061200dc86f0052006c43d826100e20d8c07480d900e601bc19385fb051501c64538075062e21ec1b188cf00e601bc07480d9064e00a400d826100ea0a2c2eb88a700e21c3c45c407590f60d8c44480710d2e01d403989a3111a160c7274071914e01cc038839125520cb462f8873072a268c4464c5f914e0c5c039869700ea01c41c892a90ce21754312917f0bae21ec1b188cf11721a144244c2d871e02dc31182da916b1bdc904487b916a21ec61688ce804f13fc0134c2d80e201bc616820702e622e409b9058985b01c403983530722229c82588b8910f0794107402780e201bc0bd8221004d21ee0398071110e4a848e5923d1cde140c0388073110e4a848e5923d01b240ac6ef85370f963e1c039806f003600a4130887a934b15fc8fe49a380ea01cc4b4c5830c5e463249bd0631d3523d62bf85d90b1d20ee196905e8eef19e48c045c9a38e40521bcc67506f23a622e0c385074a0cd43bb44558c2a186c17f8e9884f3374c6168c5e839b369c3568daa82ab123440c41479ab61c342988f9c81a303442e085c708aa11047e48279028e044c630832301120ef472182ad0716007c028833902aa05740b6843101de12fc26281cd073e34fc0cf893711e907361c582d107c5055615680d1086211042e485c708aa12fc26281551c7e05dc8fb834b1c5a365c6768e331a16123c0f88b6a82ab05541e8821f06ae073468788f500d231e20a3c5c10b8e110473e814724320b463608614828f11042e380d1067238aa069ccd103623632068c17102d60d7c1b180d31f92111c2208c6106720b440688431098a15cc8fb89c681a7171c06986cf1a5d034e06981470b8e1b34697414786c60cec7e4817102b605ac0b285c70882051c3608d2e86730ce42f289a2867317cc4d185e91349051e33286d31076199436985c70b921bb40ed867306fa391c8438575028e187c4b44147855a051a069cd350672034a69ac6c70b8e34be73e902288ab015422a808905370fc422a829a9a2b38cc21e8e36828f34e46cb8ced2052342a03cc079028d326e0468093193530c628d84c115f52bde2b28c30926f359c70a8d8d19a2079c49b44ed96022bdc57784ed160d24de02481ad126d1cfe39f87af08152b9e4d485e915cd1ca6255848d09ae1ca40524c7999da39047168d0b1c7a03f41788c7889770fac03684bb1e0918ee37b863a99eb19d4647c4e709ca00e247acd2f191e345467a8d3b11ea34d26c1c685220531e60228c78933b191431f8e0892f325e418a899c80f312ec03c45718dee15c26c0c4991a5535f613884c3208535be02c82608533)) (q (ReplayFast.packedGroup 6 0x6600c8d4692bb006467a495b8032323a4abc01915b5070e00c81c287c300641f0435180320d4200bc019002d230e00c88c282af00640ab494580324b42150c0190541250600c925c926f00648fa431b80320c6a47bc01922c522e600c8c26842b006410a48ab803249a21d0c0190741219e00c925086670064199483d803247b241bc019223d1ede00c87b68fbf006486147db803242923a8c0192031197600c9032878300647f140f3803203ca01cc01900710d1650789fd068a0f041b286f504d220dc4a28a150416031c8548537234917e61058e3a878340ac1b24371870e0dc21a2c3650cfa09a437a85f910be197441b80c7108a1f7450680c7080e1ddc1a2862f0781197633e82690dea217c3a845f986ca09a41c492450762476c3048eaa8ae331f42bb44d99112410a226caad09a22b4a1b8c2a523b50d9641b85f906ca286c34280c718e61a721b2c0c7230a2b0a1a2caab05aa2b02134ca0f04d20d1441b80c7104e1f6474f84031d3628421a2ca0f0ae20dc41a2865d0ea20d9474e85d7141a46ec3ef84070a6e1a3433e84d109b22af43ed8809089a23d42be90db15a218bc20d8eab23424a4c618883c8ea3299c554465da1fa0dc22b8c371117209a2278d00b0a4d0dc613483710a9613c42b8826906e2152c41b80c7104e1f6450684d985aa134455e4371868a09a41b884d909e32a8c2688ab289b309a41a2837109b22a0c2688a8689b309a44f583450ae220dc1b88751154a031c41f878f104e1f648cd8391080e439c27884d90cba0db40bf85250a5e3c7426881ab12b91d4606388270fb20b545064571868a09a45548a6706e314042b8434584d220dc1a283710ea1202e3118e8e8ea32ae406388270fb224dc561437186e217e22b8c52b0ae10d162fc8837018e0d148c28ab8868b17e441b8345106e031c55688270fb20b5456145f995ae0b4606382d08bb7188c8ce42d1a19e2afa134c2d1106e031c134868d0bb617e45588a6520e62abc55984df0a7221344ab870f871a14d447b45f98bb609a42fc868d20e60eac90d803181da036c19180308de7187c95245f98bb609a416889eb14261bd433e8e6107161a3441b80c709ba0d942fc92e7109917e600c88670bf1176e50782690bb6175c1b18e9c8bb709a4168883713d6176c4fe89bd018e484a371c61f1909176e50986f5091220dc2ed818109ba031c414883f109a1c44753878f0a6e40dc3e5919b0c4a0e44323836f05be27f44558af71e39176e33e8e61128909a61348a0e88f7188c05b82d884d320dc168826914360dc641b8345818e4612134cac914d60d1456a80190c3e321423d846f0c5e160c30b869509ba031c1348873237a060429b840312be1bcc1dc8ec121490d1656b80c712810b465068a0f068a0b441b885db080e1b8c56588f510161f7416a8aba8dc729b42edc34502fe20dc56480c7107e46f4753848b206d0dc6346867d22a6160c64c81ff213e19d2168c6e306e109a63178583107e09a47538537206e22b423782d086e301ec4d0807b13b61d444d14345868a1994335866f0ce60dc437a85db12b6454c3178c85107a1c3c1fd84c51829256e5068a0f068a136441b8a17080e29a4565910911e90dc61b886e38c061b8a4acd1bb23051b8e93a8c370ab620f21b8c0c700f61b8c03d837113b5176e3358afb18623fc21b8c34509b2268c20380c721cd0d161b886cd0bb625642c18c850ab60d124acca0d141e285c3a8c4070ea22b2c47a880b0fba3a6c55d475194da285a2fcc3ab07c1176e1b886c90d861b342ed86930b0618bc64286ed0ab64a4a2edc0c700f61b8c03d837113b617e403d840f018e268c2038d7112b6101c2ed818112b21d424adc77715951d464b0853309a22b421b8c3710ab6256c8f7848708021d441a2c67d0d1a19d431791a1068a3aaa4adc3710ab6279c5568aa90bca256c3418a631555279e1b8855b13ce298e301927493cf031c4f3807b018e298c4d18a6d880e46f21b8c3710c3a1d42534c407018e41ac6124a6789a22b3a49ec6350f9518762c1862f0c39176e2038a6f14da176c53346e3955a2864555437186e229a4371867d0dea1a34755919b21ae18dc304860f0a6e0aac3698675071e0cac50680c713ce20dc50b893d141e13742038959018e21345364959818e1dda49ec0c712b2255c4b0883f09b64202371c37114d2031c3718aad15522aac341893c8dc70dc43718a698d2618bc8f48c848dc7031c03d89a30dc6298e55c8ab714331a0c34e49a1955a268455549e795922ac456592290eed276e55c89a1156d268e03d8ad715aa2686341895b818e1a721b8c3710cfa1a347058621190a1d465068a17141e1b8e20380c70eee28621b8c37105fa0e4414a8837018e256c37182ab049a268c3a889a0934740bc3638c848ea30bf4155858b049a01ec2fc89a30c2a1b1c3a849a38dd21b9c5b78c010a163042371c621190a1b8a4d0cac915622b2c203877692b7031c5538a63030241da1b8c2fd06e21b1c31087518d2a3a62371ca1b141e28643a88a170bb628421b8c2fd081e0dc4155824f049a1ba431786e70cfa256a1b8c2a30dc619f437a86d306e22512371c40f0dc6198c30a86e90c5e256e03d85f918022dbc6088bf10a162b249148ab08dc70a8c4ad86e32046031c50d89411431256e06386d306e2) (ReplayFast.packedGroup 6 0x20bc4ac90f313d9036625080d9120a4afc1d284d113010e96482825709a226fa06ccdb90756128468e83a51a1224144d689850d0a03624d6c2571b06270a4d3c2571209036606c8986894336e42508d6d1bba27244d684d1134d272631289c913ee0c4c69f4ddd870a4b6c4f344a19b7212841d58d1d116a29ec6c844a19b720e961d284a1116b18bc45a4dd38d76481a6dcd03d14b626442f68a2d1b6f256451b49db86be0d0249dc2a5120224ec50d84c313b536963018bde9b472e5c5d6827f1655368604b809b0a4d365e1c491da957f22ac55f40638162018a13ac27515791ca607e8728954f04fc5534d918d3a1a143418a3e9a7f1aec69f4ad3a11646ac8718ad2955f2abc4d04aad844a14cc1c68aac95a746241a949a1844a14cc56989a09b131a5c196839f23563b2c33a85b50a4218526b8c6ff075635b45368551045a18da1f0c3ab0d2a0f821f3cc7307cd359e87989ee98b71ae479244f189021c142968271105a132407784f086330b8c1df8318956712043828af318b5233e22e850484eb438c13a88ce942f27f450b49d78dfe2aca4bcc27908d209a2379c9d712f118762c186f30c39351e06b80e3220d18762c1861d0ce921ee04c809501ae038c8e9461d90f630c430e42999da63c3414c49d7862e275a4d5cc05249e186231bc6370c6a03ca194c9ab0bd22bba02cc0590651275e18989d6960f1a0c5834d3f8cee43e2665c25719951b86240852d1236149c33786e10e092e2e5c582b69a773ddc99b4c1986262122583c3171e9529fe2f38c18900f201c413484194fe2c1a378d26b1d8a07fc37845558aaa21023e2c0410f8923b678b88ec9a73130c2784a1798a602644448a17007134d68428f249a5f13244164d0f8d26343a691c61f109d345604f82ba9a1f160c8518e570b99343636285768c0b162c44486050132314a685c95b0a4933d60ca852f09ca12142944af381ba037c31e46059112183c30280e315e51c4e35b871299e7345422484431c5d10ae1fc842b10591136722844c99db187c73846fb8df61aca665c67919e529ee35c86bb14f52bfe182801495e716246298e830c7917be57985ef15fe14e457c4c9b9b263d846284c63806a1052628cc510892112c63142ef84fe0bba642cc851879166e64d859b0b3a387264dcdc70b323742647ce15091e3342642c4451b8d31e600a861698e704549464c5f85fe0aaa62acc531cca00542c48e8298a7185c30c809b11113146719844f18a931362e390be8edf13d43cf42b39b3e32bc1598dba8b6f16dc3b74c43891e43ba001c03f007a000a1edc0ff042509e61ed8278984f3134613499d933a39043218e06984f31442228e1a984b10148ee9174983319ec4148809080a163c32c90e68feb1fd434d4c15876234723fdc6950ff5219e196847d10cd303e34d872f905e20c4402872e98173f2416d4bf78d761a725f6c099012a0b625f2cfc918792f462018fd696eb02dc8ca4ab988c6115c22e8c431bde4b0c6f649cf8626273a437cc2d10de11ea4ddcfd71156091a4bec97d04ae26ea0cbcab914a900b60168196843714ac10d48558d0e21521e9c0f707a51096326842495b710ec56d4211820e08423cfc0ff0f3d068e0fe81a292030e1c480447d8a5a11f256cc26915b1154637b855096df023c64d484d8d762132397c6790e5d00460fe8010960b132499c4945812a251242ac5e910a90416082932e818b0794062426f84fe09ba56dc44f257124de31092cc85df0bbc7dc421183ca0842150d2d305410cd619a8936868b19ac1a2499990721eac41a8711062a443c4cc4ad5862a3ce2569c2250a6640840928ee095a31b0436282d286530b1c1944acd89be15044264acb89fe1bfc7944abb8dfe08ac599483d845605f214ec19b053a149c3398da2853b066c2944197870e00d400f8937107a0a740cb80f28437086c55d46ef8dde0b4a1edc3db088611246294ac9a49e3f443754abda1c62af2116c31b045a0e2c1f2412f825e0d5a517c685145d2b1e02c805d03b5085610a81da95870e2c4f34ac18a661bfc7514abf92b6148a55ec27b05ea0b4a1ebc3d70aed2aee2a68576957327d41ca8a0485f7438c17d417983fa05e2377d1a905ad154634a83b90aa21bba55bcaa918b52ace29586d29563438c86a82d2955f007c05e4aad83aa02f47704217842e0f8a127c24f0c312aae33785229553036c8ff4aa780b6076a552d06510a12a8e03082d8950f148c3648674876f0edc0794a85875a0ebc0794a6f87e247824dac55f03fe14a2265c52d0996148c054895a8b9f081c7a545858b9e173426285848e870b4c6b782d68beb12743a184a28bd717d42f589b494db43f42648d6c94d7132417c80f2914f0cb41cf918b235508a61af88a682af08a40ab4341873e0d020a5c331029529a613b92848b830c542e083c893cf0eac4f348bd8a7a19dc45e4a678d72433a45ec7ff117929961d480f294c714f460b4a1b870e4a6250bc4850c29283605b853503ad27f6318863301e527ae3189141097e408a289c67921ed06ce0d9851293cf1a541af83e093b7063418d49a3a0220f8a4d0cec51dc125862f48dac8dc71204371495fa11246bc616447b871e11ea467cf9505a50d1633786731a1909a61b2834518be09a2250c8cf0d2a46ac87e84a10aa20682467c54b119d))))) (q (q (q (ReplayFast.packedGroup 6 0x33e8d58385065a49ec4f3839f06be1a041d1908b054e0c8c1a48cdf029a0aa460781b506a60d040098c73056e489406785ef02a6388a15bd08b054e0e8c196927b1eee00c499b8323073e0e14154814d181e0d7c0da830713ce1a041a083e7052a29c455983fb04a645ac1ff82b713950ffe35b8a6087f726a42fd8c3486470d7c1cf832286930e7c1c2908b05520cb40a68c0f06be06d47e6927b13ce0f9c1d1847f105a148c7bb88c914e105361f3908b054e0cb493d83a323560e7c1c283410d2e160c1a4835f029a229c34083570e6a0644464821f0d821afc0098f77266e19d406784e911da054c1ff83fb094a119c06c844c89973f044e543498b061a5c84582a7065a49ec8d5819b0692120c29080f30cea1afc28a4349a1160a9c1d1839f06be132c191c6c10692145419144cba4920d041c2839f06be1a0434b832d0b0649ec84582a90a2e256c8b591ab0336471c9128e470cca0a541d190231b1218944fe85c7010a089c12f83df060e132c2a4844d08d2100c4ef89a91f822e2a4d4c9a9135d145e8d5819b0d2e0cb42c1927b0cea1b1c35f902313fa145611389da87cf46ac1968c190a2a145c28c83e70d2e160c54343e787460e14361839f0d9a422c154832d181e0d7c4ed81b507cd3066361839f0e6a0e7c1af8a7094373da48bb43418d221bf41b083411d6927a61c887f693cb17f472149e18be230624eac4450005266e616899b062627524efc9e113ca277c50d89e8955b046c60e4003800601f242dc53d10b5230e33a82450262230a4dec0ff010525f6036809309663c1a42bc2e122d9214e3928f030852165c2fd441d8d82107212cc23304b209f495a47fd92fa281a3f0c6c50d820c8479887b705b11cfe4de897e8db3025404d84a289e314b430f84f1156517b655685ed056d159e82f867104e113e642c851c883f136c343853d18ce286c36c885110a6215c3eb87e10ffa3aec27c85670096050c20f873e857f0afc12f4d3f891e399c2144d2f8b6642fa687c4ab0916211a67cc375213d07d639e87b309ea12e40fa4ac987f62b224cac9cf12e20c544ca49cf862e273a679c0f11ee5318e00f8c6298ab44cc24346fb8d221bea47ecfbb1c2d04d609a88fc987f414c79e82d6985b0c5c18a89749847308c6cd86431b0d305667992ed1b25303e871926106f52b4e7f6817293831adc4e047458a5a176a386c67d0e1904be09786748e1b1bd473040c18e1a1d1406049a989a226a2557c51b0ab1264e26e91bd10e6100c4c94aada1d24812555c8ab09452a969388c5494fb1884242847f11190306060817c94f726cc2fd8dac94ef0c8419c86031b5929c65698697114d26f612b89bc8a27439c32c851287c30e2c1f04a3d930e095c4e24a2f8c4a3462514c6b72345289e36086cf07d1085e1c683a9042d288634485410e25195633c865486830cb41cf92c7068102ce1c6821f0165286e5528c668fef0cb481f46558d16189c50d40c78caa195c06391bf0bce1fda50dc53d0e2509b6823870504da246c55481ff003127c630f9047090211fa4f7c9fd2145278e1928e6b2559272604c809505ad21be94a861b0c622bea370c531251630fc079447f9a5e185223dc47f00710e7605b838f0c3e14d4437847b185a42240eb829f054604941938cf92262129a14ec6e107120e74337829c8dc3187c29a83890dc246b41ce46e1832a1b82446c52f24762232216c5d508ae1732215c42d085524ee49d8d4a937f2c9c4198b40816704fc059439d8902358214ec53509021c147cb829d073926b601b9178934f48cc1d049498c6e286a45cc949117126065568aaf1d89259e0c090f0916b094c45a4415816a10524a4c2a90669251e3178d0e928b34243ff440d816a103480f49018c4a03aa316c48104e22404337862c926f1adc94e48bd8e0a411c312924c8bdb189414a90a28a9317042a48a268b8315242e084d1149d17062a485ed210a1e9451e86850d361a7435c86bb0a9e1bdc34a88bd14f617044cc89e2917b152460a89f68bdb152406c8a068b830cb445a454fa26e296a1dbc6f70aa21a5431b86eb2272153c1db45498a92228c06c903d145a17b419683b1207e251c4ff8a25137e082c2e045ed914622f22a4c8a3117a0cb42a485ed130115262d6893720be40fc48f83a5003e07f40d090e51afa15242418aaa917b27b435d90cf144122d681f8ebd123d228e45e88a3210a193c20383b1210a13445198c15116a28c435c8d909147421445148d58b06250245ed0850c9e101c4f786bb145e1a72451d1371b6d17b62f689a7137d193e33b8c0f0c9e193487b45558d6e209a2a9c5530906155230ec6930c39128614184a084371bfc10d45d38d1222f21ebc6ff07ad085635c8e9483b3076410a44cb81ae132a21fc43f0ba51dde35d8776911b368446a462d911a18b2250c4ad11450e96087894481b336e4842822901b10d6e31092e11b820c6a116c9a105962b0206ccdb91ada0d6c06c822d074618bc1d2868314a21344514422d9b7243f429b8d6d14da0eac06c86f90aa2347411686771a121a74328868507ba27c4426894886b736e406c84a107460d6c34e86bb14fa134453844a1a1fa14dc5368d6d07561be42a88d1d045a29ec33b869d0ca21a141ee8a77109a259a116ce93211608b400c43a58cee1a6c4178d670cee) (q (ReplayFast.packedGroup 6 0x1c947818719135230ac18687670a7e12f42138dc50b2e11742fe40698aca35fc08a8dbd01b6037406f865d195e044461e84af105a0fbc246806902aa1c943908f030f5a1fa429c847080d3123441684730f861c641898c2a80cb3734257882d00d2371c0328caf0b4e35fc0888115187a36f401e81a31b9212342b9872906123eaa0d1c111187a04546de81a3095e20b407a868109ae1f3c391881905621e2a340c1151b7a044461e882d0912123c3088dc51b761ccc340877a8e670fcc84990ab1b3d05460a88d1a8b4f023403684af105a03d40f285a7018a3c1c3e687f109ae30f4244848d091e044c6e48dc51b7a01543228dcf08c241b22d3c1a3095e20b42d38c3d022636f417182df1b8636ec3f787d10f9e3c0c3e086111b920fbc24687e90e6611c427a8d490a0e346c1bb81a68fdf20b407a84d7091a18ae3088dc88b4f07940d18625095e20b407a80df173a2e843f887d10fde135c244848d091e37246e2913d0c22141c17485471d8e15120d1c4af105a03d40d18dc907de123426b85a70f9d068e6e886431b7a044c08a806d0346190c6de81151afe07940898c3d095e20b407a80df0c5218ac69f8dc50fe21f443f784d70a8e1224283913c8fe320b4340c719185d068e6bf808d105a031438a868080cb01a46e38dcd021e36f40d180650f8b190c6e840659b92042c61e8dcd0b1e01946e2458f9a1e1f3c285c7c1188101966e4810d1afe07940878dbd021630f441680651b760b7c42585970c8a2bcc6e78dcb08ba09a2032c05b1b9204346bf810f1b7a042c0328f4f07ff30f48aa87c51b3d01960f2806d01ea1c5438d80650ebe0c3c109429b8c86142a100c6111ba1068e0868d7f03ca043c6de806d095e20b407a81a309ae191432184891b9e37443088dbb1a4a0a6c781820085370fac6e28dcb00b611748364201905a043c6de86431ba212bc07a84d7091218340868d7f03ca042c61e80df173e206c2cb861115e636ec36a8c650fe2151c2838afb07fd068e0868d7f021630f441680f500fe043c2c740699b9a08040d18dc9053632bc08780691b790a6e6e682010346372414d8c3d0226163e6de82e505be142e3c58dd0853712bc41680f501be0a6c38f87d513490a6e4168c2e834712bc416858f0fa21f3c38c87c10e46068c6de810f02261a0465741a3905a0b8c17282df1b8637446dd8935195e068c6e285b913520a6c61e41a39a5a3f1c283850b0352068c6a449a998b230aa49ac82d021630f449a81011b9d24d66e885b9188237122c7c82d01ea135c246848b195e37140878dbd05ca24d2100cdcd001632bc085810f021a30f46de82010c8619140348dd11b9e37242dc8d0f1b89080661e8d7f105a03d403fc0670fa21f3438c80c5000201f2034c6430c8a37441008dce80173734257882d01ea037c046800b1a3601a40f787bf1351002e0468dcd095e20b407a80df01ba035c0058d7f02224d4461e8dbd00ce00f403f8d41031235246e1858f1f56123c6e28643126b19146e885b91b9d163e0958c3d007a36f441680f518b230bc38b87230b1e190c49a407f807a20b407a87150f9a01fc26b864318b224d62478dd10b7237122b9cc3d007a019c6de808d095e20b407a80dd091a1ca426b8fab055a0ac43e691551b7635040c490b91a920ddc6e1400b811a3734257820713be1eb4062800b0ae6372424684728ae7019c61e8e7d180a116422d85731b9e39cc842893493bf20b407a80df13531f344d2c4d7091e37144a0cfd51b9520b64168dca922f33f41e38dc8905b037c41689171b9e11244a04917905a10ec697882d01be374448b89419faa371248bc44b187a044c476c6431b7920b621d80f5190a371c089810b022201b4256843d1b7a32bc6bf8dc5011a229c391823b1ba20b94464423b80da12b40888d7f021632bc45387210f5a1c8c02a882d11da08ec6e448ed822636f40888d7f021632bc04680f50c2236ec16f88c98e5a078445ec15d1a35229e02a879b105b1224246906d1b911e6e591816719f91e3615682b11e9a36ea1e3c1a9035a352409283c68f1718446dd473584d22aa2340cc2f1879163e05280a3056206a48658dba8a2f19e441f4515895a040c26b87d11e061c643c644cb96b21b4a252c7a324ed091e240824688ff1a44920447b97a2163a233c95b1281113612f83211b590ffe34a867487f704c48e4433587220cd21f3c19510750e7e07f8ee287333f7c4fe43978a3e23ea1a4c5d9149d0d0e34189a522450c8e0488fea856f336c01542278a0a1e2a0a6c6d7160502ce23f8522806300c4842814d07460d042fd825f01660d7c6d940b3829a0e1484582a9065a303c1cf913b070a0f9c01883a304be03641a0814d0bf6089c7b886f90c3e422c154832d24f646ac1cf812b056e19ac334834313e229c41a480b308f50ade0a6838521160aa41968c0f238d089e01880d9210a0e1484582a9065a053460782a724f60e8c8d5839f0d7e19845f38bad14360d7417682270f361dac48b88571b4634ec5e54227a10a0e7c5f386630cca187c84582a723560d9c1de8397073207c40f186d5117a30445c0918908fe088c1a84031829a0e8c1a08031136617ec0dac25f172e033e265898e80630f9c84582a7065a49ec1d1839f070a0d7c01883230da60d2406788c907be29c4113848301e5) (ReplayFast.packedGroup 6 0x5e0088dcd021a35fc2b2810f1b7a042c61e882d01ea037c68d87990eba1d6438c81f5256608ec6e386431b8a3ffc2d98dd08023019441680f501ae35fc08b80111b8a00a461e92b300861c5438b871b0e921c8c3af80491a92005c7e38f15041e32bc2b1810f1d2236f428383bf030a370c0918100802f005c65780d71afe01246a481ab19fa0194093802b25b901260088dc5005230f495987150f5a00ac03280db026206847f48408802f00446e280d7005230f495987150f5a00ac6bf806501b606b400b8d491b9204c40d085071a5900a601580d71afe01940858caf005206b40d88d4919fa04c40288140805300446e2810b195e044c6de802b00ca035c6bf81171f8e1c843a486431ba201241a38ae50c82346c0148d488093044c01580d7105a021c0d1402b8022371406b8d7f105a00ac6a4812d0226042c6de8caf228e01242478ec10c86374415b8dc307be0efc17188e5150632942568dcb08b2371a096c02b1a9206a40088dc500ca035c6bf8117105a03d461e92b300863fdc38a871b1e2a32bc3a4875f021e083c6de8563077e3a446e18507068e06140918d1a805706a40088dc500ca035c6bf81170ce219b433980f501ba2e7c0158c3d00ce4acc7fb8719195e043c14d80ab015a36f41bc912f1b7637242558d24805706a40088dc500ca035c6bf811701ea044c0858dbd195e3f1c393875f0c86374415b8e591b85004603280d71afe045c41680f5002230f4089810b00aa36f4657808d1b963d7c22f8dc700da12b4096824302ce33f40e88045078e028439083fd0f7e370c172802b1ba1090e06b8d7f002230f402a810b195e372c096845f0226019441681a3068e2b9468d8d491ece229a0d1cdbd1afe370c1ef8954825b06a40d681b11a92444467e411783c60784082cdc302030d1c68d40118022372a00bc1b10201004606b8d7f025a346c0f0807700ce019407a8f5f1b8e12b408b810f00b636f40d187191a4a36ec12680110126023c6e48d490262005a008c06500ee035c6bf8f5f1b8e045c0878dbd00ce04b468d81e1095a03d402d81a30e3234946dd824d0ce6036c0828dc301ce37441b98b05026241ec00841a380ee01941ff817d84860982082c07701ae35fc7af8dc7022e043c6de84ad025a346c0f08067105a0efc08287150eb208ec1ed845d0ac61cd2096c07700ce035c6bf8065105a03d41a3812d1b860cbc0d18cfd02fa00fc7af807d1b8e1c542568117021e005c6de8dc9012604120d1c1531b95035e2388dc501ae037c06e87df1b7a036c32e8caf022230f4032866d0ce620b45cf8c2f0e2a3c640d18489091a37241f983971a9211cc41981af19fa049c02f803912ae09346cf90931b7511ce03280dd01ae0ab415a82b11b3e36ec121806106660aaa0d1c82d034511c606b80df01ba1f7c6de80db0cba32bc0888c3d00ca19b4339882d173e123c2388d491fee43bc0d782ad056a33f46cf805d1f5911c606d80dd01be1974657848f01ae1f7c6de8111187a0f1c40c87211b961eb42b68e91060210262838408878f0194338866d0ce603745cf82ad05620f1a204cd2d1b910f1e1bc8dba847730f44168c2f137a32bc0878c38834743bc15682b50562367c6dd80611e99061e2558dc882030f1c67e406580ca372a034c72b1a91019603280691b8e04046578187022636f411d8dc50812118c0d14409891e20b413484088477061c22f81131b7a01a46e3864304763742204c1111afe12b441680f51552158c26b87cf0e461e6a0c3c101195e01a46e38065105a037c06e80d7187a045c6bf87df1b7a061c0d1847108123712238c4ad0a6e20b407a8ba107d630bc01e87170e3e1ebc3ea840b1df2135a204c45d04d23e6a0c3c0650202035c06f80dd00d2371c08b8d7f0fbe36f42448101195e01942468dc9186203745cf86450c86373c6e8860d0c2216ac30386750dca005208bccaf187a00f4256882d01ea2e8410387f1022e1c943a6875d0f861f441838c2f0e2a098c6e2818709ae2a04244848d0727352472f8dc8830f0234256806d01ea2e742b18e910a0e10242468dc90a3e35240d681df041a061c3df83932545102607a80db1646028c622891684c730bc38b87af0e2a1ecc01e848f097a2c8c9728408820301a46e38065105a042c0878c3d1b7a0a6c6e2805b08e20ffc0808dcf08ba103c057826288e31c543d9806500d2042c086829b1b8a35fc0878dbd187a371c256806d105a190c3228dd11b9e11741fe8dc31f96165c7b7906f1b910ff61c883bf020a0f7c471429b821a35fc0878dbd021630f46e384ad00da20b407a80431c7201f42cb87150e321eb43218dd11f96370c0f1932d188218ac6dd406980ca037c5cf80691b9e0a6c657810f068b19146de429b973e037c03280691b9e3d7c14d8dbd022630f4238863f1ba20d1490686e51cc90d166e2848f013a019441680f5173e0ff42e183451b9212ac26b856315521ba41aa44718fe21f421a2c51b186233b4748429b80ca2e7c06f81a300d3115c2db8fce80cb037c5cf8dcd00ca15946bf8dcb022a36f40348dc70346115c6978437068a3a120d1c6451b9d01a66e684d100d2372406d80dd01be15946bf865d195e04546de81a305620a6a0d1c0db01ba037c2b28d7f0cba32bc0888c3d007a019c08a8dbd1b9612bc41680f51032))) (q (q (ReplayFast.packedGroup 6 0x30bc6e4871f091a07da02cc4ff01cd015e02480e70ac604a4959879d108d01260738563035203dc65781c9038235fc6a481df00923714083820f0eba1c649598122809303dc65781c91afe07046a481df011e06a40738563020e083c3ae87610e321f5402b8dc700da12b47718049187a32144de8f3300ca0c346cf80591b79015e0058057261e30f202bc0f7195e07246bf81c11a92077c07385630352041c10787610faa1d7438c81cf0a66002c03b8057137a3ccc6cf82cf2326019402c8c3908a6180a032c4890926061c26b405787e203dc6578057012a10ec2278dcf00ca4ba401c40f781ce14cc0d48563013a04c46e28049187a053c6bf803d0876054464286c107e22cc4209403d81ee30bc01e871b1b9a1d7c44341639b760f4c6de41518a6615ec8908f5f1909053e02481a9037235240a88f6b187a03dc3908715215e30bc6e4843b1cfa3212098cdcb02ce06a47fb8c3c81473ef40514127985e03dc7fa4123809230f2073c0e71b9500f6083803d185e1c5c38d87230ebe028c8578a8109120e4a03fc1e5020e1f443e9807f0e321d7c61780831e660f6c657830b1b3e3c3c6de40e78246058c0b381531afe30f468d80e71b8e11446e292b30e2a1eb40a78dcd0262049c6a4414fa5661c7c3ea871b0ebe041c2b284af0f32211c0d481288263131418081ff0b7a3722093cef32565039e0b18d7f02a6346c0f08167187a019c083812308762e74256879f09ea13cc6e6813108ba373c441814f1a92023c00387250e9a3c1c0738dbd024e32bc0d68ee5215e21ca073c00b01ce0b8c6e883c11b85049e0b38c3d00ce058c6bf81531a36078408381230f3e13d46e6813108ba053c6a4808f095a10ec0038f0705ba049c77989bc800f373c20d8c3d1e061c64617807d010632bc0038c39186a206c2cd82f91e5d053e6e78c3d024610ec18081ff1b92053c38c8c2f010632bc61c8c3503823c3a0a7c883001625f416e80f30992035a098c1531a36058c6bf8167187a1e7c27a8dcd024610ec0058ba11b8a4acc38a87170e7a1c8c1318caf1dda35240e0814f060247547ce870a8253002c244848f0e1632ba093cf2f1869048e6e5812302c635fa091cdcb0252054c68d81e102ce30f40938dc502464acc38a873d026212dc96e41319b8a4acc38b87230e2a1eb45d08caf04c6371c73e8c411b9104a66e58167187a049c6e281a902523fdc6574129824606a40e08d49011e077c0b38107001630f4033804325663c5438a871b077a1d7c10784cd0f7e0b7418783271b79049e6e5840f02c635fc0a98d1b02ce30f4282805f1b8e32143cf84f51b9a1fe413483f507ee09b4975405f80be3d72032c129024e0fc45cf8064825b39f46e441238896059c61e410d81460fbc625410582da372a080c6291ba1035e31f8dd081ab11446e540a185f2130c7c740699b7a16e43e240659d0a10d2015c4591b9500a60ac8d1a802312c42578dd111ee3732005c029195e042c61e8067021e36f40088dcd005635fc0f28565001612bc032882d01ea036c0508dbb00d20ab41629155137a0c6438a871b1b861d7c67c82131a920c3c6a040a180ce07942b284af18ca34943af871904260c5c4de4069805232bc0858c3d00ce043c6de80111b9a00ac6bf81e50aca12bc03286710cda19cc07a80dd173e0934155837906e635246e1808f077e376a014c0111b9a00ac6bf81e50aca12bc41680f50142135c3e9875f041e00a467e802b1afe002c06d81a9035a01a2050c48f01423712014c0111b9a00ac6bf8565095e20b407a8045036200a46e280a12442028a050c00b01be1224246913d1b9100ae0088dcd00ca037c06d80dd0cba04546578dbd005633f4050874d01aa0ab415883c71b7635240f5824d055606bc08e8fae81ab028439280db01ba037c32e8caf022230f401e800b01ea40340aa80a51b8a3724244913c8143036c06e80df0cba32bc08887f1187900ae00580111b9a019438e8d4903d600ac0be80db01ba037c32e8caf011a044461e803d022a36f40088dcd095e20b48aa8d9f185646d415a871705ca0b7c3918dd11b760554315402b822a36f406d80dd01be19746578111187a20b402e805f22aa367c6e28c2b056a005e7a1900c8017004403286730a0e002c00b8d490a4a1b34368852d005632bc0d681af1afe33f408881151b7a028402e805f22aa367c16d8dc5056a123c4b640a180ca141c00580171a9200ac65781af19fa049c7da402b80ca141c00b8d49001606a40868d7f035633f409392dc802f002c0d4806501b604c4196819e801700446e684af105a03d400b8caf001635fc0888115187a36f46e5802b02b2346c0508ee501ae3522050c03d00ce02343a6874f0e321c9c06a8c2b0612028206bc1151b7a044461e882d078e20ca015c0111b9a01940f781f10209002e00b8caf002237342578065105a03d42b281e50016370c1a38d1b0052371401585450f421d84107404982ce372a015c0111b9a037c27a89411b8d00a624792211f8d002e0088dcd03ca159400b8caf01ea083c0088dcd03ca159404684af105a03d43ac87610fda1f542a384d70dae12346e88dc90c220ba400587bf00da371a00bc0111b9a12bc032882d01ea042c087810d187a36f46bf80670aca005c1a38dc307be0efc17182110eb20ff40c4857911dd) (ReplayFast.packedGroup 6 0x1cdc09c402d80be011424b84951b962e7c01681c50da615ac180402d809e002c04d805f03fe03cc28f8fe9197a007c05c802d0766158202fc0450006371421e84ad002235fc08384891b9a028c0f28565041e135c0d487d100fe3c0c0508c3c809f01140018dc5087a12b40088d7f020e12240248cfd098211e46e680a303ca159410784d7035206ac3e68d4903ea462468d4045802235fc0018dc5009233f40058107008a03bc25484bf0982130c6e38dcd014637440f28565041e06a40d58d5b0176352461e801f256638e40d087150a0e1fb43138546808b017c0088d7f1b96012467e8029008a371c2ad8e7d225e141c22c8d490e9630f2022c05f1b962e7c05e8c3d1ab6416c1c780450ad615a420c4045817a30f482d8d5b0352013c256806d00be00446bf8107009233f41808d49079e04742978559040a370c7748dbb0c22433402240bd8052017c0088d7f009233f405e856306021ce46a440bd80063714959871b0ebe12b4036805f002235fc0838dcb0136012467e800b01ce03cc16e80bf1a920c0428f83970ad6158401a8023080218dc3789043017902fe04781df03560e7a02fc0111afe041c0018dc5009233f40058b9d1742373425781e50aca028c10781a90356356c05d80bf1a9230f4011844b2566121c38a8507107e1ecc3f685471c96017c6e381f50852346c8af89e92029017e0018dc51b96017c0fe81fb06a5028e0018dc51b961d7438c92b3187a028c0db8dc68147000c6e2875d0e324acc61e8f031b9a028609484bc8053000c6e2843b087a39f46e34011800637146e5809b0016041461e8103012e00a46e384bf1cfa115c6e781591a36004407981dd21c1004604d8dcb020a00a46e384bf1cfa115c0ac8d1b0006371461e92b30e3203b461e810300ce002c0508dc303da028c00887b7265a36ea051c3451b9d02866e7830501ad00a66e58029095a372c04b80031b8a041461e92b30e2a1cf438c810300ce002c0e98dcd0ada0c041a88d4905ba023c0f38f06812f012467e811b0051016621e84ad03a613d43a387bd1fb9000e6e5804919fa105c657817d1b8e002407e81b1035e35fc6a4816d187a3214001871502b2346c0fa82351b9901163e28dbc807b13141fc855b0912026c0248cfd001639f47e8843b007a039c0ff81f9040a1d643b08d491afe370c3ea81ab030636ec30884d70962374201ec58301e615642b089ef0fb618ea004c18700b201840868c3d001236f401e8c390f1a344a01ec0091b7a043461e818700b2018401e878d106500f663d8c84801304340c380a3055a002421d8c8507e23ddc2184009821a028c1568c3d030e0164030804919fa00f408e8d49012e046c68d8009023203f4022800b024e30bc244848d0e3237241f988ab072e09046e68dbb095e05446bf80a1200a37446e181f1064504360c3805900c2043202cc18700b20154086c00b0112117c6e5405982c60164051cc3d009233f401e811b1a3604746a48187013a20cc21d8c8507e2372c21a843102b21a5c7bb8cf3238e17241c78d36807b00f46e54059855a02740058163217a0aca01ec0fd009233f402280a3187a00f46e490af0e4a1cec09c403d814630f40c380fd009233f4022809d02fa371c64289d5024e1c5438b873d0e923b5c09d803d1afe134402c8dcd03a600a202cc04901fa02740be8dc713aa1c7c3ea84ad07e6026c2b680590602053a01ec04919fa061c2018151007a37342b18301237a1a7c6a440a3830e012467e805508be05b46bf815d1a3606246e3810d1b920fcc05181e118422daa051c0fd0ac615946e683011a9213440248cfd008a028a086c4ad01fa0114246810c8313061c0b68d7f02ba346c0f0804919fa3d7c6e6817d0aca37242468b6a830f012467e8dc51fee3f1c61e87250e82372c0b6815d1afe06160a18d1a829f141c0a78d4882fb114473e4163987a367c6de9155245d05460248cfd0362159401e414f809233f40d7811d0e2a1c5c3a48723030a012467e81af001607ac0f48dcd1b86130441b875102c504c668d812d8236074a094c4f5117a372a02bc05707e203548f08dd108621314078800b173e190c6de8129081e14c41a68b3082530fc402d909d082214c41eb832682471224246841100b632ba073c04919fa080c0fc81ff1a3635fc6a481ab0f31015e2b1804919fa37146e580e703ba048c61e92b30206163c38d8dc90ebe39f422b8057095e37342b681ff1afe35240d5820e80af373c61e92b30e3e1f542b1858f1b92211c32284891b7a015c2ad412383ba37142b1804919fa116473e8dc9091605b46bf815d020e2dac0918d1a81cf372c6e2856301ce017c0b68c3c80bf002c2c78dc9013639f4602845700be373a073cdcb1b8a158c6bf8129187a163c0738dc88253116473e88bd1b8a372424581070ac6012467e81e116d6048e657814703521e64285875a81ef131473e8c050a3e115c61b856080bf18fc4fe8dd080b3130447d913f091232bc07e84d680af086c79840499b96012402c805700be371202bc0590092059c61e8057095604b2073c4ff1cf9012600580e70092059c61e85631b8e016464284ad0206015c6e280f70912145426b85970fa21c640038c2f1e6632bc6cf91d5093614c416691930bfd03de02b8dc5020601240738563001634ac2098caf07e6)) (q (ReplayFast.packedGroup 6 0x180c022cbcd1e4900fe2cb86a110721eac1e488350e223c945e68bc90c8e117422b81710962041c5df8bc3007b38e458b402b9336004c014825f06422e1c7924029a10a004e84386f304be033c1908a77002613fc6d5401394b20c8412f86f3019e2e1c8b586bd1d0228243d587750f0e263c4e58a53163e0a4c15e820b1fed00461b1825c80170eac1f240098df23a5a003c6cf0d82268c51340039b96001c0058c3d0012000c6e4845100223712003c0031b92001c6e2800b187a112c959858f0e2a1c5c2b187ad007a09a46968ac51b99001e6e5800907e200a421891e11d92001c6bf8159001213146e68dd10952165c68d802b002623b2015c1ef001630f40818dd100ce000c6e48093009233f46dd832305d61c6489a872d248e1fcc3e089250a82133c23a4013801213146e68d1b1ba2012467e80130e2a1cf45564013801213146e68d1b03de002c61e8103009233f401f8067000e35fc923802b1b860bc42678f7700260ab46998cae805703c48004029801200a42dc8dd107e2002c61e80071afe000c6e48431098a37346e5809702b2346c0f790a700d20bc467983d11b8500a66e7800b187a113c5084009800e35fc00481591b9500260038d7f020a30f40048c85009233f401f80031b92371c1f784b302061d9403e4011a5661c543d68c408013002468d400b800e04146bf40098912000c6e480071afe12342458caf1b8a016c5978d490012040c0828c3c8013012467e80071afe372c0b68c3d190a00fc779807c800f012467e800b0012079401481070aca32bc0088dc50056122469581a9041e1d743a080071b8e01140984007802237140158007000637241f88122805700a465780070056019c5f2402b8012159408380031b9212d40f28093009233f40158af7018a3c1c3968ee30eb21d0478581a90356084c6a4804f1b8e01146428d1b0096456a027c029195e00446e2800b1b02016c05c8003001214dc5ce8ba107e2015c68d804f1b9637447ea864301de36f4731900b18ba0b2419a4057801600a465780111b8a016c05c82ad012a04ac8c4901500720a841b3837704620a5c6dd402b80223714003802b1a36017c0228a6f1ba20b9402b8dbc808b371c0328045190901960018dc907de1c647818107009233f4037804b248e30f202fc029195e00446e2805b012a00242b2810703ca14dc001804919fa002c3ae820f042606a40d5830f017236046a48dbd05860b1c0959189157e0944291402b85ba00242b2810703ca002c0158dbd00ae374402787410eba3b7a027c04919fa046c0088dc5000e013c004405785ba00a465780111b8a016c0058b9f05e20bac6e18dbb219a0b0c24d849907960c92015c64300563742027c1d314de371a015c04919fa046c0088dc50012159408381e50c8a0c3c6e782130b721d746e3874103a500460038029195e00242b280031b92163c5f24007801215940018dc9000e371c0088dc50b1e00ac61e4011800e03546e34007887600446e280071b9500460018dc907de00242b28107096a122c2c784d7187a1f440258f0300dd001e21d8029195e00242b2810703ca002c22f845d000e1d743e88011041d012e0948008808b05746e540118352019469540099b9637340088009008a00a46428fc9195d01160248cfd1b9a012c61e803f01fe01f438a873d030a37340228029195e016c04a8009142200446e380031b9212cc1f7804919fa012c61e803f01fe01f438a87b308461a2c036809300162e7c5ce8ba10406013c0ef811703c635246e1812b07820d3c6e88f170b3e00e41188703023e048432f84e2809f02540018dc909660fbc3d9842300da024c00587bf05ba03cc264810080970114004800b25d900a6024802919f901160018dc90022371c25983ef0012371402780450e2e012c211806d01264acc0838c3d1192165c16e86291ba21324134863c809f37140018dc90022371c259804919fa158c083848b0b1e135c61e87cf0fa61c8c3af8b23195e051c0d4815d0f32346a025c009000637240088dc709661ed478187d1008a158c083848b09ad01160018dc9007b1f04696850704d2155a004c0090876000c6e480111b8e0fbc259806d009233f4005845f08ba30f46e78107007e01f444180070e2a1ecc39e84230b360f046e181e3265a36ec00c81ff0406352468d811d1ded00266e280031b9200446e383ef0966122c0048463007900266e2843b1b8e373c0048d4903fe220c00586450c7e36f45358dd08013000c6e4848b009233f402584b30356002465780451b3e163482e40458016191431f8dbd1ba20be47934011840e000c6e48f5f1b8a0fb4255848b0022116401ecc3d0eca4aca008c057098a10c40118f5f002100b64da855680233714024800b011230f40b9844b040609a42af4003809233f40088d7f000632bc014c1b10011000e0088d7f005a37340f2802d009e06a402280111afe00b46e68565095e000c6e381070912372c0148e7d09ae116403f8c3c805b000c6e380111afe041c6e5804919fa39f4016843b08b2115c6028d49187a1d2c283803d0ac630dc2ab404f802235fc0838dcd01461594107402d83fe03da001c04919fa00446bf802d1a9206ac0ef811d011e017c02780031b8a026c00580a105ba03cc1028dc305e2080417440a1895a01b4083804b0f7e) (ReplayFast.packedGroup 6 0x2c7c1c884d1040e27b4459915d071233d409f88b8830b05f40c2864f1232100c1298e9f0a91061662d894a8307421435080a3210a20bc01884d1106219dc32788271a0e100c6848e9f13d905f6842891904ae193c201908504a606a42a48f250d723a7c4c3417584be33ea072c3a714c9038e04c809b01c6039496f416392c62a341058ae282b33d5416d4157806e051e310858b0546051a0a8c03906664a220a7c6cd04c22fb20a3c61718fe186a0a1c16116cd04ee2bf85dd199504e65a886d2825f214c806412b847e35ba082c6951ba903562f28a5c805b1344016812b035204bc06a810520fe04e409d811d153904e630f86d50d6e158c29684811d3e13c4201866f208e2adc3a291f915250416097814301ab04e406a8679020a134c50940d589a6035209dc8cb0cf204140248aec827304bc33e812b0c3e06a436a85630a5a120409c84f10ce219a42fa4139890214b433e861f0b061a3c13686730be904be095802d026229742c1853d0d121b542b181390aae04ec4288ead025e19e40828a4a825f0e440d4836715fa21040c0869706be35945ee81a518d204ba09dc1310d6e1f9c94e8ed115f904e668c862522d61c4a016c12b0262165c31389dd0caa134c42880d50fce3b4420f8aef06ce2bac0d486d50ac614b424084f10cde19a42819047123600b47598aa9045e132475c92fb1b1e2a42095c13923e204748f8812b027204ec28e8a8b028717dc23b413b8d6e214442c929d0f5631c454441398262243c0248ade82631adc2e989c0825710ec3138655083e2b72094c481005a411a093c38f0831048e75385168243137c2a0916510a220143f3850d11e900ae1c7802a823f161c534411983fa33e208bc43b1935041635c8acc8203162421540e78b061812038c04100e2215a06ac2d115ae2ad456c8903205628440248ace8147035405180fd149e19e41d18f3513e9035606a80d794a6040405140d581fa028c06a87450e1e29144a686b901ae29541d189f50302039c52886271e4228ea073c0a31c8617dc08b40d7814603f4462836107c103565278a25101203542678a1501460d8443b8a330f022942051c10513ea028c529867721e620bc06b40a3823204144fa8a05014629440738a4f1a0e1e8a08bc117149d0466082819713ea1aec5028a330cf63abc4c4410581ee028c528858301fa21741c3904304e20a946be8a550c4a047c36d8a530cfa1a3c19691cb20aa2bea07bc98901ee17a452740f7940a03dc0828a5313120c5c08c80a314a2217407e410581ee041479240f794aa047c07b8625140a262418b8f1f10461e9a07bc0a314a2160c50280fd01d6006c38289f5052a291407b87910f463c7c4c440f78d6e281407e836f06d605fc0c0864b129a0e3c63e8a0c81470d240518a55140a03dc08fc0fd07221fdc0cb40a38146293a08cc9f50d7628cc33d91c323ae4a8a051c679023e27d435d8e7f0232285405188f4823f0dc407e411981fa0dc40088a530d062fdc4fa410581fa1aec1b889f481fb041407e8a5114aa271c4c485af149d041608c8a0512e6271c07e8a51020a294c4c485e3101a39e45274119823228540828a53023b140c75a4119887603f408289e514a503f607e8973020a294c19092bf04be07344b98a4f13120c8495f825f12c103f60828a5306c2041452986fd0d1e1ac443b8a4f257e175c07e8a14822f285453f8a32821b027420e41058d32041401440d7a10a035c34d410594a6040601889f50d7642140808a1914a104068429249226e295207eca3b184a28ca07bc9291311039e3178eab2536262206bc685147503562f48988817f1ae435e879718ee49cc8308543047a208205ec6c50d86278a05dc313062a267a051c4051465028631385df1e45025e9488d1d0ff6152c37b91a50aa2441429582211a72055a03fc4890b8101f618b888a80df19e4034c6b90ffd01969388f9280bf273452d405b819e2e2202bc0cf1b65013e5508b03041625aa025c9fd01d50126344853d09b61adc33d91a325ca21143898ecd03c6041c3f184b105e24bc427d40458e124a3a01fd0850d4100f634187f50b5100ae05882d6805300f40158029120a004a01ec7fd007a0c5c18a802b0052004c4b8803f14ce28f201fce49105e1f5c18a8317007e25b416a896e807f418c327403d807a00fc015403d808a00a400986850d3620bc3eb802b007a04dc75d8982808b004c014802b0d0a212431283210c061cfc6fa84cf133a05a40af816f02e234046908d87189213dc2258445198e37f46bd8e02807f261412b89c2807b00a4009869b005620c48b58321007a17ec022403d909245ac12f803f0d3620c401e8045979a209a01ec7fd0b2e1a6c4248831008a0124025803d0b9e05d201ec849096201242cb84ff257e1354867803d0c9d012e258843b0096057c55c404b8c4a48b4623833f02060bbc6df40498876012422b8bc3219d01262cb8c471c02040c2dd826f1b7d0116312846108c6116c0228bc3104d01166fd84290f723a240228d1f02b637ca022ccff245a050c0b58d84807f1a6c41788051b4e36b42ca8e550b0200fc61981711b5500fe2cb84b1020638e49598da90e2a16ec77588851b3900ae4cd801300520c8401585fb008900ae4cd802900260c840158bb91e4900ae4cd8013005200ac3fe8321007e)))) (q (q (q (ReplayFast.packedGroup 6 0x2fc000801b006624f4046809301e22dbc0d38c8b19ca465c66a805d098e039c66c405d81260234672804b19d1006e05f80190cfa006c07880ef23de130c1dd80c300ba427c68886132391006e01980bf0032000433e801b1852030c064868d0e1a466c08c8c5481930e3c61480c9011a02440bc8cb5024a446c79880dc824b02440468c29034e321c65d855b196e039e27a80b281bb3b1401a81251e5a422424340c985f23d12061c001185200cc05f838f0f96030c79f8f44818702340008091197e00cc3e58cbb017e00640258cb480371a4401980bf003218443e5867d0036414c02e909f1a2231b202ec0330f9602fc00c8001011e023464e8c9f0096325a00dc033017e18443e58001071e023c046801b0a6a4a0c02e8c9d193e325c36b88d680bb0e3c4a18d4f0002022c0f9818b18ae00e402e839c803700cc3e580bf0032000433e808d0ab6121c62a80350186069c93580c9016603745a18c8d19ba13cc073801b11dd039e049817310e624c206ec0b3011a012c67084f5192103260468cd719a6322427a8921125614ec48e40c380661f2c05f80190002023c0468c9d193e012c64b83371929012e36b80b3127214e4498403380320004047808d012200cc0ff820516de324c3088eab0aad00ce00c80bf0002483c73d867d16de3b1484f8c99006619d42ac808d012603c426484c50b06012c46540bf854a0004046809106c632ca025d01b04f632c200cc3e7048e0e3c33e80190dea060a00cc52f00020e3c047808d012222a405f801919264a0c0258c96817f023c04881ae803724e41ca89f48033006c55480df01ba064c000808b017e490c24286210a5e0e3c33e81d9027e22340ac82a31a9e399400c82d8817f0e3c000852f0116024c04680910a4232e4151895b027e0762059c8e912560e5446e401b871e00040c78621187e022c05f8021003619bc33985210c2a0e6417d847e8037022c000852f017e008c310818f071e04fc05980c30036185414f848303b1030e310838f011a02442c188cb01860b6416b89ab196e32fc86e85a31959030e2c188cb0cfa14bc093838f0126023414f861303b2148c67484c519b2166467386a9199902ce3108093011a02441cc80c31972183c05940c38c42120c3088e6505ad02fe3108193031e0e3c07380bf007205641518d4f24e20e6463c40bf8c42064c073818f006e285c53e40198d1e255a000c38f0cfa000437a8183118e22dc45f808f01261ae40919036800302dc15680c30192032c066808f0126024400c8151000205cc477892d13ea418405f87950c921faa0b9c08f0126024426881a311cd05460b989388003000441d41478a82248200cc019016e0f9c454808f0122134448888db20c21e5c42c851d120d012e2688911072a236a00cc001016219f41f3852f1272006435b88ef0116023c04889f520c21e5c42c923f119612142c18467011e02441518b690d790066477808b011e024c5b685290a4e139c272853702a231dc4fa4001835a1b0437a804b0002063c0c980ab0162039c30a861b054600644464001809606b437a81bb038202dc15681a9011e024c0488147034e000426888e71222068e46d890919564182000c0c30002032406580cd011e024c4778939125a27d405f867b16fa2d8c76c8b54828f012c0d686f50d8202c40c8812181ce09c2025c147035a1bd466f80b10cfa012c290888d0d220912025c1b7035a1bd40a381bb038202ac05880b7009604840b9c4d112210486047812111e2237c4978923072a4872090c1a70ab60b14360867d0242232c347858310de4a5446186310c6605cc93f85f708c905ce37a86ab0d4e328c22381728243094c343808f0122068c090853d11ce3cdc46d404b815602c4045818d0322012c26c8fb70fed0486049808d0afe164c2038913024224520dbc1ad0dea051c1628cdf0d8202ac05880b7055a19f406180c901960334045808f11de242c49c89330cf206dc49680bf13ea063402588cb024224820dbc8ef011e024491d81950a42223462989f5048a189433f90fa828f06b437a86c10116023c0488157028e23bc0d7c939126627d435b867920f1055e05580b1016e0f9c0c68191054a247c025815701ce2a920a3c08b035a1bd466f86c10376070405880b7035e051c37a86c1020212141f981a708ca1aa456941af835a1bd466f86c10376070405580b1071e41bc0db8037006a162424283f91d8a069c0dc861103923f2455e85fd04f206ba0e4cdaf0d4e49fa0dccf3115a106de04581ad0dea337c36080b1016e051e0db8ad1028e22346798486828f02ac05b81471a9e063c24183991cc906de0dd81c701620e3c33e82a30c2600e472883fa835f0a044bf41ad838e19f409341a585721b4a0d1c92311ba241c48984070eed06863c987832091067e8249223163d061e0c388d1032f140475a41898c420a944d341878146234475a850309a622ba0c2c5b524a9060e15c915682fb1a64014410d821a40f40be8a4312a628dc72490cf105e1ae435d87d7149a27ec16a829d145904362f286a1105e341c0c2877f0306193c79284030d7219340c389f31406062451186951b2e0a544cc810d2091062653c8a30830f3c94326864f0806060c74f818713fe29e4500418781461a840c2882f1a0e193c2018f251d3e193441c87ab23f6) (ReplayFast.packedGroup 6 0x20bc4638031001b341c4524001830e22a4006800f10da0004006800f0032227481d87550f5217e2019c8bf206e22da007c001001a2344046809120921e143aa903b205603f2000c00110c1003600c800d0002061c0478093011a22fc4548861014622dc26e820b0365003600688d711a200040c3809710c222a4051903b04161d543d4904520761d5c400919b0a6e4a3a006c001030e003c0068865006618b446c802d11d100ce00681870166003a006c08f0122003c006903b0ea61e3c83087570d6e134400d890d0c5a237a00dc6790d7900360078001001a18b42688868801b00040078863001a21ac3cb84f8801f061c45486210d6e234400783870c5a006c48589330cf2024c04688290f9212442038a32803714ac8c9400f91a2003c81589f4803340ac468400f811e0244830879710b248fc46587910f460e54468800f0d5e22ec4578689099e43ec51788b0801f3c7c440400d8002061c047809110c64184432400191a2061c815800f001a19f4348832d003600d400091330095000600d800d00320ddc15c88a900020e2433e8093011a00cc6668cd500ba329c0df86d30d56338a02ec093011a0172019c01b001a00641bb82b900660a9c4548001071219f404981c703761b4c05e83631c1a362c1df8df08033023c0498019006a19f4006832d0d2244cc007801b0097184c9714035857200cc006801b0002023c049808d032200d433783631ac632543088d6911fe190c6ac4035803e022c1c480351172064419686910cfa023c04991cb026a184c19e8d6280670034007803306c6012a02ec3bf06423302025c08f012602346b18ccd031a0512019c00d00360cb4348800f0cfa44cc30991cb043a13a200dc00d001e0d8c19683890702365c049808d01223794659855d037637a40488cf71272051c496400f801a19f43488363065a0e24045808f012602342978f41032a0ebc1d68d63192a0e04241865d0552184c0ea895c801b22a4007800d114a0d8c04780930122358c6f291991c1a0e5446b401986c6358a007c00d001e14dc00088a90066006c0478091003227d48308791094a220200cc01b0002006472b800d001e130402e87a310a2012c93b851d10f9012e43a804b0621017604680910efe412200dc0010032395c006800f098223e445088e10036012e1c886dd25dd006e047809106de1e443d18311111d0066006800f19be023c048801a801f024400c800f06c637a2019c08f0122225444988a11e6e1a2444c400f801a00040258033001e227429e8898801f0004006804b0066003c4fa853d11b9003e0068001001e0004006804b006614ec02e88eb090202ce26888e680bb023c048836f0f261e0c04690488067023c046809111f2228401988e08097003400080b311ae14f4007403383420dba00cc0190002184472b8613006602fc02e80c30096232c6028dd68187473446590711bad01760e2860b0cfa071c36986110c261a9c354805c817f00043088033011a33c432183211989012e347916e8067012c019860b000200641908001001a003c33e808d017e1594321863f1942331c0df81bd0fc902fe04686431985012e01986130c1600043088019001a19f40e281c70da6003c47f8565009501760dd81c124be05dc82d8705034d012e0dd804b0d4e308a025c64324d900ce00c8001001a003c30580330c2219f4046856519de32a40df81bd03e61b4c68886a70d4a43649378cc880670004006800f0c26182c308867d038a071c0dd86d311fe159461186a71b31006600c861100320004047808d0c16184c0198c9d1af223fc3218d5e806700643098001001a003c2b284d1009600cc47c88e70a761c14475404b912e2284382853b113500ce0468091033d006604780911aae00cc00c8d5480670034000867d001e30a404780910aca34f415c81ca8033023c04886ab1aa1003e047808d012223bc49c89f5113a0684830400d801a47bc007801923361f2c88a86110772022c079808f012230a46a8865d0216043c19e833b10490066007800d0002023c048801900370d8c6a84019a3de1a3433e86111d5608145578e0a801f003434680010cfa003c30887cb1d561714705400f801a0064180868d0cfa0234048919b0f9607f46888cb3066e183433a400d8dea000433e800d001e006c000808f012602446a982fd00660ae412740338126023c0488d530002006c750824d1cae35343178d631aea232c37a868d0cfa023c0498ac90d5a35cc2ce8d768037000400686f50cfa023c04980911d56006c6a98d6b1cae317c304860f1a9a09040e588ff1a8a350c6ae827d077e21e200dc001001a006637a867d001f07140e381a4801b1a3433e8093011a024465c8b6f001a466c7558c990c12183c22a400d8dea1a340468093012232e45b7867d1d42382c12685c519ca454c6668ac9067a33641908c8b09ea33044e7887c800319f4049808d0122000400c80bf0066006c65c8b6f001a466c3e5926b023204cc373400d80ba000400d8b6f011a024c0488cb9017e003466a925703850036049801b011a00040068ce9003202fc019804b19c90036000808d0126006c05f8b6f02f2335402e8019034e322c0198ce5016613d466c800d011a024c048882b197100360468093001e003406580cd0b2e171c65882730eda3a2477b405d8032)) (q (ReplayFast.packedGroup 6 0xca44d98c2f095a165c38a87b30846109c27090e680c7018c0968063015a004c21d86c90cc6198433e86651366165c2e891b7017618e426184c91596148c2f78bff17f236543da87bd0f5e1c7c0728b95088e4b2a072c08126962ca45f7845f180d02ee03180e5015b10ec36486cb0d7e1b1c8428bdf01fe05c40b7812480c7198c3639271064d004e21d86630cfa1b1c93881331e6233cc99b80f3021e004c006802902020ab403180ad215642145a38119091e2fc2056c67d00520ab421d8489210a0462031c00d022a043c33e802911e62aa479886630cca018c2a4826d0185018e36386cb05b20a8c2d686c9015a018c44640138cc61b1c93881331e6233cc07988f3266e10ec087811501ea198c36381170026301415f8617254e4bcc554811117022cac5a38bb5175a30440338c2f05ce02ec38a41118cfa421a009c67d210e19f400986c70d960b64156866117022cac0888b4717be28240338c2f180a0e0c308883304121c6419d8c1301722f9a099c1330d8e198433e812d136627ac072c6cb0d7e0d7c02d831d0636039410c83e282674214096c35f17bd04960b4815f17022cac0a184ca82332cac8778b46822f1b2436384a30cfa004c1568111022e19f426889af0bd22c0208bc67d15cd04465958c0118d62d1a07fd085181103de5bf8ba917c62e4c07f82ed01ed03f687a831b04bd016e33e825f00b503e633e81b481ef08cc13f8f83200d039e59580b125923ea42258bf081a72d6c0b08b4a819b04fc09e82f518c206a436586c7055a3e4c91c8277137603340b489bf08764af408b40cd8cc2199c1ab815317b102c61b2902b142a09a450e8a0f00922842055c0ab01621fdc1968a8520be35f40c88888819747cc051400d8196002c066800d01a6262c4a78a07160e295a069c699001a26c40058029019a19dc01f83710c9e20bc06984031d3e2512069c54904a6034a006c0cb001a09a406ec4d301450036066800d0a92097c066800d0a92094c1b880d39232034a006c03f105e10ec36a86e3001903360058699019a0dc401440cd819a00fc41786771acd033606680cb007e20bc33b80dd0ffe1aec4fb810d1371037630f908501ba195c328869c81bb42145ba40d381a627da066c0cb019a034e35d8d34819b27d426889ec819700fc41780970cee032c3ff86b9148d032e0659085007e20bc37b80970cee0334312913907622512066c00b105e20d438886770daa1ffc39786b90022101432389d31401032e04b803f105e0dc433b89448193134c00840c78d7214e4135877925c9015e12f8056815b075c89481da80770e341118ea5015a44a462b400b845200fc41780c70daa002c21d800d80221ae433b87fe801735b49248e05001600342a48c83135a45147ec8978801b002c924869900f600341c58e050c4600ec1ec8bdf109e089a01dc00d0716188c4e489e6801700ec00686350192152400590f50635002e006838b0df2002a064c635001a188401d86f90716032418d800a81930e2c017801d029e1b6201dd2491c0a09a434c80db217e15442828c14801b0eac53690852492381437c80d90192008c01d83f91f4e003424f403b807609a2064c2691c0a49245369085086600ee1af803b184d031e01880d91d3e100c01f882f0fae421433b87ff0e5e1aec32b84eb14e902866d08d0a807b189c2ec857f007e00f48a780a11d7e1b6c41a8857101e1dac2b784ad02120242062cedb04e5030e01f882f210a19dc3ff91370d722932031caa700c5000600092f08093000402440bf800212ea05ec001087d02ee00080c4817300041cd40b3800246d204fc0010f11024e000887e81230004813408f89921ba4160408d8176276418b897a81174a9c363861c810b17ec08e85fc80bb1b545188011080a179c21d80c70a25004652680111426292c4c385f100ba288c5258a3112b2291a02ec05d1496261c042894b0116392451c408b949628c4014882f100a261c2f88623016e4144523865908f502165018317010a03dc1ee86f7220220e43d583c9040e2cca042c5f104161e9471d405d80ba2aec4608ac3149601b64e2810d148d01765118987149623046b684d10c4a035c1ee89e11ae22712028ca3d0899004600882688097082c90a403b9c4a00ec04281111b1a044c7e48cd102ba059c6948d03205237d466882ad056a37ac7a68db2807700047e48cd101121cc40288db31a0600ec714804b1c3612e402e87250eba38940ae816d1a52345c6c680d3023613d407c8c1f202e08340a48df5055a0ef416e831e8097389404480511a064bb40118fc902da034c025843080773f2404480510076340c03680d280770224011808b007610c470d408b898a00ec70d406d82da389202ec7411c4a05740968d28807700049768e1507d601b404480511a061cc46d9803b1f9233442478fc7087a1c944bf87b11c4a102c0ae8c7504aa046c383404b8952385466884bf1c42323c1f68c4b1f8d00d60ac8d04806719ec35e4019862617b2007ca2b12a2027c4e5400da37202e4818810f07c90006000800d105e00fa006c033001e22c400c862d001a231a007c0350efe003c0468891223221c201ac77f001e02340488034806700cc4634035a092227a019c7c7006622da007c001001e00fa019c093011a419a00cc7e7011e024c019400f9152) (ReplayFast.packedGroup 6 0x2cac5e58bad0506190c60980e70876011c3088c010086097c7a882ad168e30ac7a18154808f19f44d985fb00262f2c14182e102062ed411b932a808701c45cb402380261b2c33e86c704ce010c2fd89b321c62cac5e5804700462e5c1698289019e25dc4ba86430685008e00986cb0d8e08fc0114047855a097c0098bcb172e0abc5da404380f601e403f8079010a0224021807b00aa011a044c67d0876180c96440558cfa00a412f859700aa18942da8bfb01f22e5c256800d01b20a24020805f09123a2c5318faa80ab02c433186610b9611743218c0c808f0214021825f00f601e402a85b5008d015696484690161011e02385970cc6198433e85cb0c0610ec3218bfd17e62e642148f8500a9021603d80790b76171c3218c12808701ec03c804300ff2cac2da86431659010e03d807900862fec2da864317f9010e03d80790b2e004c36586c7008616d496480b108d2349c16d8b97082e010402a807f1801010e156807b0b2e198c330867d0b96180c21d808501122fcc02184290f6a1ef4391871f201a01545a4812b17310226321807a810b004c36586c71a4e0b6c20b86431732300c020805500ff3e147b7407b80f2165c0098bcb162a16ec2da810317822f3c222807f16762edc19d833f17762d7417881ed017e212c03d8bbc80ff004c5e5807f170a111405886c90d9619f4363809d05b600a406780d9094e020622e8bc680ff004c33e8d270256097c5de8b3b055a04ba03cc0130c8a2c5422780b10bae165c31f8bcf0b8e2f04234846b00ee040c0098d27170a0a3404087170e4601e459d8041205a01ee20b8bc480f31c6c3af801302d205bc0af8b4f16e62d7459181b109a21e6203bc0130c8a2eda035c5d901a9018e018802880ab0a2411c404f972e004c5e586cb0cfa1b1c16d8b470052033c06c848901f5013604c809b0c35011e02a8b1d009a2c3a017c013050e0a1458a40238e86097a00ec3c106b9004e01780130cfa180c009806300463134027801c8047013c00986630cc201ac02391e31656008c736406b80c6013c009867d217e17fc00ecbfb16563f2400e4063809e004c33e80630bfe01ec5958067981205c45ef4063808e013c00986630cc219f42e691b700c60ce459540638226022401180d0809f004c0318e7d0d921b1c033804f1661019e023801300c639f403b80b10cfa103c62885050ac60ce4600858f17e1018e00980b10cfa018c227860317f5018e009805b888a02c202ac04300822e3a027cd7b0939011e00992bc805f004c33e8338803b02c436486c7165610f45f8840f18c64ba402a8aaa8027004c00e8099005e025484190ea80271b2436586bf0cfa004c0318047009e279c1af83e316ee0d2c1c88ad3026e016c03380d91f1213b2033c35f08761224033845708c611740838bd51632306c5e9405b808e0d7c027801300c61b2c35f83e307522ddc21d86c90d8e016c06c8abb00ce0434051846308ba159405c849d17ba130461d405b80c6011c1af8b77009e1b2c35f83e306962d7c0f08013075210ec02d80850b2e16d42dd8be117aa01e427a835b17b9013e0278047010a004a033c35f17b1013e009806b015a01ac2cb80470876013c06d80df01ea03f40018b1904de2e22027c06300d6019c02786cb008e1afc1f180130b2e01fc7fd84a9085e2f6433e88cf16ee2c645e98bd5020e38e203fc6cb0d7e0f8c331866102f6115c216808f16ee2c645ea8b5f0ede2f72035c35f008d00065b28b7f17522f8c5fa8b57020e0bb4256800080cf011c03186cb0d7e0bdc913404f8d921afc7c4404780c61b2435f8f89002601ac17a867d00c610ec33186c71b6a17ec1938f930b6a03d40238067057e185a023c67d0bf600a417a8f93055a16d467983271b6a011c02788cf011601fc59e408b86760cfc0b48b5316f22c6c0b08b6080ff2c646218bd2809f2f8c19d8bd8808f0ab405c825301ea19f433086bf07221bb4554808b00fe031402380a5119e2dfc606804f180d029633e80a50e4a1c646178b0d163a123c0b140a581760292062c6610d7e0e44376867d166a2d145a4804f8dae013a05dc6610d7e0e44376867d201a13445f7814d17e502e6364867d0d8e122405c407f8d9219f4363807f0a9202e625388cf168243bc593408b85ea1b2436580cd03b1019e5b88b89161e2cdc5cc833f0676019c6178b5b171a1c640f080b880d710ec00980bb00d6022c33e8db50bf60c9c2cb80f5018a03945c940c580d6004c33e85fb08ae25a2045c67d0cce0afc04585fa80d7004c05d8063087619f419082ad1b6a17ec1938f930b2e03d44798aa901a60afc0628b0d16222ca458981e500d612bc1738842818b03dc5d58bb3168a08dc17380c5185d03de33e80a3218e15944678b3518862dea069c0bb06420c9c7c98db500c610ec2d680d281cb2c9c1378ba881a71984333925724c603dc59340bb8cc61b1c938406380c63cb417b82f50cc2199c7c08354815b118c5ec406387a20f643308667258e2f62009c43b002602b40318113022a043c479846b08d202ec072867d04be033c02d8b0f16e205a40af80d281cb19f433086cb0d8e0ab408b80e51366047c8a68aa32105039636486cb0d7e1b1c5958b81168e2f7c41981690362132a05dc403021e044c06f80db0cfa0c7407e80cf01f22c3c59b8b091722))) (q (q (ReplayFast.packedGroup 6 0x2934525803d04a6006c1c7803f106a1c4484280130cee261c5018a4905e601f415289f28083292c01f88350e221dcc4178805210a004c00d80290c4201045018a49130e1a5c2c1831700e60a44312859504ce18542ea84031fae156a020cebf1495004e00980011496006c06c861f158201b2009c001003648d4525801301ad009e26780b08037009c525902b003500be20280b0804f0034061401b8146006c4a589f3147200b4064401b929600bc0208a4d0d6e009c19680a3138a280c1528621148e469c00d4041949a1adc01380a31406012c33d8a30805f028c36a80c8804f291c0108a4b007e20bc0058023926e2932009c00b00262932010d02b023a007606e80b0802f134c0584013826228e2000c67d0046180c01180130002005c33186610cfa118c22d85fb0baa0cfc5ec401380020084000867d0026009c8db89b30039009e00b84632579004e01380170cc2199c22c8fcf02e2059c009844106b1004e0138001002e19842c284471f921b1c00986cb05b6005c36486bf17b22e2409c8b3d02da2ddc0ed893e804f005c33e8041004e00bc0218001002e19f422c8bfb236e26ca020c001083601048db8047181a2d946038c0909ea166451f40478082005c021845f02e200040098be116be2f745ef8bd3176e0b940f781090179010e00b86c90d7e19f4282816d0aed010600b867d004e00be2318602804f0004010c013181a190c5e34001802e0084017815b02e20004011845b08c22fd40208b6517d6301c08d80588047044400ec067002d000600b80210d8e1b2c000825f00a60984009815902b6042c87a84470cc2199c00e40018042005c0b880430046009c9578137005e008400b80130d9619f43638b931812116c2308bf517d6033c16d82d3021605ac0ad82ff16fe2d940f0811b00b2301c1e080010b6a2ac2021c0130c8a2f1a020c041002d00be00b80130d961b1c0218c0b005d010e95d8016805f005c01081711726008c33e80ce8047008400b816b0cc61b1c0268023005e00841af8017010e05c43128537210a34c400683c11416004c5f18bc7077e2dfa017c0230a6e003431280b1005e305c2f5402f8042005c009867d02e22f1c60485ff1f924aec2cb85b516822e4c12c8ba8804f009c0178020804f009c010404182e200ba011c021002e05c401190c7014500be5ab8165002d009e0b880168047008400b86c90d7e05c42ba4021802e008405880230892110c5e992b117a9008e010867d1b49008600b8077015a2f7a00bc023002619f40218597002e009c0108b1517622e6c0818f011dd61c54041843b0be6180c5e54021804e005c0218023008200bc08180470162191436380130d96097c3a1823100420b5c4d68e310b2e020c38a8eeb256a0152023c67d0876180c56d402f802e1b1c00986cb0082097c3a1823105ae19f401380430b2e008c58886450c864ad45958b2d0ee2180c2d987bd0876013a013c0170086008c00986cb0cfa1b1c013825f05ae011c0308b11162600bc59586030876165c6ec87710f7a190c59685b3009d018636380130d96097c3a1802105ae26b4718867d02060a3c1418bad0c06015621d8bad0b2e01545d192b30e2a1ecc2148ba50b66190c5d7405598f6105c8558ba5174e02dc7b781410f7a01545a64047802e004c01180430cfa2ec45cd802f1796180c02380811779015638f9246808f165c0098047178210a407087ba808f004c03840178046004c33e804704be09047a882ad04c2018400b8055162a2e6c59d8bbd005e40342258bcb10a602c45e0807188ae2f1a02ac017008e0904130806104be0ab47a88043004619f402a828f05062ce45d18bad201a180c4298ba50c8616cc22b8c0c80ab011c7a8801704820984030825f055a010c011867d16222c2c58e802f00e1005e0238f5104820984030825f055a010c011867d002e01545858b1d0c8a01c6321900d16562cb442985b3164101562cb86450c8601545f88ba317e612842d98be880ab165c13287150e2e1ecc3918429201a2d1c5a485b3167d005e0098b1516762ef400b8264808f010c01180130cc6198433e8041162a2e145cd80710ba2011c5e582ad067217cc12d858d00aa2ef2038c01300822e140118b9b162a040c33e80430b2e180c21d826e808319f401180270086165c00986cb0d8e01e40208b110c8a190c95b8b2b165a1dc430180710b661ef421d82db009f2c846ca842916490106021867d0046009c03c859700261b2c3638103008219143218bad175e180c03885b308760b6c5d290070e2a1ecc7b78429174e105c5d14041808619f4011802700f201042cb92b70ed23bac3918715049210ec2f980890c06013c1328d7b17e101e62cb8023161e2e0c25086450c862e445cb85b31731009e03c8027161e0a0c5c140278512009a03cc013162a2e1413f8b9a80e3010c2cb867d0c0610ec011801300e22c545c28b9b020609ba038c5d70b2e190c0388b0f17062e6425085b3172101c6084867d019e003402f88151a620b8c25781f101262c4402080b2808f010c01186630cc217342e880470c8a19f419c802900261b243638b85019e0364308849d00ab11445e340478cc6198401180430b9a1894009828b0b2e2cac5e58bad172e03e408192b7001a1dac02f88151a6212bc04840438046004c33e85fb1366) (ReplayFast.packedGroup 6 0x26435d883f1d4e008a057c01f01321aec0068079107e3a9c05780610036024c0c092e7216d02be00f8099015e01e487987a301460274016c20b005902be006801f01321aec03c85310dee01ec026809d014a137c4268537020a0e442b840ab889602c2053c4490161027e28384e88023149c00840978902004204ac4830021021e0cd801080ff0674008407d832a004203bc4e5002101ce297801080d70254055403da5aa24ea016ce3b00dd007e1b8800d810e01fc00680b1099e0284296862d090211f400f400d807a01fc03c862122d602140438077001a0264037807d013a0e2c039802c807b021435b916b0ffe214440f881100160ab405780bd00d61a1c2bf8627100e16a48b290c9007a191a03bc07f010a1adc8b587ff10a2021c059862d012e11f4206895b208e14dc03b9165017901fe04382470142021c1f38099010a45ac03f80a6810f027c008808522d61adc41f8ea70c42021c31380bd0186408a04fc625010f0044042916b010d01fe00b8046807b01fc17681f1007a027a006c901070e02148b586b70c4200343ff807310a20274052803d23bd03162a080a4818711bc8cf80a4814f027403e806e810f2884052402d805a028a028cf3b00dd013e02780bd0016026435d813b00dd013e15680990d76160c4a385d722d601bc05d8018807f026435d883f1d4e392c30f803f002214ec4b3899300f100fe01f80bd0caa029201fcd190c4a00fa016c02d014900263178693001100fe63380a4807b0e441ca87f7013100361c38621054a013c48f85ad17da043c1f3803d001a252431b83b30aa603ca006c3b5001900f602785ad0c420e1c5f6891f054a01446be803f00790146050830700160a9431086710b0640fc05e806b07220e9424186190c4a191c40f881d2376392c8af8086809f0dc41f380c30c42038c15280a1070e410c1388485099e42ac058804f0dde3d140538af31ab60ccc02885b10b8611a2061c253001619c42c1903f017a0e444018084809f188407182a504e235f401f8701009e146441d40bf89b60292005c00b14b1008e005802280af002c02b400f8016003a05ec00b14b902ee00580ce8173002c96240b580164742059c00b11a502be00588cc815b002c57a40a580162902050c00b145502760058a088133002c4fc4093801628d2048c00b135d023e0058ae88117002c57c408980162c0a043c00b15e102160058a608103002c4e5407980162542037c00b131d0196005896480ab0ddc8cc404789a2028a01acfc91f4600d201fc387063a0c6c1d0800d83360dfa005c00b001a42142a7403d8c420b4c03282d88027011c03b400ba10a01544ac805500161adc01f91c3105d002e006800b1ba6015401f88390f5620bc842801314e601bc19691c3007a22d4212406f801a0154842801312b22a3a02ac8a30026287a00fc6230946105424e4013807e20c401e800b010e004c6a3806f012600442968097003e022c2c186e309ce09b200fc03d012e14b4037808b003e0034296886712b6246c823826d0252405475c866901e201e41ae40138a6200fc4178805210a00f431180550026094c166904f0b29004e005803d00aa0e1c043803f105e19dc43d8013012e0212009c677007e20bc0448531007a188c045801f0662023c27380130902246c8238077053e405440b809118de186202ac531007a188c02a806f0101025e1518600810f002c01f882f100a421401e839d04a62f442ca400b801600c401f882f210a44dc0434081807e20bc8428080812719dc8d840918cd21a54278408f8cee00fc417806f1289022e33b803f105e02243118039016a251424084a2811311f44a24013803e188c240895b002639dc05786e080df00fc417803d0c5a01bc00840879a0e27ea01ec17d007a00fc4178677006243cc4dc40838a46004201ec0830c4a05f4842803f105e201433b80d9007a16442be8705010900f60be80d90c4a00fc417800b0cee095c4e6803d131a3464042c0690021020e81e817d007e20d43889085240a002c4c840818cee1ffc89b927c8087010c130402b83220a9409082710c3200ac2c18926809b188c298804c80ff190c8be407b812e0042000c001024d01e600085be80ef000446a40738002275a038c0011a4501b6000913280cf00047b840618002202a02ec00110bd016600083ca80ab00047d0405180024152027c001209901360008e8c808f000484a40438002091201dc0010da5008e051895113f23b44520401b8a5a004200bc0012469004e2a6819901410046000801b0026004400b83610dfa085c1a0838d004600ec02183e9045a032a021c017043e006a01dc5350bb5008e011801700260d8400d86fd042e0d0401d80e91342043c4c0403b80222b8405840238026005c1b0834100361bf410b838d0a6a00ec83e821f000d005e0118013002e40ac54b4017802e0046009804709fa3ad40118043132e004c27e8eb500461abc54d843b0022006c2d78ceb13a1011e021843b0022008c009811d06c62a5454b8763132e14f442a8a9a8087008c009811d1531008e52389870086485c40f805d0045010e009902b0026017452686271492010c2fb801c8087004c02e8a4d0c4e292431289870bd20c5c1de801b00a233ac07580a313e6216c51c40418bc202c2009ca47002600a40208a4b001a)) (q (ReplayFast.packedGroup 6 0x37cc01f8fc9001e333c12c8db0800300040038e231552001402280212459001e0038a3f0002028c29e8a5e800f000400980311be6002c0048e17000e42fa004c01b1c4a004c00080311be60044001800b004600dc01386c30b42169400a802f007a14f4004402f8006000429b8bdb17ae0ab414c8de71056184415280ef1c3e00bc7e6835501060cac28440158002038c008803124ca3204029814b04c2010c12f8889002900de013800101c600440188991007649946408053029622241308043002b0a8c57f8fcc801714dc00086c10d9a18843038019001600f433585410105004600090e3030a0c0c008824b002a1b0400c40139c4e00dc210862700261b0401140138002004c011c0110031004e36290e30016004c86e8022806f389c00d8e250a6e000400880190d821b140248439008e00dc4d692610026383c0054049806a48b2023c001086e10e422d89ad24a6189c4c8401b8bae006a022c00520e9010670980ab189d00fe02d8c4e8037004400d4009801225ca01ec009132900ee004808c807300243f04035801233ca019c0091f0d00c60048926800339bc000402f8012414a016ce73000100ae28180008053140400040278d460002012c68f000100860048326803f17dc000401b8d6a000200cc6b30001005e1b180008027002413a40118d220002007c03504bd003637d80008017002412f805f011a0c846d5400980420002003c101249d00160768eb680030004042809322d6001405284db0aaa002400587d9000e13bc55d80268017000404280a50126012405140098002021435b8093000a4b94003801c80030034049916b000a004c37c800b01320e1400080a500f2002405180c7001d002e00c800a801b0034002801300c245ac29a80ae801f006c03340058126004403c809d0cf6004400f8005010214dc18a8029001e029426d8025002e470c01680450145005e008867b003e00e2007c67b003e02040028537010a1adc8e187a3001e2c7c0d5826b002d00a633d8011000a14dc05280290dbe028a014c02d25c9009610580a30356085403d40118022004c042802501020044009800c804b0274000809901262b543d586b7006500460008099013a00a435d916b108a1f743ff87a301260044129895f026e3aec052401197a2002c8438e80801f028c8b580790416003a004c0090021004e01286bb0142024c05f8012804f02e40054025804a018c04c402586e20262011c743047e2b4200cc02300520d9c04286790032028c01f809280331aec00885830cf2020405d806f210e0062011c08106ce013a00bc07b0126029400b800d0051005e26d80070ef9004e04991c10015003e04280a314520292000c06306e20e2400080170a66009441d807d03221fdc02a83750c4200ac00783ad00d6352c7968ac7111231e434b801300da027a007c621004a055c2d64001801e01cc03e8389054a159c000837f013602540c48700801f20ec0138091004605fc013800b001e02b442a8f21120202f2013c00b004e008c35b8122804f05fc011851108de1884018802a8047009c011808e804f0a9431080b70a6a017488d870100b200f2011c4d101110046008804d001602f4011806f010216bc0424023936617ec008806f0176097c040831300ae29ec1ea80708023008c00389b3017601bc2fd805704be00bc040831314f600440b28026805f17ec4d980bb02e9009e7bb84ff08d9008e00b916b003d001e01386ff04562ccc27f80750046001c032813706be276c885883d202a356c4db40238dfe08ac4ed80270dfe08ac59984ff005e008c1af822b000e04dc88580c1202a2a7a017c67b004e01d4003801e804f065c04980a509b600b4873802f0015008e003819700f1001e09b90210dfe14cc112838d06be001a008c0270141001e1f4803b021e0b2c003400f816a022429c808a800b007c0408023005a42cc00f8081062a00140078023005a0aec14a83910022081c0828085072a0264196837b0d8a1b442bb402d8d6e1ae403d80848023007c0168080800b008c298801f0102001437b807b00d21e8c90f8576800b007c040800502fe008c2988079010a1adc35e87ab0022060404c86b7065a42cc58f8391040e34341be40058046007c040804100f6021435b85550d7a1f643d58b1f040e00149018579014e029474d8092800b02143128627017a025c00240418126008c2988041040e011c04280c504d5011e37b85768083007c03480398f462c7c0404023814601e4020801f0046026402380390096020201cc0b30d6e1ae4042801b0022025c30f807f010e020c33780771fe618541548637007202a4251404780f2028c105801f0102028481c87550f520142020c0a302fe010435c801109a20282008c01b012e0042020c01f010201e4051820b005b1ffc3d18050804701e4051820b003e020435d90f30d7a1e8c3ab802307860212011c6bb06ce028c105804f01420f1418a8d1506d240e200fc079055a007c00680990d76008c04e882721e6204c3d18047005a1aec41f878f01661bdc03d88ad030202f434a83b7020a1bac1c886251e3e0db41b782990cb6194c2d483cd0081011e00680af014201e400f80990d7620fc753853709a2028c03d81810a1e0292016c02d0145008e05780230142003403d8046804700340598d71003e) (ReplayFast.packedGroup 2 0x17000600a40004003800200ac00e4001801a000c9168001005a007c0128019006a00140898fa31f9200e2002c03f11fa0102001c001005a007c2d98e17000600cc089803e8007000401685b31c2e16d4001802500321b14360801f0b2e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28028 : (runProg 6 (evenMask 217) (s28028,get4 s28028 0) p28028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h40 h44 h46 h54 h56 h64 h76 h84 h90 h91 h106 h107 h114 h117 h120
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u104 := (R u40 Z2030 40)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s28028 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3764,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z748 71),(R (R (R Z5342 u26 26) u90 90) u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),Z6666,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7714 u44 44),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R Z165 u12 12),(R Z4163 u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z974,Z5586,Z974,Z974⟩,⟨(R u117 Z1905 117),Z6898,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 Z340 7),Z4484,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1172 71),(R Z5841 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u76 Z2287 76),Z7126,(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R Z3315 u120 120)⟩,⟨⟨Z609,(R (R (R Z5077 u26 26) u84 84) u90 90),Z609,Z609⟩,⟨(R Z1498 u125 125),Z6342,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u57 Z2516 57),Z7421,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3828,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z797 76),(R (R (R Z5364 u26 26) u90 90) u107 107),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1787,(R Z6760 u44 44),Z1787,Z1787⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7757 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z268,Z4251,Z268,Z268⟩,⟨Z1054,Z5652,Z1054,Z1054⟩,⟨(R Z1973 u104 104),Z6935,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R (R (R Z3097 u28 28) u44 44) u64 64)⟩,⟨⟨(R u1 Z396 1),(R Z4595 u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6002,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2339,Z7246,Z2339,Z2339⟩,Z3372⟩,⟨⟨Z647,(R Z5130 u84 84),Z647,Z647⟩,⟨Z1581,(R Z6411 u28 28),Z1581,Z1581⟩,⟨Z2629,Z7498,Z2629,Z2629⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3874,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z843 65),(R (R (R Z5388 u26 26) u90 90) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1822,Z6816,Z1822,Z1822⟩,⟨(R u56 Z2885 56),(R Z7851 u44 44),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z298,(R (R Z4284 u26 26) u90 90),Z298,Z298⟩,⟨Z1104,(R Z5675 u107 107),Z1104,Z1104⟩,⟨(R u71 Z2018 71),Z6986,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3201 126)⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4907 u84 84),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u91 Z1376 91),(R Z6086 u44 44),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2413,Z7300,Z2413,Z2413⟩,Z3425⟩,⟨⟨Z683,(R (R (R Z5198 u26 26) u90 90) u106 106),Z683,Z683⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6506,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2655,Z7586,Z2655,Z2655⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4059 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z5417 u26 26) u90 90),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1860,(R Z6878 u44 44),Z1860,Z1860⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z324 71),Z4419,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1135 7),Z5725,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2097 57),Z7021,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3245⟩,⟨⟨(R u76 Z584 76),Z4997,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u91 Z1427 91),Z6198,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2453 u107 107),(R Z7355 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3475⟩,⟨⟨(R u7 Z710 7),(R Z5283 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1654,(R Z6566 u28 28),Z1654,Z1654⟩,⟨(R u56 Z2672 56),Z7636,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3780,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z761,(R (R Z5350 u26 26) u90 90),Z761,Z761⟩,⟨Z1734,(R Z6694 u44 44),Z1734,Z1734⟩,⟨(R u117 Z2749 117),(R Z7729 u44 44),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4182 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z982,(R Z5602 u114 114),Z982,Z982⟩,⟨Z1924,Z6908,Z1924,Z1924⟩,(R u57 Z3030 57)⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4523,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1183,Z5899,Z1183,Z1183⟩,⟨Z2306,(R Z7167 u44 44),Z2306,Z2306⟩,Z3323⟩,⟨⟨Z625,(R (R (R Z5081 u26 26) u84 84) u90 90),Z625,Z625⟩,⟨(R u126 Z1536 126),(R Z6362 u28 28),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7443,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3840,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u76 Z802 76),(R (R Z5368 u26 26) u90 90),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1791,Z6780,Z1791,Z1791⟩,⟨(R u56 Z2832 56),(R Z7766 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z286,(R (R Z4263 u26 26) u90 90),Z286,Z286⟩,⟨(R u117 Z1067 117),(R Z5657 u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1977,Z6945,Z1977,Z1977⟩,Z3115⟩,⟨⟨(R u65 Z422 65),(R Z4618 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6018,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2346 u125 125),(R Z7255 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3380⟩,⟨⟨Z652,(R Z5146 u84 84),Z652,Z652⟩,⟨(R u91 Z1585 91),(R Z6434 u44 44),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2635,Z7515,Z2635,Z2635⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3878,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z851 65),(R (R Z5392 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u40 Z1830 40),Z6837,(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R u57 Z2936 57)⟩,⟨⟨(R u7 Z307 7),(R (R Z4294 u26 26) u90 90),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨Z1116,(R Z5681 u114 114),Z1116,Z1116⟩,⟨(R u71 Z2023 71),Z6991,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3205 126)⟩,⟨⟨(R Z519 u27 27),(R (R (R Z4943 u26 26) u90 90) u107 107),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1381 91),Z6098,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2429,(R Z7322 u28 28),Z2429,Z2429⟩,Z3441⟩,⟨⟨Z689,(R (R (R Z5202 u26 26) u90 90) u114 114),Z689,Z689⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6519 u44 44),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2659,(R Z7591 u28 28),Z2659,Z2659⟩,Z3675⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4079,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z924,Z5524,Z924,Z924⟩,⟨(R Z1867 u104 104),Z6885,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z328 71),(R Z4435 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),Z5752,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2131 u106 106) u107 107),Z7026,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3257⟩,⟨⟨(R u76 Z588 76),Z5041,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1461,Z6245,Z1461,Z1461⟩,⟨Z2481,(R Z7361 u28 28),Z2481,Z2481⟩,Z3500⟩,⟨⟨(R u7 Z719 7),Z5312,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1658,Z6602,Z1658,Z1658⟩,⟨(R u56 Z2679 56),(R Z7649 u28 28),(R u56 Z2679 56),(R u56 Z2679 56)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3786,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z782,(R (R (R Z5354 u26 26) u90 90) u107 107),Z782,Z782⟩,⟨(R Z1760 u106 106),Z6702,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2761 117),(R Z7741 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4191 u26 26) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z992 u28 28),(R (R Z5611 u106 106) u114 114),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6916,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨(R u71 Z365 71),Z4551,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1193,Z5978,Z1193,Z1193⟩,⟨(R Z2319 u46 46),Z7181,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3335⟩,⟨⟨Z631,(R (R (R Z5087 u26 26) u84 84) u90 90),Z631,Z631⟩,⟨Z1553,Z6374,Z1553,Z1553⟩,⟨(R Z2582 u54 54),Z7461,(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3860,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z811,(R (R (R Z5374 u26 26) u90 90) u106 106),Z811,Z811⟩,⟨(R Z1813 u107 107),Z6793,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u117 Z2863 117),Z7801,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z290,(R (R Z4271 u26 26) u90 90),Z290,Z290⟩,⟨Z1079,(R Z5664 u106 106),Z1079,Z1079⟩,⟨(R u40 (R u7 Z1987 7) 40),Z6965,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,Z3119⟩,⟨⟨(R u65 Z430 65),Z4647,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6030,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u126 Z2388 126),(R Z7274 u44 44),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3386⟩,⟨⟨Z663,(R (R Z5178 u84 84) u114 114),Z663,Z663⟩,⟨(R u91 Z1592 91),Z6450,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2644,(R (R Z7527 u28 28) u44 44),Z2644,Z2644⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z859,(R (R Z5398 u26 26) u90 90),Z859,Z859⟩,⟨Z1846,(R Z6846 u28 28),Z1846,Z1846⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z315 7),(R (R Z4307 u26 26) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1123,Z5688,Z1123,Z1123⟩,⟨(R u56 (R u40 Z2044 40) 56),(R Z6999 u28 28),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u76 Z573 76),(R (R Z4950 u26 26) u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u91 Z1387 91),(R Z6130 u28 28),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2437,(R Z7333 u28 28),Z2437,Z2437⟩,Z3449⟩,⟨⟨Z699,Z5239,Z699,Z699⟩,⟨Z1640,Z6531,Z1640,Z1640⟩,⟨Z2663,(R Z7596 u28 28),Z2663,Z2663⟩,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4127 u26 26) u84 84) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z942 u27 27),(R Z5536 u114 114),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1893,Z6889,Z1893,Z1893⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z332 71),(R Z4447 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),(R Z5788 u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2162 u44 44) u46 46),Z7035,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,(R Z3261 u125 125)⟩,⟨⟨(R u76 Z592 76),(R (R Z5064 u84 84) u107 107),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1475,Z6294,Z1475,Z1475⟩,⟨(R Z2501 u104 104),Z7375,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3506⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5331 u26 26) u90 90) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1689 65),Z6622,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u56 Z2684 56),(R Z7691 u28 28),(R u56 Z2684 56),(R u56 Z2684 56)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u76 Z790 76),(R (R Z5358 u26 26) u90 90),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R Z1764 u106 106) u114 114),Z6740,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7751 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4219 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1046 u53 53),(R Z5626 u114 114),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1968,Z6925,Z1968,Z1968⟩,Z3071⟩,⟨⟨Z387,(R Z4582 u106 106),Z387,Z387⟩,⟨Z1203,(R Z5990 u28 28),Z1203,Z1203⟩,⟨Z2330,(R Z7205 u28 28),Z2330,Z2330⟩,Z3353⟩,⟨⟨Z638,(R Z5120 u84 84),Z638,Z638⟩,⟨(R Z1575 u27 27),Z6398,(R Z1575 u27 27),(R Z1575 u27 27)⟩,⟨Z2619,(R Z7485 u44 44),Z2619,Z2619⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3864,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z825 1),(R (R (R Z5382 u26 26) u90 90) u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1817 u107 107),Z6804,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2868,Z7830,Z2868,Z2868⟩⟩,⟨⟨Z294,(R (R (R Z4278 u26 26) u90 90) u107 107),Z294,Z294⟩,⟨(R Z1099 u54 54),(R Z5670 u106 106),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u7 Z1995 7),Z6976,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4671,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u91 Z1369 91),Z6050,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2402,(R Z7288 u44 44),Z2402,Z2402⟩,Z3413⟩,⟨⟨Z679,(R (R Z5194 u26 26) u90 90),Z679,Z679⟩,⟨(R u91 Z1598 91),(R Z6495 u28 28),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2648,Z7564,Z2648,Z2648⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3886,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z885 u26 26),(R (R (R Z5406 u26 26) u90 90) u114 114),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1853,Z6863,Z1853,Z1853⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z319 71),Z4371,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1127,(R Z5697 u114 114),Z1127,Z1127⟩,⟨Z2083,Z7016,Z2083,Z2083⟩,(R Z3232 u64 64)⟩,⟨⟨(R u76 Z579 76),(R Z4993 u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u91 Z1391 91),Z6162,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2449 u107 107),(R Z7343 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3469⟩,⟨⟨Z703,Z5246,Z703,Z703⟩,⟨Z1649,(R (R Z6554 u28 28) u44 44),Z1649,Z1649⟩,⟨(R u56 Z2667 56),Z7616,(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3710⟩⟩,⟨⟨⟨Z160,(R Z4139 u84 84),Z160,Z160⟩,⟨(R u91 Z961 91),(R Z5558 u107 107),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1899,Z6893,Z1899,Z1899⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u7 Z336 7),Z4467,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),(R Z5816 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2210 u44 44),(R Z7072 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u76 Z596 76),(R Z5071 u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1490,Z6314,Z1490,Z1490⟩,⟨(R Z2505 u104 104),Z7396,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3519⟩,⟨⟨(R u71 Z740 71),(R (R Z5338 u26 26) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1698 65),Z6642,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2713 u114 114) u120 120),Z7705,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3775,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z749 71),(R (R Z5344 u26 26) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,Z6670,Z1712,Z1712⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z7716,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R Z166 u12 12),(R (R Z4168 u84 84) u114 114),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z976,Z5587,Z976,Z976⟩,⟨(R u117 Z1911 117),Z6899,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4491 u114 114),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u71 Z1174 71),Z5852,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u76 Z2288 76),(R Z7135 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3317⟩,⟨⟨Z620,(R (R (R (R Z5078 u26 26) u84 84) u90 90) u106 106),Z620,Z620⟩,⟨(R Z1499 u125 125),Z6350,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7424 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3829,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z798,(R (R Z5365 u26 26) u90 90),Z798,Z798⟩,⟨Z1788,Z6767,Z1788,Z1788⟩,⟨(R u126 Z2818 126),(R (R Z7763 u28 28) u44 44),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z269,(R (R Z4258 u26 26) u90 90),Z269,Z269⟩,⟨(R u117 Z1056 117),(R Z5653 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1974 u104 104),(R Z6936 u28 28),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z3102⟩,⟨⟨(R u1 Z398 1),(R (R Z4599 u107 107) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6003,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2342 u125 125),(R Z7249 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3373⟩,⟨⟨Z649,(R (R Z5132 u84 84) u114 114),Z649,Z649⟩,⟨Z1582,Z6418,Z1582,Z1582⟩,⟨Z2632,Z7499,Z2632,Z2632⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z845 65),(R (R (R Z5389 u26 26) u90 90) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u40 Z1824 40),(R Z6829 u28 28),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u56 (R u40 Z2888 40) 56),Z7852,(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4286 u26 26) u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1105,(R Z5678 u107 107),Z1105,Z1105⟩,⟨(R u71 Z2019 71),(R Z6988 u44 44),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3202 126)⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R (R Z4921 u26 26) u90 90),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u91 Z1377 91),Z6089,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2415,Z7301,Z2415,Z2415⟩,Z3427⟩,⟨⟨Z685,(R (R (R Z5199 u26 26) u90 90) u107 107),Z685,Z685⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6507,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2656,(R Z7588 u28 28),Z2656,Z2656⟩,Z3665⟩⟩,⟨⟨⟨Z87,Z4067,Z87,Z87⟩,⟨(R (R Z915 u90 90) u114 114),Z5521,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1864,(R Z6879 u44 44),Z1864,Z1864⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z325 71),Z4423,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1137 7),Z5736,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2099 57),(R Z7023 u44 44),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3246⟩,⟨⟨(R u76 Z585 76),Z5010,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u91 (R u76 Z1430 76) 91),Z6209,(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨Z2454,(R Z7356 u28 28),Z2454,Z2454⟩,Z3489⟩,⟨⟨(R u7 Z713 7),(R Z5286 u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1655,(R Z6586 u44 44),Z1655,Z1655⟩,⟨(R u56 Z2673 56),Z7641,(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3782,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z774,(R (R Z5351 u26 26) u90 90),Z774,Z774⟩,⟨Z1735,(R Z6695 u44 44),Z1735,Z1735⟩,⟨(R u117 Z2755 117),(R Z7734 u28 28),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z194,(R Z4184 u84 84),Z194,Z194⟩,⟨Z983,Z5603,Z983,Z983⟩,⟨(R u40 Z1925 40),Z6911,(R u40 Z1925 40),(R u40 Z1925 40)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z361 71),Z4527,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1187,Z5954,Z1187,Z1187⟩,⟨Z2310,(R Z7168 u44 44),Z2310,Z2310⟩,Z3326⟩,⟨⟨Z626,(R (R (R (R Z5082 u26 26) u84 84) u90 90) u114 114),Z626,Z626⟩,⟨(R u126 Z1541 126),(R Z6363 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7447 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u76 Z803 76),(R (R Z5371 u26 26) u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1792,Z6786,Z1792,Z1792⟩,⟨(R u56 Z2834 56),(R Z7768 u28 28),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨Z287,(R (R Z4265 u26 26) u90 90),Z287,Z287⟩,⟨Z1070,Z5658,Z1070,Z1070⟩,⟨(R u40 (R u7 Z1981 7) 40),Z6957,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,Z3116⟩,⟨⟨(R u65 Z424 65),(R Z4619 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1235,Z6022,Z1235,Z1235⟩,⟨(R u126 Z2377 126),Z7262,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3382⟩,⟨⟨Z653,(R (R Z5155 u84 84) u106 106),Z653,Z653⟩,⟨(R u91 Z1586 91),Z6438,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2640,(R Z7518 u44 44),Z2640,Z2640⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z853 65),(R (R Z5395 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u40 Z1831 40),(R Z6840 u28 28),(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u57 Z2937 57)⟩,⟨⟨(R u7 Z308 7),(R (R Z4295 u26 26) u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1118,Z5682,Z1118,Z1118⟩,⟨(R u56 (R u40 Z2036 40) 56),(R Z6994 u28 28),(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R (R Z4944 u26 26) u90 90),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R u91 Z1384 91),Z6114,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2430,Z7325,Z2430,Z2430⟩,Z3443⟩,⟨⟨Z692,(R (R Z5206 u26 26) u90 90),Z692,Z692⟩,⟨Z1634,Z6526,Z1634,Z1634⟩,⟨Z2660,(R (R Z7593 u28 28) u44 44),Z2660,Z2660⟩,Z3677⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4087 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z938 u27 27),(R Z5526 u114 114),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1869 u104 104),Z6886,(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z329 71),Z4439,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),(R (R Z5762 u106 106) u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z7031 u44 44),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,(R Z3258 u125 125)⟩,⟨⟨(R u76 Z589 76),Z5056,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1469 u30 30),Z6266,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2486,Z7364,Z2486,Z2486⟩,Z3501⟩,⟨⟨(R u7 Z720 7),(R (R Z5328 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1663 1),(R Z6614 u44 44),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2680,(R Z7650 u28 28),Z2680,Z2680⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3787,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z783 u12 12),(R (R Z5355 u26 26) u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1761 u114 114),Z6710,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u117 Z2764 117),(R (R Z7744 u28 28) u44 44),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4199,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z996 u28 28),(R Z5612 u106 106),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1957,Z6920,Z1957,Z1957⟩,(R u121 Z3055 121)⟩,⟨⟨(R u71 Z366 71),(R (R Z4555 u106 106) u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u56 Z1195 56),Z5982,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R Z2320 u46 46),Z7185,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3341⟩,⟨⟨Z632,(R Z5114 u84 84),Z632,Z632⟩,⟨Z1555,(R Z6386 u44 44),Z1555,Z1555⟩,⟨(R Z2585 u54 54),(R Z7470 u44 44),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z814 1),(R (R (R Z5375 u26 26) u90 90) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1814,Z6795,Z1814,Z1814⟩,⟨(R u117 Z2864 117),(R Z7813 u44 44),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z291,(R (R Z4272 u26 26) u90 90),Z291,Z291⟩,⟨Z1082,(R Z5665 u106 106),Z1082,Z1082⟩,⟨(R u7 Z1990 7),(R Z6972 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3120⟩,⟨⟨(R u65 Z431 65),(R Z4651 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),Z6031,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2390 126),Z7276,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3388⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5181 u84 84) u114 114),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1594,Z6482,Z1594,Z1594⟩,⟨Z2645,(R Z7529 u28 28),Z2645,Z2645⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z864,(R (R Z5401 u26 26) u90 90),Z864,Z864⟩,⟨Z1847,Z6856,Z1847,Z1847⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z316 7),(R (R Z4308 u26 26) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1124,Z5691,Z1124,Z1124⟩,⟨(R u56 (R u40 Z2047 40) 56),Z7002,(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,(R u126 (R Z3210 u125 125) 126)⟩,⟨⟨(R u76 Z576 76),(R (R Z4951 u26 26) u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u91 Z1388 91),Z6134,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2441,Z7337,Z2441,Z2441⟩,Z3451⟩,⟨⟨Z700,Z5240,Z700,Z700⟩,⟨Z1641,(R Z6538 u28 28),Z1641,Z1641⟩,⟨Z2664,Z7605,Z2664,Z2664⟩,Z3692⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4134 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z943 u27 27),Z5541,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1894 u53 53),Z6890,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z333 71),Z4450,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1158 71),(R Z5794 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2204,Z7036,Z2204,Z2204⟩,(R Z3263 u125 125)⟩,⟨⟨(R u76 Z593 76),(R Z5066 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1484,Z6306,Z1484,Z1484⟩,⟨(R Z2502 u104 104),Z7377,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3512⟩,⟨⟨(R u71 Z733 71),(R (R Z5332 u26 26) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1692 65),Z6626,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 Z2685 56),(R (R Z7693 u28 28) u44 44),(R u56 Z2685 56),(R u56 Z2685 56)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3824,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z794,(R (R Z5361 u26 26) u90 90),Z794,Z794⟩,⟨Z1765,Z6741,Z1765,Z1765⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7752 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4223,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1049 u53 53),Z5627,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1969,Z6926,Z1969,Z1969⟩,(R (R Z3092 u44 44) u64 64)⟩,⟨⟨(R u1 Z389 1),(R Z4586 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1210,Z5994,Z1210,Z1210⟩,⟨Z2332,(R Z7217 u28 28),Z2332,Z2332⟩,Z3355⟩,⟨⟨Z641,(R (R Z5121 u84 84) u114 114),Z641,Z641⟩,⟨(R Z1578 u27 27),Z6406,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2620,Z7488,Z2620,Z2620⟩,Z3609⟩⟩,⟨⟨⟨Z35,Z3866,Z35,Z35⟩,⟨(R u1 Z827 1),(R (R (R Z5383 u26 26) u90 90) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1818,Z6807,Z1818,Z1818⟩,⟨Z2869,Z7831,Z2869,Z2869⟩⟩,⟨⟨Z295,(R (R (R Z4279 u26 26) u90 90) u107 107),Z295,Z295⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5672 u107 107),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),Z6979,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R Z462 u12 12),(R Z4688 u114 114),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u91 Z1372 91),Z6058,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2404,Z7290,Z2404,Z2404⟩,Z3415⟩,⟨⟨Z680,(R (R Z5195 u26 26) u90 90),Z680,Z680⟩,⟨Z1603,Z6498,Z1603,Z1603⟩,⟨Z2649,(R Z7568 u28 28),Z2649,Z2649⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3903 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z887,(R (R (R Z5407 u26 26) u90 90) u114 114),Z887,Z887⟩,⟨Z1854,(R Z6865 u44 44),Z1854,Z1854⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z320 71),Z4379,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1128,Z5700,Z1128,Z1128⟩,⟨(R u57 Z2086 57),(R Z7018 u44 44),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u76 Z580 76),Z4994,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u91 Z1392 91),Z6178,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2450 u107 107),Z7346,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3470⟩,⟨⟨Z704,Z5250,Z704,Z704⟩,⟨Z1650,(R (R Z6555 u28 28) u44 44),Z1650,Z1650⟩,⟨Z2668,(R Z7627 u44 44),Z2668,Z2668⟩,Z3712⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4142 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z966 u84 84),(R Z5560 u114 114),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u117 Z1900 117),Z6894,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 Z337 7),(R Z4478 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),Z5821,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2212 u44 44),Z7093,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u76 Z597 76),(R Z5072 u84 84),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R Z1495 u125 125),Z6318,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2506 u104 104),Z7398,(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3521⟩,⟨⟨(R u71 Z742 71),(R (R Z5339 u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1700 65),Z6646,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z7708 u44 44),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3776,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z751 71),(R (R Z5345 u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1726,(R Z6689 u44 44),Z1726,Z1726⟩,⟨(R u117 Z2746 117),(R Z7727 u44 44),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u76 Z178 76),(R Z4170 u84 84),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z977,Z5590,Z977,Z977⟩,⟨(R u117 Z1914 117),Z6900,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z342 7),Z4510,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1175 71),(R Z5855 u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2289 u106 106) u107 107),Z7145,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,Z3318⟩,⟨⟨Z621,(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),Z621,Z621⟩,⟨(R u126 Z1530 126),Z6358,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2547 121),(R Z7440 u44 44),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3830,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z800,(R (R Z5366 u26 26) u90 90),Z800,Z800⟩,⟨Z1789,Z6772,Z1789,Z1789⟩,⟨Z2825,(R (R Z7764 u28 28) u44 44),Z2825,Z2825⟩⟩,⟨⟨Z270,(R (R Z4259 u26 26) u90 90),Z270,Z270⟩,⟨(R u117 Z1058 117),(R Z5654 u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1975,Z6939,Z1975,Z1975⟩,Z3103⟩,⟨⟨(R u65 Z418 65),(R Z4602 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1232 u120 120),Z6006,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2344 u125 125),(R Z7250 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3375⟩,⟨⟨Z650,(R Z5136 u84 84),Z650,Z650⟩,⟨Z1583,Z6422,Z1583,Z1583⟩,⟨Z2633,Z7510,Z2633,Z2633⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3876,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z847 65),(R (R Z5390 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u40 Z1825 40),Z6832,(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R u56 (R u40 Z2897 40) 56)⟩,⟨⟨(R u7 Z305 7),(R (R Z4288 u26 26) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1108,(R Z5679 u107 107),Z1108,Z1108⟩,⟨(R u71 Z2021 71),Z6989,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3203 126)⟩,⟨⟨(R Z515 u12 12),(R (R Z4940 u26 26) u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u91 Z1378 91),Z6090,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2423,Z7314,Z2423,Z2423⟩,Z3428⟩,⟨⟨Z686,(R (R Z5200 u26 26) u90 90),Z686,Z686⟩,⟨(R (R Z1630 u30 30) u64 64),Z6510,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2657,(R Z7589 u28 28),Z2657,Z2657⟩,Z3670⟩⟩,⟨⟨⟨Z88,Z4071,Z88,Z88⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5522 u106 106),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R Z1865 u104 104),Z6881,(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z326 71),Z4425,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1139 7),Z5737,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2126 121),Z7024,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3254⟩,⟨⟨(R u76 Z586 76),(R Z5019 u106 106),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u76 Z1439 76),(R Z6218 u44 44),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u40 Z2463 40),(R Z7359 u28 28),(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3495⟩,⟨⟨(R u7 Z714 7),Z5296,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1656,(R Z6587 u44 44),Z1656,Z1656⟩,⟨(R u56 Z2677 56),(R Z7646 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3783,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z779 u12 12),(R (R Z5352 u26 26) u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1751,(R Z6698 u44 44),Z1751,Z1751⟩,⟨(R u117 Z2757 117),(R Z7735 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4186 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z986,Z5606,Z986,Z986⟩,⟨(R u40 Z1928 40),Z6914,(R u40 Z1928 40),(R u40 Z1928 40)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u71 Z362 71),(R Z4531 u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u56 Z1189 56),Z5970,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R Z2316 u46 46),Z7176,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3328⟩,⟨⟨Z628,(R (R (R Z5083 u26 26) u84 84) u90 90),Z628,Z628⟩,⟨(R u126 Z1542 126),Z6366,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2576,(R Z7451 u28 28),Z2576,Z2576⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3858,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z804,(R (R Z5372 u26 26) u90 90),Z804,Z804⟩,⟨Z1794,(R Z6789 u44 44),Z1794,Z1794⟩,⟨(R Z2851 u53 53),(R Z7792 u44 44),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z288,(R (R Z4266 u26 26) u90 90),Z288,Z288⟩,⟨Z1076,Z5661,Z1076,Z1076⟩,⟨(R u40 (R u7 Z1984 7) 40),Z6959,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,Z3117⟩,⟨⟨(R u65 Z427 65),Z4623,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6026,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u126 Z2382 126),Z7265,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3384⟩,⟨⟨Z654,(R (R Z5172 u84 84) u114 114),Z654,Z654⟩,⟨(R u91 Z1590 91),Z6442,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2642,Z7520,Z2642,Z2642⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z854 65),(R (R Z5396 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1834,(R Z6841 u28 28),Z1834,Z1834⟩,(R u57 Z2938 57)⟩,⟨⟨(R u7 Z309 7),(R (R Z4305 u26 26) u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1119,Z5685,Z1119,Z1119⟩,⟨(R u56 (R u40 Z2038 40) 56),(R Z6995 u28 28),(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R (R Z4945 u26 26) u90 90),(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨(R u91 Z1385 91),Z6118,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2431,Z7326,Z2431,Z2431⟩,Z3445⟩,⟨⟨Z693,(R (R Z5207 u26 26) u90 90),Z693,Z693⟩,⟨Z1637,Z6527,Z1637,Z1637⟩,⟨Z2661,(R Z7594 u28 28),Z2661,Z2661⟩,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4123 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z940,Z5527,Z940,Z940⟩,⟨(R Z1870 u104 104),Z6887,(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z330 71),Z4442,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),(R Z5763 u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z7032 u44 44),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,(R Z3259 u125 125)⟩,⟨⟨(R u76 Z590 76),(R Z5062 u84 84),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1470 u30 30),Z6269,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2487,Z7367,Z2487,Z2487⟩,Z3503⟩,⟨⟨(R u7 Z722 7),(R (R Z5329 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1666 1),(R Z6615 u44 44),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2681,(R Z7689 u28 28),Z2681,Z2681⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3789,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u76 Z785 76),(R (R Z5356 u26 26) u90 90),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R Z1762 u106 106) u114 114),Z6713,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7746 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4203,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1023,(R Z5617 u107 107),Z1023,Z1023⟩,⟨Z1959,(R Z6922 u28 28),Z1959,Z1959⟩,(R u121 (R u91 Z3057 91) 121)⟩,⟨⟨(R u71 Z368 71),(R Z4559 u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u56 Z1197 56),Z5986,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2325,Z7186,Z2325,Z2325⟩,Z3351⟩,⟨⟨Z635,(R (R Z5118 u84 84) u107 107),Z635,Z635⟩,⟨Z1557,Z6390,Z1557,Z1557⟩,⟨(R Z2586 u54 54),(R Z7483 u44 44),(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3862,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z817 1),(R (R (R Z5380 u26 26) u90 90) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1815 u107 107),(R Z6796 u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2865 117),(R Z7827 u44 44),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z292,(R (R (R Z4274 u26 26) u90 90) u106 106),Z292,Z292⟩,⟨Z1088,(R (R Z5666 u106 106) u114 114),Z1088,Z1088⟩,⟨(R u7 Z1992 7),Z6973,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3121⟩,⟨⟨Z436,Z4665,Z436,Z436⟩,⟨(R u121 Z1280 121),Z6042,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2394 126),Z7281,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3390⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5182 u84 84) u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1595,Z6486,Z1595,Z1595⟩,⟨Z2646,(R Z7548 u44 44),Z2646,Z2646⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3884,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z868,(R (R Z5402 u26 26) u90 90),Z868,Z868⟩,⟨Z1848,(R Z6859 u44 44),Z1848,Z1848⟩,(R u57 Z2942 57)⟩,⟨⟨(R u7 Z317 7),(R (R Z4310 u26 26) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1125,(R Z5693 u114 114),Z1125,Z1125⟩,⟨(R u56 (R u40 Z2050 40) 56),Z7003,(R u56 (R u40 Z2050 40) 56),(R u56 (R u40 Z2050 40) 56)⟩,Z3211⟩,⟨⟨(R u76 Z577 76),Z4979,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u91 Z1389 91),Z6145,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2443,(R Z7339 u44 44),Z2443,Z2443⟩,Z3456⟩,⟨⟨Z701,(R Z5241 u114 114),Z701,Z701⟩,⟨Z1643,(R Z6542 u28 28),Z1643,Z1643⟩,⟨Z2665,(R Z7614 u44 44),Z2665,Z2665⟩,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4135 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z954 91),(R (R Z5545 u106 106) u114 114),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1895 u53 53),(R Z6891 u28 28),(R Z1895 u53 53),(R Z1895 u53 53)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z334,Z4462,Z334,Z334⟩,⟨(R u71 Z1161 71),(R Z5800 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2207,Z7051,Z2207,Z2207⟩,(R u126 Z3291 126)⟩,⟨⟨(R u76 Z594 76),(R (R Z5067 u84 84) u114 114),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1485,Z6307,Z1485,Z1485⟩,⟨Z2503,(R Z7384 u44 44),Z2503,Z2503⟩,Z3515⟩,⟨⟨(R u71 Z736 71),(R (R Z5333 u26 26) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1694 65),(R Z6638 u44 44),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2686,(R Z7695 u28 28),Z2686,Z2686⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3826,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u76 Z795 76),(R (R Z5362 u26 26) u90 90),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1773,(R Z6744 u44 44),Z1773,Z1773⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7753 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z247,Z4227,Z247,Z247⟩,⟨Z1051,(R Z5638 u114 114),Z1051,Z1051⟩,⟨(R Z1971 u104 104),Z6929,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u1 Z392 1),(R Z4591 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1222,Z5998,Z1222,Z1222⟩,⟨Z2334,Z7224,Z2334,Z2334⟩,Z3357⟩,⟨⟨Z644,(R Z5125 u84 84),Z644,Z644⟩,⟨(R Z1579 u27 27),(R Z6409 u28 28),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2623,Z7490,Z2623,Z2623⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z828 1),(R (R (R (R Z5384 u26 26) u90 90) u107 107) u114 114),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u40 Z1819 40),(R Z6808 u28 28),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R Z2876 u120 120),(R Z7838 u44 44),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z296,(R (R Z4282 u26 26) u90 90),Z296,Z296⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5673 u107 107),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),Z6980,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩,⟨⟨(R u76 Z467 76),Z4730,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u91 Z1373 91),(R Z6062 u28 28),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2407,Z7295,Z2407,Z2407⟩,Z3422⟩,⟨⟨Z681,(R (R Z5196 u26 26) u90 90),Z681,Z681⟩,⟨Z1606,Z6502,Z1606,Z1606⟩,⟨Z2651,(R Z7578 u28 28),Z2651,Z2651⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3967,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5410 u26 26) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1858,Z6866,Z1858,Z1858⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z321 71),(R Z4387 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1129,(R (R Z5711 u106 106) u114 114),Z1129,Z1129⟩,⟨(R u57 Z2089 57),Z7019,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u76 Z581 76),Z4995,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u91 Z1393 91),Z6190,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2451,Z7347,Z2451,Z2451⟩,Z3471⟩,⟨⟨Z705,(R Z5269 u106 106),Z705,Z705⟩,⟨Z1652,(R Z6558 u28 28),Z1652,Z1652⟩,⟨Z2670,Z7630,Z2670,Z2670⟩,Z3713⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4155 u84 84) u107 107),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z971,(R Z5566 u114 114),Z971,Z971⟩,⟨Z1902,Z6895,Z1902,Z1902⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4481,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u71 Z1169 71),(R Z5826 u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2285,(R Z7097 u28 28),Z2285,Z2285⟩,(R u126 Z3303 126)⟩,⟨⟨(R u76 Z598 76),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R Z1496 u125 125),Z6325,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2507,Z7409,Z2507,Z2507⟩,Z3524⟩,⟨⟨(R u71 Z745 71),(R (R Z5340 u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1701 65),Z6650,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z7710,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3778,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z758,(R (R (R Z5346 u26 26) u90 90) u114 114),Z758,Z758⟩,⟨Z1729,(R Z6690 u44 44),Z1729,Z1729⟩,⟨(R u117 Z2748 117),(R Z7728 u44 44),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u76 Z185 76),(R Z4172 u84 84),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z980,Z5591,Z980,Z980⟩,⟨Z1919,Z6905,Z1919,Z1919⟩,(R u57 Z3029 57)⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4519 u107 107),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1182,(R Z5862 u114 114),Z1182,Z1182⟩,⟨Z2295,(R Z7154 u44 44),Z2295,Z2295⟩,Z3321⟩,⟨⟨Z623,(R (R (R Z5080 u26 26) u84 84) u90 90),Z623,Z623⟩,⟨(R u126 Z1535 126),Z6359,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2548 121),Z7442,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3833,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u76 Z801 76),(R (R (R Z5367 u26 26) u90 90) u114 114),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1790,Z6779,Z1790,Z1790⟩,⟨(R u56 Z2830 56),(R (R Z7765 u28 28) u44 44),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨Z285,(R (R Z4262 u26 26) u90 90),Z285,Z285⟩,⟨(R u117 Z1064 117),Z5655,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1976 u104 104),Z6940,(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z3114⟩,⟨⟨(R u65 Z421 65),(R Z4614 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z6014 u44 44),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2345 u125 125),(R (R Z7253 u28 28) u44 44),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3376⟩,⟨⟨Z651,(R (R Z5142 u84 84) u114 114),Z651,Z651⟩,⟨(R u91 Z1584 91),Z6426,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2634,(R Z7512 u28 28),Z2634,Z2634⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3877,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5391 u26 26) u90 90) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1828,(R Z6835 u44 44),Z1828,Z1828⟩,(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4291 u26 26) u90 90) u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1114,Z5680,Z1114,Z1114⟩,⟨(R u71 Z2022 71),Z6990,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3204 126)⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R (R Z4941 u26 26) u90 90),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R u91 Z1379 91),Z6094,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2425,Z7320,Z2425,Z2425⟩,Z3430⟩,⟨⟨Z687,(R (R Z5201 u26 26) u90 90),Z687,Z687⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z6518 u44 44),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2658,(R Z7590 u28 28),Z2658,Z2658⟩,Z3672⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4076,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z917,(R Z5523 u107 107),Z917,Z917⟩,⟨(R Z1866 u104 104),Z6884,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z327 71),Z4427,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),(R Z5741 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),Z7025,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3255⟩,⟨⟨(R u76 Z587 76),(R (R Z5023 u107 107) u114 114),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1447,Z6226,Z1447,Z1447⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7360 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3498⟩,⟨⟨(R u7 Z716 7),Z5297,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1657,Z6594,Z1657,Z1657⟩,⟨(R u56 Z2678 56),(R (R Z7648 u28 28) u44 44),(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3784,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z780 u12 12),(R (R (R Z5353 u26 26) u90 90) u106 106),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1759 u106 106) u114 114),(R Z6699 u44 44),(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨(R u117 Z2758 117),(R (R Z7737 u28 28) u44 44),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4187 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z989,Z5607,Z989,Z989⟩,⟨(R u40 Z1937 40),Z6915,(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z363 71),Z4547,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u56 Z1191 56),Z5974,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2318 u46 46),Z7179,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3333⟩,⟨⟨Z629,(R (R (R Z5086 u26 26) u84 84) u90 90),Z629,Z629⟩,⟨(R u126 Z1546 126),Z6370,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2581 u54 54),Z7460,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3859,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z808,(R (R (R (R Z5373 u26 26) u90 90) u106 106) u107 107),Z808,Z808⟩,⟨Z1797,Z6791,Z1797,Z1797⟩,⟨(R u117 Z2862 117),(R Z7799 u44 44),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z289,(R (R Z4267 u26 26) u90 90),Z289,Z289⟩,⟨Z1077,(R (R Z5663 u106 106) u107 107),Z1077,Z1077⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z6961 u28 28),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,Z3118⟩,⟨⟨(R u65 Z428 65),(R Z4627 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6029,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u126 Z2384 126),Z7270,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3385⟩,⟨⟨Z657,(R Z5176 u84 84),Z657,Z657⟩,⟨(R u91 Z1591 91),Z6446,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2643,(R Z7524 u28 28),Z2643,Z2643⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z856 65),(R (R (R Z5397 u26 26) u90 90) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u40 Z1837 40),(R (R Z6844 u28 28) u44 44),(R u40 Z1837 40),(R u40 Z1837 40)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z314 7),(R (R Z4306 u26 26) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1121,(R Z5687 u114 114),Z1121,Z1121⟩,⟨(R u56 (R u40 Z2042 40) 56),(R (R Z6997 u28 28) u44 44),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u91 Z531 91),(R (R (R Z4946 u26 26) u90 90) u114 114),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1386 91),Z6126,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2435,Z7332,Z2435,Z2435⟩,Z3446⟩,⟨⟨Z695,(R Z5238 u107 107),Z695,Z695⟩,⟨Z1638,Z6530,Z1638,Z1638⟩,⟨Z2662,(R Z7595 u28 28),Z2662,Z2662⟩,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4126 u26 26) u84 84) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z941 u27 27),Z5530,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1871,Z6888,Z1871,Z1871⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z331 71),Z4443,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),(R (R Z5777 u106 106) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2161 u46 46),(R Z7033 u44 44),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R Z3260 u125 125)⟩,⟨⟨(R u76 Z591 76),(R (R Z5063 u84 84) u106 106),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1471 u30 30),Z6286,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2490,Z7370,Z2490,Z2490⟩,Z3505⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5330 u26 26) u90 90) u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),Z6618,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 Z2683 56),(R Z7690 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3821,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z787,(R (R (R Z5357 u26 26) u90 90) u114 114),Z787,Z787⟩,⟨(R (R Z1763 u106 106) u114 114),Z6724,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R (R u117 Z2767 117) u125 125),(R (R Z7750 u28 28) u44 44),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4211,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1044,Z5625,Z1044,Z1044⟩,⟨Z1960,Z6923,Z1960,Z1960⟩,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨(R Z386 u104 104),(R Z4562 u106 106),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u56 Z1200 56),Z5987,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2328,Z7200,Z2328,Z2328⟩,Z3352⟩,⟨⟨Z637,(R Z5119 u84 84),Z637,Z637⟩,⟨(R Z1574 u27 27),Z6394,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2613,(R Z7484 u44 44),Z2613,Z2613⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3863,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z823 1),(R (R (R Z5381 u26 26) u90 90) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1816 u107 107),Z6803,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u117 Z2866 117),(R Z7828 u44 44),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z293,(R (R (R Z4275 u26 26) u90 90) u106 106),Z293,Z293⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5667 u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),Z6975,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨Z440,Z4666,Z440,Z440⟩,⟨(R u91 Z1368 91),Z6046,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2401,(R Z7287 u44 44),Z2401,Z2401⟩,Z3412⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5185 u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u91 Z1597 91),(R Z6494 u28 28),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2647,(R Z7561 u44 44),Z2647,Z2647⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3885,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z877,(R (R (R Z5403 u26 26) u90 90) u114 114),Z877,Z877⟩,⟨Z1852,Z6861,Z1852,Z1852⟩,(R u57 Z2943 57)⟩,⟨⟨(R u71 Z318 71),(R (R Z4311 u26 26) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1126,(R Z5696 u114 114),Z1126,Z1126⟩,⟨(R u40 Z2052 40),Z7006,(R u40 Z2052 40),(R u40 Z2052 40)⟩,Z3231⟩,⟨⟨(R u76 Z578 76),(R Z4992 u106 106),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u91 Z1390 91),(R Z6154 u44 44),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2448 u107 107),Z7340,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3458⟩,⟨⟨Z702,Z5245,Z702,Z702⟩,⟨Z1646,(R (R Z6553 u28 28) u44 44),Z1646,Z1646⟩,⟨Z2666,Z7615,Z2666,Z2666⟩,Z3708⟩⟩,⟨⟨⟨Z141,(R Z4136 u84 84),Z141,Z141⟩,⟨(R u91 Z958 91),(R (R Z5553 u107 107) u114 114),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1897 u53 53),Z6892,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u7 Z335 7),Z4466,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),(R (R Z5805 u107 107) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2208,(R Z7058 u28 28),Z2208,Z2208⟩,(R u126 Z3293 126)⟩,⟨⟨(R u76 Z595 76),(R Z5068 u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1487,(R Z6310 u28 28),Z1487,Z1487⟩,⟨(R Z2504 u104 104),Z7386,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3517⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5334 u26 26) u90 90) u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1695 65),(R Z6639 u44 44),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2700,Z7698,Z2700,Z2700⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3827,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z796 76),(R (R (R Z5363 u26 26) u90 90) u106 106),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1779,Z6757,Z1779,Z1779⟩,⟨(R u126 (R u117 Z2806 117) 126),(R (R Z7755 u28 28) u44 44),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z267,(R Z4231 u114 114),Z267,Z267⟩,⟨(R u117 Z1053 117),(R Z5641 u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1972 u104 104),Z6931,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨⟨(R u1 Z395 1),(R Z4594 u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1229 u84 84),Z6001,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2336,(R Z7244 u44 44),Z2336,Z2336⟩,Z3359⟩,⟨⟨Z646,(R Z5126 u84 84),Z646,Z646⟩,⟨(R u91 Z1580 91),(R Z6410 u28 28),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2625,(R Z7491 u28 28),Z2625,Z2625⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3873,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z840 65),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1821,Z6815,Z1821,Z1821⟩,⟨(R u56 (R u40 Z2884 40) 56),(R Z7849 u44 44),(R u56 (R u40 Z2884 40) 56),(R u56 (R u40 Z2884 40) 56)⟩⟩,⟨⟨Z297,(R (R Z4283 u26 26) u90 90),Z297,Z297⟩,⟨Z1103,(R (R Z5674 u107 107) u114 114),Z1103,Z1103⟩,⟨(R u71 Z2016 71),Z6981,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u76 Z477 76),(R (R (R Z4905 u26 26) u84 84) u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u91 Z1375 91),Z6074,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2408,(R Z7297 u28 28),Z2408,Z2408⟩,Z3424⟩,⟨⟨Z682,(R (R Z5197 u26 26) u90 90),Z682,Z682⟩,⟨Z1614,Z6503,Z1614,Z1614⟩,⟨Z2652,(R Z7584 u44 44),Z2652,Z2652⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4058 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z5411 u26 26) u90 90),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1859,Z6867,Z1859,Z1859⟩,(R u57 Z2948 57)⟩,⟨⟨(R u71 Z322 71),(R Z4399 u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),(R Z5715 u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2095 57),Z7020,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u76 Z582 76),(R Z4996 u114 114),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u91 (R u76 Z1426 76) 91),(R Z6194 u28 28),(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨(R Z2452 u107 107),Z7350,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3472⟩,⟨⟨(R u7 Z707 7),(R Z5275 u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1653,(R Z6562 u28 28),Z1653,Z1653⟩,⟨(R u56 Z2671 56),Z7631,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3718⟩⟩,⟨⟨⟨Z164,(R Z4162 u84 84),Z164,Z164⟩,⟨Z973,(R Z5575 u114 114),Z973,Z973⟩,⟨(R u117 Z1903 117),(R Z6897 u44 44),(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z3018⟩,⟨⟨(R u7 Z339 7),Z4483,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1171 71),Z5837,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u76 Z2286 76),(R Z7124 u44 44),(R u76 Z2286 76),(R u76 Z2286 76)⟩,(R u126 Z3306 126)⟩,⟨⟨Z599,(R (R (R Z5076 u26 26) u84 84) u90 90),Z599,Z599⟩,⟨(R Z1497 u125 125),(R Z6334 u44 44),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u57 Z2509 57),(R Z7413 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3528⟩,⟨⟨(R u71 Z746 71),(R (R Z5341 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),Z6662,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2716 u84 84) u114 114),Z7712,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28028 ok28028)
