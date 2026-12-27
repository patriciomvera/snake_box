import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s21542 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 8456585227) (lf 286731) (lf 286731)) (node (lf 94569476931722) (lf 8486367059599694495788) (lf 94569476931722) (lf 94569476931722)) (node (lf 14698569923) (lf 1035947768177016922) (lf 14698569923) (lf 14698569923)) (lf 3547567)) (node (node (lf 253969) (lf 1008926169741606936) (lf 253969) (lf 253969)) (node (lf 105015777091751) (lf 1117012562409111604) (lf 105015777091751) (lf 105015777091751)) (node (lf 12913288354633530064926) (lf 1130507970409906202) (lf 12913288354633530064926) (lf 12913288354633530064926)) (lf 3440955)) (node (node (lf 48930482233367) (lf 1008892084881113116) (lf 48930482233367) (lf 48930482233367)) (node (lf 8338874188302428700867) (lf 900825483422728250) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 598057) (lf 6125012663782550487052) (lf 598057) (lf 598057)) (lf 3424633)) (node (node (lf 87046200935750735069642768) (lf 105561572507688) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 981897982089117834) (lf 8043699260418551283784) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1728691) (lf 8781505954281794551846) (lf 1728691) (lf 1728691)) (lf 918834388870463542))) (node (node (node (lf 4630618117) (lf 8456044568) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125901) (lf 1035922479141011500) (lf 130303739125901) (lf 130303739125901)) (node (lf 53332287348809) (lf 1117018059967381604) (lf 53332287348809) (lf 53332287348809)) (lf 3162391)) (node (node (lf 1187857) (lf 8456585240) (lf 1187857) (lf 1187857)) (node (lf 32439015923739) (lf 981884780365168694) (lf 32439015923739) (lf 32439015923739)) (node (lf 1153045214162190496) (lf 1130534359092019232) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3227973)) (node (node (lf 981871590655615114) (lf 1035913684658733084) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 125907840311429) (lf 119852807929914) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315742797) (lf 7453277316283856453644) (lf 7315742797) (lf 7315742797)) (lf 3441023)) (node (node (lf 11208532131) (lf 112158642372648) (lf 11208532131) (lf 11208532131)) (node (lf 112713566560397) (lf 9150593976835685220424) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577781943) (lf 1071965575314260038) (lf 16577781943) (lf 16577781943)) (lf 136347495383051))) (node (node (node (lf 581639) (lf 1026920777309929496) (lf 581639) (lf 581639)) (node (lf 4228243495) (lf 1116987274044571692) (lf 4228243495) (lf 4228243495)) (node (lf 136904298930377) (lf 1130496974353940492) (lf 136904298930377) (lf 136904298930377)) (lf 3490077)) (node (node (lf 14027202705) (lf 1008892084880834588) (lf 14027202705) (lf 14027202705)) (node (lf 69823216672815) (lf 8486403093894271664182) (lf 69823216672815) (lf 69823216672815)) (node (lf 129757741858980) (lf 1130507971483648042) (lf 129757741858980) (lf 129757741858980)) (lf 3178841)) (node (node (lf 86322065875085) (lf 112155286732840) (lf 86322065875085) (lf 86322065875085)) (node (lf 126457663250626) (lf 125351439925306) (lf 126457663250626) (lf 126457663250626)) (node (lf 69826438324327) (lf 855785094336987158) (lf 69826438324327) (lf 69826438324327)) (lf 85769020735499)) (node (node (lf 55528894341157) (lf 123152416636968) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449731143) (lf 9150611993433217990732) (lf 7449731143) (lf 7449731143)) (lf 2056411) (lf 1026932871938015239))) (node (node (node (lf 1155085) (lf 1026930672914726936) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 109958276907060) (lf 3691421747) (lf 3691421747)) (node (lf 6510321755) (lf 1130488178931875862) (lf 6510321755) (lf 6510321755)) (lf 3522861)) (node (node (lf 10182728842672787832836) (lf 85769020981276) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 106115557105825) (lf 8486484158687564480566) (lf 106115557105825) (lf 106115557105825)) (node (lf 1108016365720617126) (lf 1130514569895690302) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3457381)) (node (node (lf 4228112407) (lf 1116992771199516712) (lf 4228112407) (lf 4228112407)) (node (lf 14564270277) (lf 1026926274868330560) (lf 14564270277) (lf 14564270277)) (node (lf 1007735) (lf 828759099465662500) (lf 1007735) (lf 1007735)) (lf 981879282806915079)) (node (node (lf 15436406946) (lf 1116987273641361452) (lf 15436406946) (lf 15436406946)) (node (lf 123709085556937) (lf 125351439925334) (lf 123709085556937) (lf 123709085556937)) (lf 17249018049) (lf 1117012563684425818)))) (node (node (node (node (lf 1138821) (lf 136348771008632) (lf 1138821) (lf 1138821)) (node (lf 26941055131661) (lf 900814489246040108) (lf 26941055131661) (lf 26941055131661)) (node (lf 14497235140) (lf 119855224012890) (lf 14497235140) (lf 14497235140)) (lf 3244301)) (node (node (lf 385035) (lf 1117012562409111576) (lf 385035) (lf 385035)) (node (lf 9076653869361651925142) (lf 1035953265466703924) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288929) (lf 1130517866014703642) (lf 6510288929) (lf 6510288929)) (lf 3244351)) (node (node (lf 1261056276323049492) (lf 8265123215508996046876) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 11953940561512800755716) (lf 1035933474257109050) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 59930564976683) (lf 7453178237092054122508) (lf 59930564976683) (lf 59930564976683)) (lf 3187075)) (node (node (lf 123705863938193) (lf 1026930672914726952) (lf 123705863938193) (lf 123705863938193)) (node (lf 44535388921869) (lf 918844283602698312) (lf 44535388921869) (lf 44535388921869)) (node (lf 958517) (lf 891813893100847152) (lf 958517) (lf 958517)) (lf 109955995090955))) (node (node (node (lf 1155205) (lf 109955995041816) (lf 1155205) (lf 1155205)) (node (lf 103915460010125) (lf 8412697176895033917484) (lf 103915460010125) (lf 103915460010125)) (node (lf 48934106505241) (lf 1117019159881777254) (lf 48934106505241) (lf 48934106505241)) (lf 3326231)) (node (node (lf 3288604689) (lf 981870486713860124) (lf 3288604689) (lf 3288604689)) (node (lf 11585104749883086422042) (lf 1116992771199549494) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 7181459491) (lf 1130512369127571492) (lf 7181459491) (lf 7181459491)) (lf 3260743)) (node (node (lf 18143888236565) (lf 94561892663336) (lf 18143888236565) (lf 18143888236565)) (node (lf 47834058006599) (lf 8456421434) (lf 47834058006599) (lf 47834058006599)) (node (lf 892973) (lf 7453367388276404027404) (lf 892973) (lf 892973)) (lf 94560952975371)) (node (node (lf 11476983971) (lf 126450683002920) (lf 11476983971) (lf 11476983971)) (node (lf 936861435992506508) (lf 1117002666804592712) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 141303956299961) (lf 8781541996272953114686) (lf 141303956299961) (lf 141303956299961)) (lf 105558888153099))) (node (node (node (lf 1638532) (lf 109955995090968) (lf 1638532) (lf 1638532)) (node (lf 4362477615) (lf 109955995090996) (lf 4362477615) (lf 4362477615)) (node (lf 6241869851) (lf 1130514566540247052) (lf 6241869851) (lf 6241869851)) (lf 3244321)) (node (node (lf 1812127763) (lf 7084369465202851627036) (lf 1812127763) (lf 1812127763)) (node (lf 12886466742) (lf 8043699250522946633782) (lf 12886466742) (lf 12886466742)) (node (lf 1892455) (lf 1130517867088445482) (lf 1892455) (lf 1892455)) (lf 3473755)) (node (node (lf 846764701413228692) (lf 125351036878888) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 4899528773) (lf 126452293746746) (lf 4899528773) (lf 4899528773)) (node (lf 1958094) (lf 7969849206241004863510) (lf 1958094) (lf 1958094)) (lf 3892641799)) (node (node (lf 94569074278532) (lf 125351439925288) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040730831) (lf 112158642618444) (lf 16040730831) (lf 16040730831)) (lf 2105595) (lf 112158642372619))) (node (node (node (lf 80999653353768227677749252) (lf 109959619084312) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12282388627) (lf 1026932871938015284) (lf 12282388627) (lf 12282388627)) (node (lf 6510321693) (lf 1130496975025029142) (lf 6510321693) (lf 6510321693)) (lf 3375413)) (node (node (lf 85771907383428) (lf 8412580074508629049372) (lf 85771907383428) (lf 85771907383428)) (node (lf 9445602264933595480224) (lf 8412724203990356328502) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6913040425) (lf 1130514570432561222) (lf 6913040425) (lf 6913040425)) (lf 3457387)) (node (node (lf 10805829783) (lf 119852807700520) (lf 10805829783) (lf 10805829783)) (node (lf 50033081294923) (lf 8486484164185122619456) (lf 50033081294923) (lf 50033081294923)) (node (lf 811091) (lf 936849888569327652) (lf 811091) (lf 811091)) (lf 94566456066059)) (node (node (lf 2751782949) (lf 8412535047308448284716) (lf 2751782949) (lf 2751782949)) (node (lf 8265082710607389065360) (lf 126452293746774) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3187075) (lf 1026943867054456843)))) (node (node (node (node (lf 1204363) (lf 3489988632) (lf 1204363) (lf 1204363)) (node (lf 11068262641749675245580) (lf 9150485875051465343020) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5973401671) (lf 1026943868799320160) (lf 5973401671) (lf 5973401671)) (lf 3211535)) (node (node (lf 81605370723245044590002182) (lf 1117015860944044056) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12886417590) (lf 126450951569460) (lf 12886417590) (lf 12886417590)) (node (lf 141302345441489) (lf 1130494776672829472) (lf 141302345441489) (lf 141302345441489)) (lf 3375425)) (node (node (lf 85232590831888008332066826) (lf 9150566931048665137180) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125907840311491) (lf 918844280247222330) (lf 125907840311491) (lf 125907840311491)) (node (lf 58830516477995) (lf 7453223273088327909388) (lf 58830516477995) (lf 58830516477995)) (lf 3416479)) (node (node (lf 1008894837821505680) (lf 109959619084328) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 51132458639373) (lf 109958277021768) (lf 51132458639373) (lf 51132458639373)) (node (lf 8523800679) (lf 891817192172601406) (lf 8523800679) (lf 8523800679)) (lf 119852807700491))) (node (node (node (lf 10000375941) (lf 126450682724376) (lf 10000375941) (lf 10000375941)) (node (lf 8707709976289488437388) (lf 9150593961442522431532) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 66526963769369) (lf 138001460928574) (lf 66526963769369) (lf 66526963769369)) (lf 3162395)) (node (node (lf 10805715085) (lf 774704901707366428) (lf 10805715085) (lf 10805715085)) (node (lf 105565801250972) (lf 8265006136212335362102) (lf 105565801250972) (lf 105565801250972)) (node (lf 15504007363) (lf 1130500274633703462) (lf 15504007363) (lf 15504007363)) (lf 3375437)) (node (node (lf 51129237069837) (lf 981879282806915112) (lf 51129237069837) (lf 51129237069837)) (node (lf 98531217821735768226848774) (lf 119853881704506) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15906676941) (lf 828747003763834900) (lf 15906676941) (lf 15906676941)) (lf 9329000472)) (node (node (lf 15235113123) (lf 1008926169741606952) (lf 15235113123) (lf 15235113123)) (node (lf 1695823) (lf 1026932871938097228) (lf 1695823) (lf 1695823)) (lf 1153058410315055288) (lf 1116998270033264704))) (node (node (node (lf 106507) (lf 136347495383064) (lf 106507) (lf 106507)) (node (lf 4362477609) (lf 981890277923356724) (lf 4362477609) (lf 4362477609)) (node (lf 6107521051) (lf 1130488178797658132) (lf 6107521051) (lf 6107521051)) (lf 3309863)) (node (node (lf 14161191059) (lf 8412535038512355262492) (lf 14161191059) (lf 14161191059)) (node (lf 1581121) (lf 981884780365398070) (lf 1581121) (lf 1581121)) (node (lf 61029808136231) (lf 1130514568956166192) (lf 61029808136231) (lf 61029808136231)) (lf 3277151)) (node (node (lf 1302559) (lf 8456142888) (lf 1302559) (lf 1302559)) (node (lf 5973286981) (lf 900825484362317888) (lf 5973286981) (lf 5973286981)) (node (lf 7449747505) (lf 828753601639006240) (lf 7449747505) (lf 7449747505)) (lf 112155286634507)) (node (node (lf 125355869642884) (lf 1117019159478976552) (lf 125355869642884) (lf 125355869642884)) (node (lf 1712209) (lf 1035947767908483158) (lf 1712209) (lf 1712209)) (lf 2105533) (lf 136348770959446))) (node (node (node (lf 112711552835717) (lf 1117004865827602456) (lf 112711552835717) (lf 112711552835717)) (node (lf 1387172460461588500) (lf 123151745466420) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 8523620443) (lf 1130514567211335702) (lf 8523620443) (lf 8523620443)) (lf 3506485)) (node (node (lf 84023517546408279781031942) (lf 7527172387765978988572) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 5033746499) (lf 1026920777712959542) (lf 5033746499) (lf 5033746499)) (node (lf 8121016361) (lf 1130522267282505802) (lf 8121016361) (lf 8121016361)) (lf 3285391)) (node (node (lf 12819095703) (lf 136347495383080) (lf 12819095703) (lf 12819095703)) (node (lf 99740291179273090748661770) (lf 9150593972437638709312) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023651) (lf 855785095410728998) (lf 2023651) (lf 2023651)) (lf 119852807651339)) (node (node (lf 58826892337187) (lf 1008900880973905964) (lf 58826892337187) (lf 58826892337187)) (node (lf 1728595) (lf 8412724223781565628506) (lf 1728595) (lf 1728595)) (lf 3260675) (lf 125351439925259)))) (node (node (node (node (lf 873787397950750852) (lf 123151745089560) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 11068532859376786243596) (lf 9150503889449974857772) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7986667591) (lf 123153758896224) (lf 7986667591) (lf 7986667591)) (lf 3178773)) (node (node (lf 1302667) (lf 125352782102552) (lf 1302667) (lf 1302667)) (node (lf 16644571321) (lf 8456585268) (lf 16644571321) (lf 16644571321)) (node (lf 140752589619408) (lf 1130512368859136032) (lf 140752589619408) (lf 140752589619408)) (lf 3522881)) (node (node (lf 120407194837147) (lf 1026906484061798428) (lf 120407194837147) (lf 120407194837147)) (node (lf 15369576645) (lf 1117002666804314170) (lf 15369576645) (lf 15369576645)) (node (lf 109412288167125515646877738) (lf 7305676342096147333132) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3539325)) (node (node (lf 1335331) (lf 1026932871938015272) (lf 1335331) (lf 1335331)) (node (lf 100344827939107644646129676) (lf 9150566955237920948296) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7986798647) (lf 891820490707484740) (lf 7986798647) (lf 7986798647)) (lf 125351036928011))) (node (node (node (lf 13221666949) (lf 100059450884120) (lf 13221666949) (lf 13221666949)) (node (lf 7449485359) (lf 1026915281496997932) (lf 7449485359) (lf 7449485359)) (node (lf 12691900407449987383320) (lf 1130488178260787212) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3293467)) (node (node (lf 1450129) (lf 8043555121041219354652) (lf 1450129) (lf 1450129)) (node (lf 69823350956087) (lf 7527172402059630149686) (lf 69823350956087) (lf 69823350956087)) (node (lf 107598678076771388835266596) (lf 1130514568285077542) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3211601)) (node (node (lf 10478164982626875817996) (lf 1116987273641295912) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 113263121064130) (lf 1035951066443415610) (lf 113263121064130) (lf 113263121064130)) (node (lf 1957999) (lf 936849887495585812) (lf 1957999) (lf 1957999)) (lf 85765799510027)) (node (node (lf 55528894275619) (lf 1117012562409111592) (lf 55528894275619) (lf 55528894275619)) (node (lf 5302214727) (lf 8412724216084984234060) (lf 5302214727) (lf 5302214727)) (lf 1040507) (lf 981894675969933323))) (node (node (node (lf 1155211) (lf 1116998268757737496) (lf 1155211) (lf 1155211)) (node (lf 105564995944592) (lf 918844280247222324) (lf 105564995944592) (lf 105564995944592)) (node (lf 137453652033738) (lf 1130496974890811412) (lf 137453652033738) (lf 137453652033738)) (lf 3375405)) (node (node (lf 7748434236364146507923) (lf 864776894657544220) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 175926222913568) (lf 1116992771199778870) (lf 175926222913568) (lf 175926222913568)) (node (lf 1108016365720846534) (lf 138002266783818) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3490145)) (node (node (lf 270367) (lf 981884780365135912) (lf 270367) (lf 270367)) (node (lf 119311039013063) (lf 900825487046672448) (lf 119311039013063) (lf 119311039013063)) (node (lf 974965) (lf 7305766425083811184672) (lf 974965) (lf 974965)) (lf 94561892663303)) (node (node (lf 88859811084653856798556166) (lf 136347898544168) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6510223433) (lf 1035951066443415638) (lf 6510223433) (lf 6510223433)) (lf 8523800639) (lf 1026940568519524359))) (node (node (node (lf 7527046280383705464964) (lf 126450683002904) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 65425170161703) (lf 8456421428) (lf 65425170161703) (lf 65425170161703)) (node (lf 8523571279) (lf 1130494776270176282) (lf 8523571279) (lf 8523571279)) (lf 3424567)) (node (node (lf 12215107735) (lf 8265060165114212745244) (lf 12215107735) (lf 12215107735)) (node (lf 15235326147) (lf 1035927978309894198) (lf 15235326147) (lf 15235326147)) (node (lf 8120999977) (lf 1130534362850115672) (lf 8120999977) (lf 8120999977)) (lf 3391859)) (node (node (lf 53328528777241) (lf 981890277923356712) (lf 53328528777241) (lf 53328528777241)) (node (lf 8043708269824413548682) (lf 1035933475868033088) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056403) (lf 936849888703545382) (lf 2056403) (lf 2056403)) (lf 136347495333899)) (node (node (lf 90067113590792198824411146) (lf 864785692227010604) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107586579) (lf 1008926171754922074) (lf 6107586579) (lf 6107586579)) (lf 3326211) (lf 1117019160754192486))))) (node (node (node (node (node (lf 548883) (lf 9329164394) (lf 548883) (lf 548883)) (node (lf 11476942986) (lf 9150449846254446313516) (lf 11476942986) (lf 11476942986)) (node (lf 14698569875) (lf 9150621008329054142554) (lf 14698569875) (lf 14698569875)) (lf 3383707)) (node (node (lf 385041) (lf 1026940568519524376) (lf 385041) (lf 385041)) (node (lf 105015777091735) (lf 1026943867054456884) (lf 105015777091735) (lf 105015777091735)) (node (lf 1843297) (lf 1130511268944838682) (lf 1843297) (lf 1843297)) (lf 3473723)) (node (node (lf 48930482233365) (lf 1026906483659030556) (lf 48930482233365) (lf 48930482233365)) (node (lf 1613893) (lf 105558888153146) (lf 1613893) (lf 1613893)) (node (lf 8120770601) (lf 6272586616372495335436) (lf 8120770601) (lf 8120770601)) (lf 3449251)) (node (node (lf 87046201075363972919820304) (lf 109956934729768) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1679437) (lf 8265060189303468556360) (lf 1679437) (lf 1679437)) (node (lf 1126035161941164210) (lf 828759099868315690) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 981884783653765174))) (node (node (node (lf 2483200005) (lf 900814488306286616) (lf 2483200005) (lf 2483200005)) (node (lf 97318390243469) (lf 1116987273641639980) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526963769431) (lf 125352782151780) (lf 66526963769431) (lf 66526963769431)) (lf 3211543)) (node (node (lf 2214731789) (lf 136347898544152) (lf 2214731789) (lf 2214731789)) (node (lf 11585104751532957909034) (lf 1008906378532044854) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7181475939) (lf 1130496975964553252) (lf 7181475939) (lf 7181475939)) (lf 3162439)) (node (node (lf 981870491076804746) (lf 1116978477548781596) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 15369543813) (lf 125351037157434) (lf 15369543813) (lf 15369543813)) (node (lf 7315742765) (lf 855785093665898508) (lf 7315742765) (lf 7315742765)) (lf 3473791)) (node (node (lf 11476967587) (lf 119852807929896) (lf 11476967587) (lf 11476967587)) (node (lf 114912724033677) (lf 9150611991234194735176) (lf 114912724033677) (lf 114912724033677)) (node (lf 2039929) (lf 972891881070067792) (lf 2039929) (lf 2039929)) (lf 136348770959418))) (node (node (node (lf 1179780) (lf 100062672109592) (lf 1179780) (lf 1179780)) (node (lf 7449600047) (lf 900819985864507444) (lf 7449600047) (lf 7449600047)) (node (lf 136354476007624) (lf 792710508083281932) (lf 136354476007624) (lf 136354476007624)) (lf 3522845)) (node (node (lf 1204243) (lf 1026906483658752028) (lf 1204243) (lf 1204243)) (node (lf 96111964126363120197550110) (lf 900819988146356278) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 125909249589412) (lf 1130511270018580522) (lf 125909249589412) (lf 125909249589412)) (lf 3227993)) (node (node (lf 103914386186389) (lf 5771788328) (lf 103914386186389) (lf 103914386186389)) (node (lf 1646665) (lf 1117018059967332410) (lf 1646665) (lf 1646665)) (node (lf 110621361574202983892762670) (lf 936849887629803542) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 85770362912779)) (node (node (lf 55528894275589) (lf 1117015860944044072) (lf 55528894275589) (lf 55528894275589)) (node (lf 909391) (lf 1035940071595622476) (lf 909391) (lf 909391)) (lf 1007709) (lf 1026932871938015243))) (node (node (node (lf 42333143965709) (lf 1035937872303685656) (lf 42333143965709) (lf 42333143965709)) (node (lf 3959857203) (lf 1117002666804314164) (lf 3959857203) (lf 3959857203)) (node (lf 6241869901) (lf 1130491477466808342) (lf 6241869901) (lf 6241869901)) (lf 3178801)) (node (node (lf 10182836931262867980292) (lf 1116978477548388380) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106115288670369) (lf 981884781439172662) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076870067985174806694) (lf 1130517868430622782) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539301)) (node (node (lf 253975) (lf 100064014286888) (lf 253975) (lf 253975)) (node (lf 14564335817) (lf 1116998268757917760) (lf 14564335817) (lf 14564335817)) (node (lf 974947) (lf 7969786163542802956324) (lf 974947) (lf 974947)) (lf 981879282806915083)) (node (node (lf 126456052375714) (lf 94566456131628) (lf 126456052375714) (lf 126456052375714)) (node (lf 114912724066449) (lf 1117018059967332438) (lf 114912724066449) (lf 114912724066449)) (lf 17248821441) (lf 119855223881739)))) (node (node (node (node (lf 1204357) (lf 1026906483658555416) (lf 1204357) (lf 1204357)) (node (lf 24741897609229) (lf 8043681230626878980140) (lf 24741897609229) (lf 24741897609229)) (node (lf 14497235092) (lf 1117012562812010586) (lf 14497235092) (lf 14497235092)) (lf 3293453)) (node (node (lf 385031) (lf 119855223881752) (lf 385031) (lf 385031)) (node (lf 9076626847213796245654) (lf 125351439925300) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510223393) (lf 1130522264061280282) (lf 6510223393) (lf 6510223393)) (lf 3277119)) (node (node (lf 1269787) (lf 8412697168098940895260) (lf 1269787) (lf 1269787)) (node (lf 112713432342723) (lf 105560230330426) (lf 112713432342723) (lf 112713432342723)) (node (lf 61030076801099) (lf 8781343810401557757964) (lf 61030076801099) (lf 61030076801099)) (lf 3219847)) (node (node (lf 123708011454621) (lf 1035937872303685672) (lf 123708011454621) (lf 123708011454621)) (node (lf 42336231399437) (lf 1008916274136924232) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523817079) (lf 936849889374634032) (lf 8523817079) (lf 8523817079)) (lf 112155286781963))) (node (node (node (lf 1220741) (lf 5771788312) (lf 1220741) (lf 1220741)) (node (lf 8707709976289488486564) (lf 981879283881033772) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 66526426882073) (lf 136347898544234) (lf 66526426882073) (lf 66526426882073)) (lf 3408153)) (node (node (lf 5436088337) (lf 1026906483658653724) (lf 5436088337) (lf 5436088337)) (node (lf 12953559213) (lf 100064014319670) (lf 12953559213) (lf 12953559213)) (node (lf 15504023779) (lf 1130514568150859812) (lf 15504023779) (lf 15504023779)) (lf 3342663)) (node (node (lf 18143888236557) (lf 864785690750451752) (lf 18143888236557) (lf 18143888236557)) (node (lf 56630687899719) (lf 1008926169741606970) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315693645) (lf 7453376395475658784780) (lf 7315693645) (lf 7315693645)) (lf 119852807421963)) (node (node (lf 12013854883) (lf 7114244136) (lf 12013854883) (lf 12013854883)) (node (lf 1062963875027697804) (lf 109959619362888) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 141303956054201) (lf 981890277923356683))) (node (node (node (lf 1638544) (lf 119852807700504) (lf 1638544) (lf 1638544)) (node (lf 35737416605737) (lf 123151745237044) (lf 35737416605737) (lf 35737416605737)) (node (lf 51133398212635) (lf 936825696159399948) (lf 51133398212635) (lf 51133398212635)) (lf 3277089)) (node (node (lf 10134659219) (lf 7379517370382741323804) (lf 10134659219) (lf 10134659219)) (node (lf 12886466718) (lf 8265060179407863906358) (lf 12886466718) (lf 12886466718)) (node (lf 7449927751) (lf 1130522265135022122) (lf 7449927751) (lf 7449927751)) (lf 3490139)) (node (node (lf 846764701413228684) (lf 126450682724392) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 48933703852103) (lf 136347495776314) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040902862) (lf 828750302701420570) (lf 16040902862) (lf 16040902862)) (lf 3892641803)) (node (node (lf 125355869642914) (lf 1117018059967332392) (lf 125355869642914) (lf 125355869642914)) (node (lf 13893198023) (lf 1117004866230616140) (lf 13893198023) (lf 13893198023)) (lf 2056429) (lf 123151745466379))) (node (node (node (lf 81000833945388945089052676) (lf 981896874993221656) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1387172460461703204) (lf 1117004865827602484) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6241755165) (lf 138001058545686) (lf 6241755165) (lf 6241755165)) (lf 3391797)) (node (node (lf 47832447000599) (lf 8486367050803601473564) (lf 47832447000599) (lf 47832447000599)) (node (lf 1597507) (lf 8486511180285328752694) (lf 1597507) (lf 1597507)) (node (lf 991335) (lf 1130517868967493702) (lf 991335) (lf 991335)) (lf 3506539)) (node (node (lf 12819112095) (lf 123151745237032) (lf 12819112095) (lf 12819112095)) (node (lf 58829979623499) (lf 9150566950839874437184) (lf 58829979623499) (lf 58829979623499)) (node (lf 811059) (lf 1071957877390688292) (lf 811059) (lf 811059)) (lf 3892740107)) (node (node (lf 3288670247) (lf 900814488306401324) (lf 3288670247) (lf 3288670247)) (node (lf 941365585509941392) (lf 136347495776342) (lf 941365585509941392) (lf 941365585509941392)) (lf 3195139) (lf 123152416636939)))) (node (node (node (node (lf 1335443) (lf 100059182333976) (lf 1335443) (lf 1335443)) (node (lf 11068532859376786292772) (lf 900814491930394668) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5973401623) (lf 9150621011627589025888) (lf 5973401623) (lf 5973401623)) (lf 3244303)) (node (node (lf 1187979) (lf 123153758814232) (lf 1187979) (lf 1187979)) (node (lf 136352328261814) (lf 1117019159478976564) (lf 136352328261814) (lf 136352328261814)) (node (lf 123709622460577) (lf 1130496975696117792) (lf 123709622460577) (lf 123709622460577)) (lf 3408193)) (node (node (lf 85232590957989897477251082) (lf 8412724189696705167388) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15369543875) (lf 109956934729786) (lf 15369543875) (lf 15369543875)) (node (lf 109412288176133265261609034) (lf 828753600296828940) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3441021)) (node (node (lf 1008911880453079196) (lf 112155958018088) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 100344827939109294114947140) (lf 1117002666804428872) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523800663) (lf 936853188446388286) (lf 8523800663) (lf 8523800663)) (lf 119856096297018))) (node (node (node (lf 11074117765) (lf 7113965592) (lf 11074117765) (lf 11074117765)) (node (lf 3288719403) (lf 1008900882987483180) (lf 3288719403) (lf 3288719403)) (node (lf 66526426767385) (lf 138002266234954) (lf 66526426767385) (lf 66526426767385)) (lf 3195163)) (node (node (lf 11879456909) (lf 7379472334386467536924) (lf 11879456909) (lf 11879456909)) (node (lf 1564735) (lf 8486367065097252634678) (lf 1564735) (lf 1564735)) (node (lf 15504007331) (lf 138001058676774) (lf 15504007331) (lf 15504007331)) (lf 3457357)) (node (node (lf 18143888187405) (lf 1008900880973791272) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217821735768159698950) (lf 1117012562409111610) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676909) (lf 828750302298767380) (lf 15906676909) (lf 15906676909)) (lf 136347495104519)) (node (node (lf 8338730055520019054755) (lf 1026940568519524392) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436465227) (lf 1117004865827684428) (lf 5436465227) (lf 5436465227)) (lf 136905708208312) (lf 105561572507659))) (node (node (node (lf 221195) (lf 8456192024) (lf 221195) (lf 221195)) (node (lf 4362477585) (lf 105560230330420) (lf 4362477585) (lf 4362477585)) (node (lf 50033349713947) (lf 1130491477332590612) (lf 50033349713947) (lf 50033349713947)) (lf 3195179)) (node (node (lf 10403111059) (lf 8486322014807327686684) (lf 10403111059) (lf 10403111059)) (node (lf 35738356162593) (lf 1026920777310191670) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143526567) (lf 1130517867491098672) (lf 131407143526567) (lf 131407143526567)) (lf 3318163)) (node (node (lf 2214846491) (lf 900819985864507432) (lf 2214846491) (lf 2214846491)) (node (lf 5973352521) (lf 8265042170506912530496) (lf 5973352521) (lf 5973352521)) (node (lf 893009) (lf 855785095008075808) (lf 893009) (lf 893009)) (lf 123151745089547)) (node (node (lf 1368103) (lf 126452293746728) (lf 1368103) (lf 1368103)) (node (lf 53331750395977) (lf 1117012562409111638) (lf 53331750395977) (lf 53331750395977)) (lf 1941693) (lf 8456421387))) (node (node (node (lf 112711552966797) (lf 119852807929880) (lf 112711552966797) (lf 112711552966797)) (node (lf 1499191) (lf 125351037157428) (lf 1499191) (lf 1499191)) (node (lf 6510272591) (lf 1130534358420930582) (lf 6510272591) (lf 6510272591)) (lf 3522869)) (node (node (lf 100066162565266) (lf 8043681221830785957916) (lf 100066162565266) (lf 100066162565266)) (node (lf 13356277955) (lf 9150611981338590085174) (lf 13356277955) (lf 13356277955)) (node (lf 991333) (lf 1130534361910591562) (lf 991333) (lf 991333)) (lf 3457393)) (node (node (lf 1318945) (lf 8456192040) (lf 1318945) (lf 1318945)) (node (lf 120410416455883) (lf 1008911878103760960) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023635) (lf 882806693175001126) (lf 2023635) (lf 2023635)) (lf 125351036878859)) (node (node (lf 58827831877675) (lf 1116987273641410604) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107619411) (lf 8486511200076538052698) (lf 6107619411) (lf 6107619411)) (lf 3285391) (lf 1117018061242564708)))) (node (node (node (node (lf 1089541) (lf 125351036780568) (lf 1089541) (lf 1089541)) (node (lf 97318390292645) (lf 981879282807259180) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839052823) (lf 1117015861346893920) (lf 5839052823) (lf 5839052823)) (lf 3195157)) (node (node (lf 1695883) (lf 1117019159478976536) (lf 1695883) (lf 1695883)) (node (lf 34638576115755) (lf 136347898544180) (lf 34638576115755) (lf 34638576115755)) (node (lf 123709555343520) (lf 1130514567882424352) (lf 123709555343520) (lf 123709555343520)) (lf 3547567)) (node (node (lf 120407060603027) (lf 9150611967044938924060) (lf 120407060603027) (lf 120407060603027)) (node (lf 13490495621) (lf 109959619084346) (lf 13490495621) (lf 13490495621)) (node (lf 1941613) (lf 7453250294686092181516) (lf 1941613) (lf 1941613)) (lf 3359103)) (node (node (lf 2617548835) (lf 1035940071326973992) (lf 2617548835) (lf 2617548835)) (node (lf 100344827939109294114897932) (lf 981894678385999944) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7986667575) (lf 936856486981271620) (lf 7986667575) (lf 7986667575)) (lf 126450682773515))) (node (node (node (lf 13221798021) (lf 864791188308672536) (lf 13221798021) (lf 13221798021)) (node (lf 3154468903) (lf 9150620983040286703660) (lf 3154468903) (lf 3154468903)) (node (lf 15101272265) (lf 1130491476795719692) (lf 15101272265) (lf 15101272265)) (lf 3375389)) (node (node (lf 1712273) (lf 9150359765465805717532) (lf 1712273) (lf 1712273)) (node (lf 34638576148527) (lf 900819986804178998) (lf 34638576148527) (lf 34638576148527)) (node (lf 125909316706469) (lf 1130517866820010022) (lf 125909316706469) (lf 125909316706469)) (lf 3244369)) (node (node (lf 10478164980977407000588) (lf 94566456066088) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1035941177416278210) (lf 123152416636986) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 7449960551) (lf 828753600967917590) (lf 7449960551) (lf 7449960551)) (lf 864776894657298443)) (node (node (lf 29140078370853) (lf 119855223881768) (lf 29140078370853) (lf 29140078370853)) (node (lf 647243) (lf 9150593979034708475980) (lf 647243) (lf 647243)) (lf 1007723) (lf 109958276907019))) (node (node (node (lf 1269899) (lf 105561572507672) (lf 1269899) (lf 1269899)) (node (lf 12886352044) (lf 109956934729780) (lf 12886352044) (lf 12886352044)) (node (lf 137453652033690) (lf 1130507970007253012) (lf 137453652033690) (lf 137453652033690)) (lf 3391789)) (node (node (lf 1220629) (lf 900805692213379100) (lf 1220629) (lf 1220629)) (node (lf 106115691389105) (lf 100064014549046) (lf 106115691389105) (lf 106115691389105)) (node (lf 1108016365720846502) (lf 138004682702958) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3514795)) (node (node (lf 2080595991) (lf 1008906378532012072) (lf 2080595991) (lf 2080595991)) (node (lf 14027399367) (lf 8265060184905422045248) (lf 14027399367) (lf 14027399367)) (node (lf 958563) (lf 7969930276531855818784) (lf 958563) (lf 958563)) (lf 94561892663307)) (node (node (lf 88859811120685952352403462) (lf 900814488306352172) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 101553310987325458780586000) (lf 1117015860944044118) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 8523735103) (lf 1026940568519524363))) (node (node (node (lf 7527046286980775231620) (lf 7114244120) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11437512784544503578662) (lf 1008926169741606964) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8523538463) (lf 1130496975293464602) (lf 8523538463) (lf 8523538463)) (lf 3522871)) (node (node (lf 100066162565266) (lf 8412634117704157593628) (lf 100066162565266) (lf 100066162565266)) (node (lf 13624729795) (lf 1116992771199942710) (lf 13624729795) (lf 13624729795)) (node (lf 6778593321) (lf 828743704692031500) (lf 6778593321) (lf 6778593321)) (lf 3252619)) (node (node (lf 53330676293661) (lf 1008911876090232872) (lf 53330676293661) (lf 53330676293661)) (node (lf 927853687049044106) (lf 1116998268758081600) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056371) (lf 972878685722574886) (lf 2056371) (lf 2056371)) (lf 136348770959412)) (node (node (lf 90068884478223274941366282) (lf 8043645201829859950636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1794259) (lf 1026940568922259546) (lf 1794259) (lf 1794259)) (lf 3449251) (lf 126452293746699))))) (node (node (node (node (node (lf 548899) (lf 136347898544135) (lf 548899) (lf 548899)) (node (lf 1417261) (lf 864785694911365164) (lf 1417261) (lf 1417261)) (node (lf 14564352197) (lf 1035947769519194202) (lf 14564352197) (lf 14564352197)) (lf 3178765)) (node (node (lf 647185) (lf 1035947767908483096) (lf 647185) (lf 647185)) (node (lf 101717107859607) (lf 123152416636980) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321745) (lf 1130512368456482842) (lf 6510321745) (lf 6510321745)) (lf 3506491)) (node (node (lf 10330573015638421454868) (lf 1116978477548617756) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 55530505183301) (lf 981890277923356730) (lf 55530505183301) (lf 55530505183301)) (node (lf 61030211084363) (lf 828747003226963980) (lf 61030211084363) (lf 61030211084363)) (lf 3506553)) (node (node (lf 123705863954589) (lf 981894675969933352) (lf 123705863954589) (lf 123705863954589)) (node (lf 44535388921925) (lf 918844282260521032) (lf 44535388921925) (lf 44535388921925)) (node (lf 991349) (lf 855785095679164458) (lf 991349) (lf 991349)) (lf 100064887128118))) (node (node (node (lf 4630683653) (lf 981879282806915096) (lf 4630683653) (lf 4630683653)) (node (lf 130304007577765) (lf 94566456410156) (lf 130304007577765) (lf 130304007577765)) (node (lf 53332287348761) (lf 1117018060370149476) (lf 53332287348761) (lf 53332287348761)) (lf 3227927)) (node (node (lf 3288473613) (lf 900805692213231644) (lf 3288473613) (lf 3288473613)) (node (lf 11585104751532957909018) (lf 1035927976698921014) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7181492323) (lf 1130500274499485732) (lf 7181492323) (lf 7181492323)) (lf 3211591)) (node (node (lf 981871590588432522) (lf 85770363551772) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1630279) (lf 7114244154) (lf 1630279) (lf 1630279)) (node (lf 893029) (lf 936849886958714892) (lf 893029) (lf 893029)) (lf 3539327)) (node (node (lf 12013838499) (lf 123151745466408) (lf 12013838499) (lf 12013838499)) (node (lf 130306155323533) (lf 1026930674659786824) (lf 130306155323533) (lf 130306155323533)) (node (lf 1693419988264583256) (lf 1071975470918910040) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 8456192011))) (node (node (node (lf 13422952580) (lf 100064014286872) (lf 13422952580) (lf 13422952580)) (node (lf 1450033) (lf 100062672109620) (lf 1450033) (lf 1450033)) (node (lf 1794139) (lf 1130500272888872972) (lf 1794139) (lf 1794139)) (lf 3178785)) (node (node (lf 1543675923) (lf 1116978477548339228) (lf 1543675923) (lf 1543675923)) (node (lf 96114251522628260181950494) (lf 9150485880549023481910) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1062975421309026468) (lf 1130512369530224682) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3342681)) (node (node (lf 88521223348365) (lf 119852807651368) (lf 88521223348365) (lf 88521223348365)) (node (lf 44535120453701) (lf 126450951569466) (lf 44535120453701) (lf 44535120453701)) (node (lf 1958118) (lf 972878684648833046) (lf 1958118) (lf 1958118)) (lf 94560953106443)) (node (node (lf 125905692565667) (lf 123153758814248) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027448523) (lf 9150621000632472748108) (lf 14027448523) (lf 14027448523)) (lf 893021) (lf 112157300195339))) (node (node (node (lf 42333143932933) (lf 109958276907032) (lf 42333143932933) (lf 42333143932933)) (node (lf 3959873587) (lf 109959619084340) (lf 3959873587) (lf 3959873587)) (node (lf 6241869853) (lf 1130493676490096662) (lf 6241869853) (lf 6241869853)) (lf 3211569)) (node (node (lf 10537312403) (lf 85770363158556) (lf 10537312403) (lf 10537312403)) (node (lf 141300197630113) (lf 9150566945342316298294) (lf 141300197630113) (lf 141300197630113)) (node (lf 843877) (lf 1130534361105285182) (lf 843877) (lf 843877)) (lf 3359083)) (node (node (lf 516127) (lf 109955995090984) (lf 516127) (lf 516127)) (node (lf 972891882211819716) (lf 8265123235300205346880) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 974899) (lf 855785095276511268) (lf 974899) (lf 974899)) (lf 981879286095626284)) (node (node (lf 15436529831) (lf 7379517379178834346028) (lf 15436529831) (lf 15436529831)) (node (lf 123709085524113) (lf 125352782102614) (lf 123709085524113) (lf 123709085524113)) (lf 141303889002688) (lf 119856096591962)))) (node (node (node (node (lf 1335429) (lf 1116978477548142616) (lf 1335429) (lf 1335429)) (node (lf 59926403964965) (lf 8265042159511796252716) (lf 59926403964965) (lf 59926403964965)) (node (lf 14094467220) (lf 1026943867457142880) (lf 14094467220) (lf 14094467220)) (lf 3326221)) (node (node (lf 385055) (lf 1026943867054456856) (lf 385055) (lf 385055)) (node (lf 9076653868811560468630) (lf 1117018059967332404) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287299617) (lf 1130534358689366042) (lf 53332287299617) (lf 53332287299617)) (lf 3309887)) (node (node (lf 50031738724379) (lf 8486484144393913319452) (lf 50031738724379) (lf 50031738724379)) (node (lf 13490495683) (lf 1116998268757737530) (lf 13490495683) (lf 13490495683)) (node (lf 61030076801067) (lf 828750301761896460) (lf 61030076801067) (lf 61030076801067)) (lf 3375485)) (node (node (lf 123708011454609) (lf 109958276907048) (lf 123708011454609) (lf 123708011454609)) (node (lf 44535388872717) (lf 1026930672914841672) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147479) (lf 972878686393663536) (lf 8121147479) (lf 8121147479)) (lf 112159514787898))) (node (node (node (lf 1351813) (lf 123151745187864) (lf 1351813) (lf 1351813)) (node (lf 8707709976289488486540) (lf 9150566939844758159404) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 66526963769417) (lf 137999045009434) (lf 66526963769417) (lf 66526963769417)) (lf 3424537)) (node (node (lf 5436219409) (lf 1035913683047612444) (lf 5436219409) (lf 5436219409)) (node (lf 12953559197) (lf 7379562420672666271798) (lf 12953559197) (lf 12953559197)) (node (lf 15369789635) (lf 1130534359360454692) (lf 15369789635) (lf 15369789635)) (lf 3195211)) (node (node (lf 51129505521691) (lf 918828887084204072) (lf 51129505521691) (lf 51129505521691)) (node (lf 98530627489893313900199942) (lf 1026940568519524410) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315693613) (lf 7969903243938975268876) (lf 7315693613) (lf 7315693613)) (lf 7113736199)) (node (node (lf 15235080355) (lf 136347495612456) (lf 15235080355) (lf 15235080355)) (node (lf 1062962225558880396) (lf 1117002667207360584) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 140754200477912) (lf 1008911876090232843))) (node (node (node (lf 13422952580) (lf 125351036928024) (lf 13422952580) (lf 13422952580)) (node (lf 3288703017) (lf 136347495383092) (lf 3288703017) (lf 3288703017)) (node (lf 6107586635) (lf 1130534357749841932) (lf 6107586635) (lf 6107586635)) (lf 3211559)) (node (node (lf 10403094675) (lf 7527091322972686172188) (lf 10403094675) (lf 10403094675)) (node (lf 105565935550622) (lf 8412634131997808754742) (lf 105565935550622) (lf 105565935550622)) (node (lf 7449927719) (lf 1130534359763107882) (lf 7449927719) (lf 7449927719)) (lf 3178845)) (node (node (lf 846763051944411276) (lf 7113965608) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5973286983) (lf 8456585274) (lf 5973286983) (lf 5973286983)) (node (lf 16040902862) (lf 828753601236353050) (lf 16040902862) (lf 16040902862)) (lf 9328607272)) (node (node (lf 1026915284114751620) (lf 125352782102568) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040714443) (lf 1008926169741606998) (lf 16040714443) (lf 16040714443)) (lf 2056381) (lf 125351037157387))) (node (node (node (lf 81000834017446539126980612) (lf 1026932871938015256) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1387172460461703188) (lf 112158642372660) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12839366271999406604316) (lf 1130507970141470742) (lf 12839366271999406604316) (lf 12839366271999406604316)) (lf 3424565)) (node (node (lf 84022336846697872777953286) (lf 9150449837458353291292) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4765294659) (lf 9150593966940080570422) (lf 4765294659) (lf 4765294659)) (node (lf 843849) (lf 1130534361642156102) (lf 843849) (lf 843849)) (lf 3539307)) (node (node (lf 10671579287) (lf 125351036928040) (lf 10671579287) (lf 10671579287)) (node (lf 58829979607107) (lf 981890280339488832) (lf 58829979607107) (lf 58829979607107)) (node (lf 111830139851395718072385586) (lf 828755801064947750) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 105557411659787)) (node (node (lf 3288670245) (lf 918828887084318764) (lf 3288670245) (lf 3288670245)) (node (lf 1008921229322158224) (lf 8456585302) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3219847) (lf 123153758814219)))) (node (node (node (node (lf 1597587) (lf 109955994943512) (lf 1597587) (lf 1597587)) (node (lf 11068532859376786292748) (lf 8043699245025388494892) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 48934106488855) (lf 1035951068054077536) (lf 48934106488855) (lf 48934106488855)) (lf 3260687)) (node (node (lf 1302673) (lf 125351439925272) (lf 1302673) (lf 1302673)) (node (lf 16644513974) (lf 126452293746740) (lf 16644513974) (lf 16644513974)) (node (lf 141302345441441) (lf 1130500274231050272) (lf 141302345441441) (lf 141302345441441)) (lf 3440961)) (node (node (lf 85232590957989897410068490) (lf 9150593952646429409308) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13758963909) (lf 1008916274136809530) (lf 13758963909) (lf 13758963909)) (node (lf 109412288176133265261609002) (lf 7453232280287582666764) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3473789)) (node (node (lf 1008911880453079184) (lf 981896874993221672) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 100344237589254090412032012) (lf 109959619199048) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8523800631) (lf 972881985465417790) (lf 8523800631) (lf 8523800631)) (lf 123151745236999))) (node (node (node (lf 13221601413) (lf 136347495333912) (lf 13221601413) (lf 13221601413)) (node (lf 3288719399) (lf 1026915280154820652) (lf 3288719399) (lf 3288719399)) (node (lf 12691792317210438467608) (lf 1130484879725854732) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3244315)) (node (node (lf 14026940557) (lf 7527046286976412385308) (lf 14026940557) (lf 14026940557)) (node (lf 35738356244535) (lf 864791191127326774) (lf 35738356244535) (lf 35738356244535)) (node (lf 1876069) (lf 1130507971215212582) (lf 1876069) (lf 1876069)) (lf 3490125)) (node (node (lf 10477894764999764770828) (lf 1026915279751708712) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 127007083520195) (lf 119855223881786) (lf 127007083520195) (lf 127007083520195)) (node (lf 15906480301) (lf 828753600833699860) (lf 15906480301) (lf 15906480301)) (lf 136348770959384)) (node (node (lf 1351717) (lf 1035947767908483112) (lf 1351717) (lf 1351717)) (node (lf 5436465223) (lf 9150566957436944203852) (lf 5436465223) (lf 5436465223)) (lf 140754200232120) (lf 109956934729735))) (node (node (node (lf 352267) (lf 900825483422728216) (lf 352267) (lf 352267)) (node (lf 91880723694654925561987088) (lf 1116998268757737524) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 104576584816600607743361050) (lf 1130493676355878932) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3260715)) (node (node (lf 12013723795) (lf 819740901202378780) (lf 12013723795) (lf 12013723795)) (node (lf 175926223028272) (lf 1035927976699150390) (lf 175926223028272) (lf 175926223028272)) (node (lf 127008828350631) (lf 1130534360165761072) (lf 127008828350631) (lf 127008828350631)) (lf 3342687)) (node (node (lf 2214846487) (lf 918834384642424872) (lf 2214846487) (lf 2214846487)) (node (lf 119310502125765) (lf 900825485704495168) (lf 119310502125765) (lf 119310502125765)) (node (lf 663601) (lf 936849888300892192) (lf 663601) (lf 663601)) (lf 8456044555)) (node (node (lf 56628540153895) (lf 136347495776296) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436448841) (lf 119855223881814) (lf 5436448841) (lf 5436448841)) (lf 140754267504828) (lf 1008926169741606923))) (node (node (node (lf 6346382602072256233604) (lf 123151745466392) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 34638307680295) (lf 7114244148) (lf 34638307680295) (lf 34638307680295)) (node (lf 8523620439) (lf 1130491477735243802) (lf 8523620439) (lf 8523620439)) (lf 3359031)) (node (node (lf 10604437650) (lf 8265042150715703230492) (lf 10604437650) (lf 10604437650)) (node (lf 13624713411) (lf 1026920779055136822) (lf 13624713411) (lf 13624713411)) (node (lf 827465) (lf 1130522267685158992) (lf 827465) (lf 827465)) (lf 3482023)) (node (node (lf 35736342749209) (lf 900825483422728232) (lf 35736342749209) (lf 35736342749209)) (node (lf 120410282221763) (lf 9150611986836148224064) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023603) (lf 891813892429758502) (lf 2023603) (lf 2023603)) (lf 126450682724363)) (node (node (lf 58827831894059) (lf 94566456180780) (lf 58827831894059) (lf 58827831894059)) (node (lf 5839151171) (lf 1008926170412744794) (lf 5839151171) (lf 5839151171)) (lf 3293443) (lf 125352782102539)))) (node (node (node (node (lf 1409392645) (lf 126450682626072) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292621) (lf 1008900880974135340) (lf 97318390292621) (lf 97318390292621)) (node (lf 103367511405016791359471638) (lf 9150621013826612281444) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3227925)) (node (node (lf 1695903) (lf 126452293746712) (lf 1695903) (lf 1695903)) (node (lf 34638576115739) (lf 900819985864540214) (lf 34638576115739) (lf 34638576115739)) (node (lf 140752589619360) (lf 1130517866417356832) (lf 140752589619360) (lf 140752589619360)) (lf 3178821)) (node (node (lf 711654513434574986) (lf 1035913683316555804) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15369609413) (lf 981896874993221690) (lf 15369609413) (lf 15369609413)) (node (lf 893035) (lf 8781415867995595816972) (lf 893035) (lf 893035)) (lf 3383707)) (node (node (lf 2885984291) (lf 112157300195368) (lf 2885984291) (lf 2885984291)) (node (lf 114912724082885) (lf 8412724213885960978504) (lf 114912724082885) (lf 114912724082885)) (node (lf 16712130791) (lf 936857586492899398) (lf 16712130791) (lf 16712130791)) (lf 7114014731))) (node (node (node (lf 188423) (lf 900819985864507416) (lf 188423) (lf 188423)) (node (lf 4228243499) (lf 1116987273641803820) (lf 4228243499) (lf 4228243499)) (node (lf 16711950553) (lf 1130493675819008012) (lf 16711950553) (lf 16711950553)) (lf 3440925)) (node (node (lf 11879587985) (lf 900805692213329948) (lf 11879587985) (lf 11879587985)) (node (lf 69823216705591) (lf 8265042165009354391606) (lf 69823216705591) (lf 69823216705591)) (node (lf 130307497435301) (lf 1130534359494672422) (lf 130307497435301) (lf 130307497435301)) (lf 3342673)) (node (node (lf 88521223397525) (lf 100059182432296) (lf 88521223397525) (lf 88521223397525)) (node (lf 126457260597442) (lf 1117015860944044090) (lf 126457260597442) (lf 126457260597442)) (node (lf 8523735147) (lf 7305703369191469744150) (lf 8523735147) (lf 8523735147)) (lf 85767678558219)) (node (node (lf 55528357437477) (lf 1026943867054456872) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449731147) (lf 1008918475173527628) (lf 7449731147) (lf 7449731147)) (lf 1007707) (lf 981896874993221643))) (node (node (node (lf 1400971) (lf 109956934729752) (lf 1400971) (lf 1400971)) (node (lf 11879678096) (lf 981894675969933364) (lf 11879678096) (lf 11879678096)) (node (lf 137453651968154) (lf 1130514567077117972) (lf 137453651968154) (lf 137453651968154)) (lf 3440941)) (node (node (lf 29138736029715) (lf 918820090991296540) (lf 29138736029715) (lf 29138736029715)) (node (lf 106115691389089) (lf 8265123229802647207990) (lf 106115691389089) (lf 106115691389089)) (node (lf 1071983720075411622) (lf 1130511271360757822) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3539297)) (node (node (lf 4228112411) (lf 1026920777309929512) (lf 4228112411) (lf 4228112411)) (node (lf 14564270279) (lf 9150503900445091135552) (lf 14564270279) (lf 14564270279)) (node (lf 958547) (lf 8781587015776552484896) (lf 958547) (lf 958547)) (lf 864785690750451723)) (node (node (lf 127005875298467) (lf 1008900880973856812) (lf 127005875298467) (lf 127005875298467)) (node (lf 123709085573325) (lf 123153758814294) (lf 123709085573325) (lf 123709085573325)) (lf 14093884496544902529086) (lf 119853881704459))) (node (node (node (lf 139275) (lf 136347495612440) (lf 139275) (lf 139275)) (node (lf 11437512784544503578646) (lf 1026940568519524404) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12913153246644708950046) (lf 1130500273828397082) (lf 12913153246644708950046) (lf 12913153246644708950046)) (lf 3359035)) (node (node (lf 18143619768341) (lf 9150503880653881835548) (lf 18143619768341) (lf 18143619768341)) (node (lf 14161600707) (lf 100064014712886) (lf 14161600707) (lf 14161600707)) (node (lf 991305) (lf 6272568601973985820684) (lf 991305) (lf 991305)) (lf 3375481)) (node (node (lf 53330676293657) (lf 1026926274868150312) (lf 53330676293657) (lf 53330676293657)) (node (lf 981897982156300426) (lf 105561572851776) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1859795) (lf 1071957877524906022) (lf 1859795) (lf 1859795)) (lf 8456142859)) (node (node (lf 90068884532267569981440010) (lf 8265006130714777223212) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728707) (lf 9150612001129799385178) (lf 1728707) (lf 1728707)) (lf 3482023) (lf 136347495776267))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 136347898544139) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131685) (lf 7527172396562072010796) (lf 26941055131685) (lf 26941055131685)) (node (lf 14564237461) (lf 1117012562409242714) (lf 14564237461) (lf 14564237461)) (lf 3195149)) (node (node (lf 253963) (lf 119853881704472) (lf 253963) (lf 253963)) (node (lf 9076653869361651925158) (lf 1117015860944044084) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288977) (lf 1130514567479771162) (lf 6510288977) (lf 6510288977)) (lf 3522875)) (node (node (lf 1261056275853262868) (lf 85770363387932) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 11953832472922519257092) (lf 1008911876090232890) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 61030211084331) (lf 7010456379322219577356) (lf 61030211084331) (lf 61030211084331)) (lf 3539321)) (node (node (lf 106113677893777) (lf 1008916274136809512) (lf 106113677893777) (lf 106113677893777)) (node (lf 51132727140427) (lf 9150503904843137646664) (lf 51132727140427) (lf 51132727140427)) (node (lf 958565) (lf 882806693846089776) (lf 958565) (lf 958565)) (lf 105557411708939))) (node (node (node (lf 4630814725) (lf 1116987273641295896) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577741) (lf 8265123224305089069100) (lf 130304007577741) (lf 130304007577741)) (node (lf 66526426882121) (lf 1117019159479009382) (lf 66526426882121) (lf 66526426882121)) (lf 3277079)) (node (node (lf 5435957261) (lf 918820090991149084) (lf 5435957261) (lf 5435957261)) (node (lf 11585104751532957843482) (lf 100062672142390) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7181459523) (lf 1130507971080994852) (lf 7181459523) (lf 7181459523)) (lf 3227975)) (node (node (lf 1286173) (lf 1116978477951549468) (lf 1286173) (lf 1286173)) (node (lf 47833655337027) (lf 136347495612474) (lf 47833655337027) (lf 47833655337027)) (node (lf 893005) (lf 7453340366678639755276) (lf 893005) (lf 893005)) (lf 2684551179)) (node (node (lf 15235063971) (lf 125351037157416) (lf 15235063971) (lf 15235063971)) (node (lf 1062963875027697860) (lf 1035937872572366920) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 141303956299993) (lf 7969885257028256448574) (lf 141303956299993) (lf 141303956299993)) (lf 918839882200645643))) (node (node (node (lf 13422952580) (lf 105557411708952) (lf 13422952580) (lf 13422952580)) (node (lf 35737416622125) (lf 1116992771199516724) (lf 35737416622125) (lf 35737416622125)) (node (lf 6241869899) (lf 1130507969470382092) (lf 6241869899) (lf 6241869899)) (lf 3211553)) (node (node (lf 1812111379) (lf 819740897981153308) (lf 1812111379) (lf 1812111379)) (node (lf 106115691372703) (lf 900819989488533558) (lf 106115691372703) (lf 106115691372703)) (node (lf 129757741613220) (lf 1130514568553513002) (lf 129757741613220) (lf 129757741613220)) (lf 3359067)) (node (node (lf 720662262378037388) (lf 123151745187880) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 48933166964805) (lf 1117019159478976570) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040902862) (lf 7305766419586253045782) (lf 16040902862) (lf 16040902862)) (lf 3489988619)) (node (node (lf 125905692565637) (lf 1035953265466703912) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027448519) (lf 1117004865827848268) (lf 14027448519) (lf 14027448519)) (lf 1711434936395595868) (lf 1117004867103031372))) (node (node (node (lf 42334217805837) (lf 1117002666804314136) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282388643) (lf 1008918473160097844) (lf 12282388643) (lf 12282388643)) (node (lf 6510321741) (lf 1130494776001740822) (lf 6510321741) (lf 6510321741)) (lf 3244337)) (node (node (lf 10537312389) (lf 8043645193033766928412) (lf 10537312389) (lf 10537312389)) (node (lf 9445602264933595545776) (lf 981884782781349942) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8121016421) (lf 1130534361507938372) (lf 8121016421) (lf 8121016421)) (lf 3441003)) (node (node (lf 10805829787) (lf 5771837480) (lf 10805829787) (lf 10805829787)) (node (lf 1663051) (lf 8412697187890150195264) (lf 1663051) (lf 1663051)) (node (lf 1007667) (lf 891813892295540772) (lf 1007667) (lf 1007667)) (lf 1008900880973791243)) (node (node (lf 26940786663461) (lf 8043600165833586163756) (lf 26940786663461) (lf 26940786663461)) (node (lf 1008921229322191048) (lf 1117019159478976598) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3162371) (lf 1026943867054456839)))) (node (node (node (node (lf 1597573) (lf 85770362912792) (lf 1597573) (lf 1597573)) (node (lf 26941055082509) (lf 900814490588217388) (lf 26941055082509) (lf 26941055082509)) (node (lf 14497120404) (lf 9150612004428334268512) (lf 14497120404) (lf 14497120404)) (lf 3162383)) (node (node (lf 647199) (lf 1035951066443415576) (lf 647199) (lf 647199)) (node (lf 136902151184567) (lf 125352782102580) (lf 136902151184567) (lf 136902151184567)) (node (lf 12986944727638820388896) (lf 1130493677161185312) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3350935)) (node (node (lf 85231410240267290920763402) (lf 981870487788011548) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13758931139) (lf 105561572507706) (lf 13758931139) (lf 13758931139)) (node (lf 61030076604459) (lf 7453205258689818394636) (lf 61030076604459) (lf 61030076604459)) (lf 3391869)) (node (node (lf 864779649745649808) (lf 1117002666804314152) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 51132727140365) (lf 1035937872303800392) (lf 51132727140365) (lf 51132727140365)) (node (lf 8121147447) (lf 7969885249331675054128) (lf 8121147447) (lf 8121147447)) (lf 5771837451))) (node (node (node (lf 1613957) (lf 125351036878872) (lf 1613957) (lf 1613957)) (node (lf 8707709974640019669132) (lf 8412724198492798189612) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53332287234073) (lf 138000118751274) (lf 53332287234073) (lf 53332287234073)) (lf 3490073)) (node (node (lf 1187981) (lf 85770363011100) (lf 1187981) (lf 1187981)) (node (lf 12684992669) (lf 8043645207327418089526) (lf 12684992669) (lf 12684992669)) (node (lf 15369789603) (lf 1130496976098770982) (lf 15369789603) (lf 15369789603)) (lf 3260747)) (node (node (lf 15944730714125) (lf 94563771711528) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217785703672605851654) (lf 1035947767908483130) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315497005) (lf 8781559983183671934988) (lf 7315497005) (lf 7315497005)) (lf 7113736203)) (node (node (lf 12013887651) (lf 8456421416) (lf 12013887651) (lf 12013887651)) (node (lf 1062963875027648652) (lf 981896874993303628) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 140754200477880) (lf 105560230330379))) (node (node (node (lf 1138699) (lf 7114014744) (lf 1138699) (lf 1138699)) (node (lf 4362477613) (lf 900825483422728244) (lf 4362477613) (lf 4362477613)) (node (lf 6107586587) (lf 1130485979774369812) (lf 6107586587) (lf 6107586587)) (lf 3227943)) (node (node (lf 12013707411) (lf 8264961085922410414108) (lf 12013707411) (lf 12013707411)) (node (lf 12819284126) (lf 8486421108292781178934) (lf 12819284126) (lf 12819284126)) (node (lf 6912794663) (lf 1130507971886301232) (lf 6912794663) (lf 6912794663)) (lf 3211615)) (node (node (lf 846764701413179532) (lf 136347495333928) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 48933703852101) (lf 136347898544186) (lf 48933703852101) (lf 48933703852101)) (node (lf 909361) (lf 7453250302382673575962) (lf 909361) (lf 909361)) (lf 105557411561483)) (node (node (lf 125355399856260) (lf 126450951569448) (lf 125355399856260) (lf 125355399856260)) (node (lf 16040714439) (lf 1026940568519524438) (lf 16040714439) (lf 16040714439)) (lf 2105581) (lf 7114244107))) (node (node (node (lf 81000834017453136196747268) (lf 1035940071326973976) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11363716796102272647188) (lf 119852807929908) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6510305367) (lf 1130512368188047382) (lf 6510305367) (lf 6510305367)) (lf 3473717)) (node (node (lf 84023517438318590189256710) (lf 864776898818342940) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 5033730115) (lf 1008906380545622070) (lf 5033730115) (lf 5033730115)) (node (lf 843817) (lf 1130517869235929162) (lf 843817) (lf 843817)) (lf 3211631)) (node (node (lf 12819095707) (lf 7114014760) (lf 12819095707) (lf 12819095707)) (node (lf 99739700883462732043010058) (lf 8412724209487914467392) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056439) (lf 828759099599880230) (lf 2056439) (lf 2056439)) (lf 5771788299)) (node (node (lf 1400875) (lf 981879282807029804) (lf 1400875) (lf 1400875)) (node (lf 1008921229187940496) (lf 136347898544214) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3252619) (lf 123154631475296)))) (node (node (node (node (lf 1597603) (lf 5771690008) (lf 1597603) (lf 1597603)) (node (lf 11068532857727317475340) (lf 918828889097732140) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5839151175) (lf 1117015860944126048) (lf 5839151175) (lf 5839151175)) (lf 3293455)) (node (node (lf 1695889) (lf 1117018059967332376) (lf 1695889) (lf 1695889)) (node (lf 136352328261814) (lf 136347495776308) (lf 136352328261814) (lf 136352328261814)) (node (lf 141302345375905) (lf 1130507970812559392) (lf 141302345375905) (lf 141302345375905)) (lf 3506497)) (node (node (lf 87421711769747) (lf 1008892086894460956) (lf 87421711769747) (lf 87421711769747)) (node (lf 125907840344261) (lf 1026930672914726970) (lf 125907840344261) (lf 125907840344261)) (node (lf 109412288176133265261412394) (lf 7010528436916257636364) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3506557)) (node (node (lf 1008911880453062800) (lf 1008918473160097832) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 100344827939109294114947084) (lf 8412697192288196706376) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7986798679) (lf 1071961177267748926) (lf 7986798679) (lf 7986798679)) (lf 125351036928007))) (node (node (node (lf 11074183301) (lf 8456142872) (lf 11074183301) (lf 11074183301)) (node (lf 4228259887) (lf 9150611975841031946284) (lf 4228259887) (lf 4228259887)) (node (lf 103972048137830297584074776) (lf 1130485979237498892) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3277083)) (node (node (lf 1319057) (lf 774704903586414620) (lf 1319057) (lf 1319057)) (node (lf 69823350956091) (lf 9150449851752004452406) (lf 69823350956091) (lf 69823350956091)) (node (lf 6778560549) (lf 1130512369261789222) (lf 6778560549) (lf 6778560549)) (lf 3178833)) (node (node (lf 10478164982626875818004) (lf 94565113888808) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 127007486189767) (lf 1026943867054456890) (lf 127007486189767) (lf 127007486189767)) (node (lf 130307430383788) (lf 855785094202769428) (lf 130307430383788) (lf 130307430383788)) (lf 8455913483)) (node (node (lf 29139809902627) (lf 119853881704488) (lf 29139809902627) (lf 29139809902627)) (node (lf 663631) (lf 981896877409255500) (lf 663631) (lf 663631)) (lf 2056315) (lf 109956934729739))) (node (node (node (lf 614411) (lf 1026926274868150296) (lf 614411) (lf 614411)) (node (lf 106114751766673) (lf 105561572507700) (lf 106114751766673) (lf 106114751766673)) (node (lf 120410684874907) (lf 1130494775867523092) (lf 120410684874907) (lf 120410684874907)) (lf 3309867)) (node (node (lf 14161207443) (lf 819740902544556060) (lf 14161207443) (lf 14161207443)) (node (lf 175926223028256) (lf 100062672371766) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407143297191) (lf 138001461477438) (lf 131407143297191) (lf 131407143297191)) (lf 3440993)) (node (node (lf 4228128799) (lf 100061329932328) (lf 4228128799) (lf 4228128799)) (node (lf 13490512069) (lf 9150485886046581620800) (lf 13490512069) (lf 13490512069)) (node (lf 1657385143260282928) (lf 1071957877122252832) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 94561490010123)) (node (node (lf 88858040197222780681601030) (lf 8456585256) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6510223437) (lf 1026943867054456918) (lf 6510223437) (lf 6510223437)) (lf 69826975227967) (lf 1008926172627337306))) (node (node (node (lf 7526974222789667537028) (lf 125351037157400) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 34638307581975) (lf 136347495612468) (lf 34638307581975) (lf 34638307581975)) (node (lf 8523571287) (lf 1130493676758532122) (lf 8523571287) (lf 8523571287)) (lf 3408183)) (node (node (lf 12215050386) (lf 900805695837372444) (lf 12215050386) (lf 12215050386)) (node (lf 14161584323) (lf 1035927976967716918) (lf 14161584323) (lf 14161584323)) (node (lf 827433) (lf 1130534362313244752) (lf 827433) (lf 827433)) (lf 3359091)) (node (node (lf 35736342732825) (lf 105558888153128) (lf 35736342732825) (lf 35736342732825)) (node (lf 120410416439491) (lf 9150620994035402981440) (lf 120410416439491) (lf 120410416439491)) (node (lf 2056419) (lf 909828290939273254) (lf 2056419) (lf 2056419)) (lf 7113965579)) (node (node (lf 58827831861283) (lf 7379562415175108132908) (lf 58827831861283) (lf 58827831861283)) (node (lf 6107586627) (lf 9150593986731289870426) (lf 6107586627) (lf 6107586627)) (lf 3318163) (lf 126450951569419)))) (node (node (node (node (lf 2483134469) (lf 136347495235608) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577771) (lf 1026915279752052780) (lf 130304007577771) (lf 130304007577771)) (node (lf 1777753) (lf 1035953267077333092) (lf 1777753) (lf 1777753)) (lf 3326229)) (node (node (lf 113260302041226) (lf 136347495776280) (lf 113260302041226) (lf 113260302041226)) (node (lf 34638576050203) (lf 100061329965110) (lf 34638576050203) (lf 34638576050203)) (node (lf 140752589553824) (lf 972865488697360416) (lf 140752589553824) (lf 140752589553824)) (lf 3195205)) (node (node (lf 8043492070650799079562) (lf 9150620974244193681436) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13758931077) (lf 1117004865827602490) (lf 13758931077) (lf 13758931077)) (node (lf 7315742821) (lf 828759097855049740) (lf 7315742821) (lf 7315742821)) (lf 3408255)) (node (node (lf 2886000675) (lf 1117004865827602472) (lf 2886000675) (lf 2886000675)) (node (lf 114912724082829) (lf 1008916274808094792) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712130743) (lf 972886383511928902) (lf 16712130743) (lf 16712130743)) (lf 9329000506))) (node (node (node (lf 319495) (lf 981884780365135896) (lf 319495) (lf 319495)) (node (lf 7449468971) (lf 94566456573996) (lf 7449468971) (lf 7449468971)) (node (lf 16711885001) (lf 1130494775330652172) (lf 16711885001) (lf 16711885001)) (lf 3473693)) (node (node (lf 14027071633) (lf 918820090991247388) (lf 14027071633) (lf 14027071633)) (node (lf 69823216705583) (lf 8412616117599299239990) (lf 69823216705583) (lf 69823216705583)) (node (lf 129757741859012) (lf 1130500274902138922) (lf 129757741859012) (lf 129757741859012)) (lf 3359063)) (node (node (lf 88521223397517) (lf 109955995041832) (lf 88521223397517) (lf 88521223397517)) (node (lf 126457663258823) (lf 123153758814266) (lf 126457663258823) (lf 126457663258823)) (node (lf 8523735143) (lf 7969786155846221561878) (lf 8523735143) (lf 8523735143)) (lf 981870486713761803)) (node (node (lf 55528894308389) (lf 1035951066443415592) (lf 55528894308389) (lf 55528894308389)) (node (lf 647239) (lf 1026932872340865100) (lf 647239) (lf 647239)) (lf 1007675) (lf 981896878281670732))) (node (node (node (lf 1663115) (lf 1008916274136809496) (lf 1663115) (lf 1663115)) (node (lf 12886352016) (lf 1008916274136809524) (lf 12886352016) (lf 12886352016)) (node (lf 1126020317460381850) (lf 1130534358286712852) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3457325)) (node (node (lf 29139004497941) (lf 981870486714007580) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115691323553) (lf 8412697182392592056374) (lf 106115691323553) (lf 106115691323553)) (node (lf 1108012517094375590) (lf 1130512370872401982) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3424613)) (node (node (lf 253979) (lf 1035927976698888232) (lf 253979) (lf 253979)) (node (lf 14027399365) (lf 981890277923536960) (lf 14027399365) (lf 14027399365)) (node (lf 958515) (lf 828753601907441700) (lf 958515) (lf 958515)) (lf 94563771711499)) (node (node (lf 12215181474) (lf 1026915279751774252) (lf 12215181474) (lf 12215181474)) (node (lf 123709085573321) (lf 1035953265466703958) (lf 123709085573321) (lf 123709085573321)) (lf 17249018081) (lf 1117012562409111563))) (node (node (node (lf 139271) (lf 8456421400) (lf 139271) (lf 139271)) (node (lf 11437512780695877238806) (lf 119853881704500) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12913288357932333383710) (lf 138001058578458) (lf 12913288357932333383710) (lf 12913288357932333383710)) (lf 3391803)) (node (node (lf 48929945346069) (lf 981870486714236956) (lf 48929945346069) (lf 48929945346069)) (node (lf 14161633475) (lf 1116992771602710582) (lf 14161633475) (lf 14161633475)) (node (lf 991273) (lf 7453160222693544607756) (lf 991273) (lf 991273)) (lf 3408249)) (node (node (lf 87045020344130017658339344) (lf 1116998268757737512) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 981896882577490058) (lf 1116998269160849472) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1859763) (lf 7305766428382346068006) (lf 1859763) (lf 1859763)) (lf 100064886734902)) (node (node (lf 11544125578) (lf 8412580083304722071596) (lf 11544125578) (lf 11544125578)) (node (lf 1728659) (lf 1026940570264436826) (lf 1728659) (lf 1728659)) (lf 3514795) (lf 136348770959466))))))
set_option maxRecDepth 524288 in
private def p21542 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39560218e53812e1522728c09d0a910a0e1418e4f9c52010a651c2631c9103b607680c9018a314261ecca3187a3102726c5c1198e37d46624e4b8df6193a651c20f0412328a078c03d012222e40784e4984d606b41524e478e3a19f2722c09d059d30f61038c3c9c8732e42688ce88c0f1c2c3034dbf8ada171c6df86f69c8300cc03a4e3f812201ac302c60f0e12181271ec059005201d271dc0451c731734014802b029907461e281d09c6f0ef41e08ce89c6b1bec3534cb7807e010465b41d180b217040e84e33828a063a718c2f108360cca716c0130405021e02d808699cf32146fa8c8698ab010c015802d18a9336e00581870085289601580428c4b1bec31248b98c4a1bec30948b780a6015463d467b80b2051471846638e1218822f9c0950bdf003402145ed8352080a040c081116e072a2f4c13f0c35020604080990cc502066268081143a0b7c65080a300a217342e58a25199a08bc2f9866302e205bc6398c8d029604ac2f480fd0cf517a6064803d1c5e22e42f78091047632f40ef827301da188431185e90bda191431981810222043c23881f51249198e0408663143919ee62f80371bed17ce0408a1d0be6198e33182ca8be731340408a1d05be328400985f3191a04ac5128ccd0b9a172c11781a1197a08ec01f8017014622e402885c1013a05c41c08c7319e638bc06484510cf528ae3858632944b31340408a1d05be328405188b900a208142e0821b040632b40098017003e17cc646812b00d218142f48631144a0b2c04e8171070231cc67980c908a20442512c0810cc628762e685cb0ec308b4118805d0ec122de04085cd0b96024c04a82cb04ae02bc116876584621d860d182028d471c24351467b8222024431986658e16184216fc16b05be0b2a040c08119b517be064803d0bdd186e2e082db80b60482040c08119aa0b6c165809504b102062fb8ccd0102081c65682090c3631322f7c60f0c22184c2f485ed0bde191431986250302044423780ee8c3700cc30bc0af008517ce0b78a2889e3191c0e6c70b0c3502060e68cdb05b633540408e2d09e2023465681e7197a0a0416741cd8596020604081cd0c2d02062e087650ec202042fb8ccd012a05c40b7816b18e6323406485f319e637d4676841b1435185e2e0817102de31cc646845119e637d430b8cec8cc70b6c66d4617883628922fbc05d03fd07461cf837c839b17342e485c1012a026404e816f02d63234650847708e211447198cf306fa22dc50e814b073e127a0e5c0290085038e32880910bee185a043c5c10cc5020645c8ca1010232340ad8c73010e336a046c1cb001a0742043c28305ba0b22040c8b919420544043808109e219ec2e0805b0242049409e8127027e002c00980c318be313400e80690c0e18242f685ef0cca187404681cd195a06fc071408d917232840a8808d01020b2c16882df04aa335245cc1510b82054c0aa8c8d18e61abe02d866381a6049231bc2550122198c384860e8be732346508e331c5e014c2e685c108a228ac4f781f5117204440a581490c6618dc01880790bda17cc1c186110d5e0dbc04882ef0156339c1d18cf69c67049c094812b18be3134718c03100e938be2e083bf077638ae6768df519e513c62788e291c5538b62e0893b126211dc4974e2b99f2010a714c095059d389e0d081de89e3172c2bb84f119f201241b084be8de706840f045fd8bfa1bca67cc5cb0aee00b401784c489e3172c2e485770ade33e42788e1d098212fc2d6803b14220d4c1af8cf69c4b0bcc19e4e23801e005c0e44e21805e0d7a70fc5dd0c071c6c3018a1f8e1a171a278ca1f09e138762bc8e0586321022514c5c11443016c09244f1945233e42bb856f18e6136c2098a2109e224ba514c28119b5287e1418cda8cf717045148a3908ee287a300c6010cf506b6702867c835706ac0d685829c3710fc2d64e19821a04da335c7110cd5385e1fd8e15862a1022709c24505a938461fd840a9c1f167c2f0828f0b6117fe36c85ff0d2e0b5a706c1a50031382e20f840a9c13180c3484e0782fa0b5a33ac6910cdb1c7433a45fb8cda0b5c2fd86949c0b1c743344e0384da069e2e381a70cd916962c285a49c0303ac13e46c78d8e1c7431d462f8bfe18ba6ffc71d0d8d1afe38e86be8c7b18f46fec7030cd937ee298831d074d179e21e85df0b590fbe1fc8307000e1a7438485e687cf0f9c04b83ee9bf3165415c827a9bef02e40214dcf85f6373a6fac05f07960bec1c04df38bbe16d26f8c2ab0ba937be05b80449bdb1bc43134deb813600626f4c5c70dbe069e3818712834b06940d385829bcf0f2c19c4de5817e378e1b180449bc302dc0b4818e9bbf16742d94ddd816e05a40c84ddb816e010a6ecc0b7032f0d840224193832e02540c94dd7888216d26eac0b9008d374e05e8dd185c6097a35bc7090d6d373e02f83cb06f1125e24b85d49b9b178c2ea4dcb80be0bd46e54dc7878e371a19dc3c706b60cea1afc0bb06be01126e5c39d078a0de26e4c3c706b60ce26e3c35b07d937162e382d50e1e1c443494dc3855e17526e0c2ad0ba936fe38e870c9b7b171c32f86f50e2936ee2bc8db98a6a17526dbc5bd08c60dac22a4db58dfa36ce38e871a9b6316142c6842b0b4936be2c2858f0b4936b61fe83ff00310e4e2938467072536ae1ea83d91775) (q (ReplayFast.packedGroup 6 0x319602e8203002e17041e6838098af31cc62b8ce498c731bc6628cdf18af032414f811487d3185437886d10c221c2c3568cc1198a39346498ccd06de176c1c1847f0906122c2448cc919960d641f44c558b820a7c2ed8b3498a717046608c93199a176c23f81791115313e2288c70986f11442e08e2a97db170466f8df508a233825e4cc93025231621b6c09504b907f672f8c8c800b08f414f8003000a04541b681fc964b081c4fa4b0b88a23932581c5db169903c620d80f095fb38dc67683b919e52b8e522823719812ad62e083bb077e339a13cc5c11982331c2ed8451180909d613c82751b7d2abe28784511661038e07181d88df31c4437c856c924b170449282b505722cd2555c5c1155e2db415e8b04954f11dc58142c3853e0b0a53fc0990332067c55a41d18b9201540288057192631046638e4d03a2106c24f8cc909161f2a522c23d0466333a51fc4d70a9928762ed8aaa93570f0c71749258b822b9c15b8aa091ab0eec0484665800e024433285ea91432284646421b8346086a450c29f199921ee0d1822c909f05a407a46ab8d1e1aaa350c059043a07fa184c6fb0d420c22302c6050121210e0d181c89067184404846b781220f6c35b860e8bdb01742f6428185020b6210dc05d04360802398c03718a51cbe2378c108e5b05bc1654701945203340a746bd84960b6232bc2b705a9189e2e685cb040608ba310c319097d183638f860b8e2219fa2fac6210e12186407042dd812a097a076c2dd18fa03b4628802b008602ec72d8c890aa232322a1c02b1bb50b760768c51059f00ac6fb42bf817a097a15dc6bd0d1e1832141c6570da6182a111c0590166088c72042818e021a52076c0ed18fe0a6406d8579081610340dbc43f024300bc02440ed824226ac63f828f01da20cc54b81b71cdd03b663f80db135603b406f81b718ee06fc14081ed18f90a062e682e3017205240218cf9123106de63f80db05060aea076c5b7109e03b463c81b718ee328c15982ba836f26ac0df81e7112a31f467c8df681db1cbc42787310e5a228463f812101b609cc4d5828505023184640816101da0afc31386f10caa0aec63b81b7037607ec2f68c7a857717342e4887b01b615e401d840c8243173416782dd143a04840b982bb18a205242a182bd124a210c06f8a988a8717242e682cf154e2c2c159812102e60ba415d8a1d0292235461a80b317d90aee4d582cf05ba287409082bb0b822b8c57e847714890da636985f48577021c02d85c105760af4400836914fe027451f8c6703ca17b471381df099231a4632801703322a640dd838103f631c432983bb0a921c2c2a18c72947f021c1b48a7f012a0af402d85c90b9a2a9c58582b302e60ba42e08b250246053c51f85c90b9a2a9c58582b302e60ba4111825c964b02540438c4f00b6002c08b8a3f124a04cc61b822300e929fe04383690b9217345538b0b056605cc1748a290026077c6338a7f147f07a463248038b8e1bfc388870e8ddf0c74262436984ee0af41b48c5701fa22821b4ce27057a0da427b8c2286d315dc2e584c08243287416782dd135617342e08b2505760af460488031002048463a808718c609dc64881e50bda389c0ef84c91926323c009801703322a640dd8123024a28fc0fd814f013a01cc32983810a922f243858c9b19420da42a1c6ef0a85048616e82cf057a200c5538b0b0b8231540b38a2919b6048262ac2dd059e210c5228c5501d605a46304c55859e0b7442180f9148a03ac6304b25964a287405b8bed8af2395c0214b258f0a28741678aa716160acc2e685c10b920ba463a80b900862b5e0058029029e048a529c0cd0cfa28a2522cad7057a2fb250ec2cf154e2c2c15985cd0b9200ac43dc043017202dc174484390860af4450467d812a28922f4c0cb01ed0b3e16782dd8b822cc45a6847716490b3e7358a450b6e099433e81b5059e0b246188e4914a50b3e16e8cd7059e05bc63f42dd8bd20b3c2f48e2905ba19f40da816f02e231d4630887b01fa31522f4c67d143a32042f48ccf05c639a453fc05b0b82049453f81209cd306d404a887b1cda315253fc5cd0026002c0668a7f039117a602d85cd0b8217242e5824505d2059c09285e90026002c0e48203045929fe111814e8cfb39a413289ab0b6e29fc2c482a50cfa1c74334826b037e15dc2e584c10b822fec23b8be094ff39a42e08a7f08ee29d2737c5770b9613e42608a8a9cdb00b4736428398a20b7463a80fd18c200b41414e6984ca2a642c489ab0b6e0a9433e871d0cd215dc2e58a9904d606d40df84c1184529164d585b7148a0994734487b8b822284443847710f539b607e8ddb192d39ae2e08ae315fa11dc56b4a45935616dc52282631cd30a9433e871d0d222df612882d48e031c0c3804a1d9902021c63642df85be28724d5c5c1136e275c23b89aa96831624131826c956b080c66044e796962d042738b44954f0b4455a8aa716992c2e5858ab5956a0ad415e8b7c956b2bf415b8ab49c13382433e4aa785722a9a733c26304d539960b385e8810f05b40434e6384ca0af4152467b816219ea730c3c90a91397e63d850f190d39560168e549cbb0f2404f4e5b8056395272cc0af1c79314e0d081c8986b314c72c8c35025230e272cc13302563142629cc5318ea04bc61d4ca38b12328a72bc02f0819) (ReplayFast.packedGroup 6 0xb1466f8a7f05e2134413a8c6d019209e42878cc10a1a086c653801f000e17ac38586a51c6109e604e854908a2300213accb5013a15241628cdf09a215bc2bb84e30b9a17040b48c9708a230042878cc10a1a1a84095814b121903c62b78011013a15242bb84e30af603c465c8cf31c8609d404e854919e6390c2b7857709c617342e081690bb6323c602829f021a331c49086a1029509d6146841918e103c6008809d0a92026458180f104f1045606083c7013d0046008805d01e3080c05c85ee80db181403640118022057c0b28c808023004407881fd022a09d414d8ce1058a02e42878cd7053a0c942e08bed186e0d6c023802b005238e461a890e853b02e41718ce5031d0a6e2bd856f051a0a7c14d8cb918e233cc13b8a1c85370a7c2bd856f051a170414d845116622b8c287827719790a6e14f85c108a22a8213ac11501e207f42b7857709c609d46708cb519be0b1405c84d10a1e247460042758ade03c42bb84e3022a07f42bd8011051a0a7c13a8cb918e233cc7218277154909d608a80f1160607f20eac8c70572236208ac0f103fa15ec2b78011051a33046638caf18d2333413b8115064a170458585db15cd04566668c2f0b8215dc2b785b7198a138c7248aa515c22be457b829d08a6112c2eb850b0a0a36fa078c57b0ade004414685cb1cc203c40768c81190e31e463d8c61191202e413b8115079e027c02c847f1c81045663c8c6104ee03b42888509185a17042db8c8508362b6c54f8ad10bb20a6c22340f1802209d40788325079e39842bd856f051a17042e580b9013e01641d5811519c22fb467187bf188d04562e0829f0efe1e4c3cf878d189e0dac13b8cb881e339842bd856f051a319c45b85c1196e15241d880f119c232d466f8c6d19c60bc420d845115a2335c4d181d5066622e46e9811481e31524730829f01e212046278451197233a413b841b153d12062e0892515422c84171884b01d631aa078c3b10b92127c59a8c4f08a2032465c8ce9090203c213ace610af615bc14685c10b9633046638caf18d202e413b8275079e027c02c87850f0611fe1d5836b0f0109d663485c1198a106c2288ad080233354008847f03fa2cbc19280b918ce170413a8ce1192e2fb4162850f186e0d6c71d8aab121e04ac6234c37992e17042e4849f19c6122c5fa427583fa22dc14f8c37155e32e464d803f1356176c62a8c6f04ea0d6c0488aab01463122557c29f0b822aba61bc29f064a02e42e08ca1186e2f241ad8e3b1556237c0958c4c9793172467b4b459ba23782597c56f0aee138c05c8b2f19c232d466f82c517921344287891d968a043448e8ce59c72010a597c29f160633946794b03853e2cbc2878b02965f15bc2bb84e319da11445974cf7893e38dc67b41fd83fa03b271bc5c1053e3154595848b194133962ed8c8e965f170414f8c5519ca2cba327cc5301e511fe327847e9ba338e46ed4cd581ea314e0058dda8c9f02f42bd856f01f23744143447f9cc2319c23f8c8918ea02ac327854888ff1524730801118ce193c08a847f090333bc0558c9a88ff0a7c2e4849f08a22cd208acce30156325a008c011022a02e463d85c904f2376c0258e3906b60d7424c8ddc87d3185437886d1198e33341de8c7b198217042ed845104f211fc240888b090610946ee8ccb06ba38ea13ccccd0aee15bc13c8cc4822b331c0088ccd077a32bc01f80b918f6319c45b8c93022a0fa404880a303963102555c0291ba90fa630a86f10da218443858633199a0ef405c8caf1982114462981111556000c1f441159926331c66683bd195e00fc63385770ade045404880ab199238dc1e382799c92138c13c404d805e013208ac6110e1618cc08a8cc0802302e466a809f002203d266accc71cc233241d98caf007e319c45b83cf19aa02440538c411c5b00a430b4cd5998e33141788c7b08a20ecc45b86110e161ab41b783850712330c620802f0c2d319e633823d047632d2633ce2d1981193e1e78cb7076222dc04886130c2a1bec378864f0d1633546338cda99b3114466c4c67812e319c13980f30016010a633c2d1079e32dc72682c318ce31e2726c3cf196e32d4633c19f18ce076a66ac6110e1618cc6608cc718f60456228811498e70ec41dc8a3f19bd2b8e7268c729253334465f850f19a911364958929056e24ea223c44d088e36fa522ca4515c632fa726c50f18d1392666684d1195d10662ed827715f1105e20c84171b7d39062e085cb00b6016402f8c3907561efc6434e2d848232ba078c27701e130ce02d8e2d0249300665a82c50b8215dc2b784e319be13446004aab8b8215dc2b7832509a2138c6194925924a2aaa71bccc9078e33123dfc3890f7d2cd62e08b35165611d45904bc9858a32d42e085770ade0c945e44e2f89b60d02715c70b0d59339e02e809e86fb017c1be4ce5899e32f2619c5db18092f2627184d1180a14f460048b98d4a1a9c38586fb0d5a184c1b78091071208ec286cc470d42330208ac0f502ba026c02980130186032c101811502220a7c5e44507812222e4077444f8b820e0602f8380889308dc1208cb0858b0204672427588a232e42ed829f169a14342838c330892113c0af85b70c2a1bc434582750589336e04b825e991f33cc2bb856f09c6390c5a44c6f99de172424f8c9b09162cfa633c4c90a89))) (q (ReplayFast.packedGroup 6 0x18e432a8005195606740fc400582ba00141dd8451065e318a096c091002217b407880b7198e32fc2e685cb0192010c115802b005238e40178c59188230f4661810f875a04bc1c588b481e30244008809981e200a404c40f1817a17b42e685cb0192060a04cc0bd0085024600885ed116e011404c8ce1025a39846398c9702a6333c05485ed148a03b466f80410122185437886d10c221c2c35682f1198230c42e485c10b6e338c24f8451091630dc1b78b2b08fa142428883870542105a04cc5c90b9a011417480110bda02646688c9b198e0b4c14f82748133011400880f1013202ec0a8829f021e082400880450b92173417480f10132054414f810f017617b42bb856f0b960d7c023836309b212fc2b785c90b5a0a7c14684e71252143c1698ca082a317242e682e90bda33342f68cbf19260b4c2e0845104f1026600880450b92173417485ed01e20a6c04c40f19cc203c2087c5c10b9600ac0148e39005e30d41d688df11c20dac46e40f1802203b402285c90b9a0ba40ae85ed148a22dc2a4809b012e0274199809901e2043c01481510c22184c38586fb0c66194c35380050a8a17b407680f10992082c1a180468417082c197855519d5082e1dc83b319d507fe02087490f2e1d640de8ca8839700bc0214183845e0972022c045002103c62e4849f008233146758c99053e122c3ca40ed879e28fa022c5cd003e02e42f685cb04ba072c117401f805a37da008c045003e321c02b8011190231e422480ed18fa17342e580c901e231dc63d822b03ce081c22640ed9902059463e803f156a0b440648c7703ce082c7168c38808b004400f8c810b9217341748c7d18ea0b4c0228e610a9e3232022cc75190e03b42e085c90b96322424f848b16ca0dac5ad8e2d0755007e008801f19c2011465a8451199e032465381e701e2333c65385cd0b82172c660822b040e24c2022c01f00223384022812d858a153c6674045996a398464b815300a6333c054803f046a0eec04886150de21b4430787090d9a114429c85c9186217042db8ce3093e30dc2458b2b17f211f42c985dd0e361c7c38e87110e1a19fc02282a304c629ea022c5090b8e04b41c3846c803f060c00f8011008a33cc2ed80f1019232ac66885cd0b96331c115829f1649011600881ff0089082e10780a50c6d03c602e80b70192010c00680290c4e0802022c0110306007c022829d01e22abc65740f18022007c0c18045053a0ef4089803f0022060c022801f0892057402980f10416310405280b707d2024214ec5cd0b82172c66688a1019211441158cad040e27ba022ccbf008a0a72146c5c105c5060e2e485cd00220ba400f8449051a32e46688c9b007e0b4c0548c9b19e6057402985cd0b8226ac2ed809116da2c3c307810d0e1223bc3228e390296060c057848b091233bc6f18cf0851b0ec400881ff9c5a07fa13cc5db16d907fe02e85cd0b961d940ff401f8b961734008801f00ba07fc10181a30462003430b410f8b82172464a80af08a2027c1e4849f19a6122c5b28b2b056e2fe200fce51003d03c600880f10416011408740f18b9a172c116857b0ade0a342e08cbf195e31a4228827701e2279a104c35b008d007e008844902ba014c00f8cb9198e00fc0cf829f04f2044c0fcccc719a217342e085cb045a312410480a513de07e44fa86530e16184423c809084f3331c14f8cd10b9a17241748c9b05a609d62e08b05154e2c3a00fc011003e0ec422380450226082e14f80110b9a17042e5822d04f209d2022c29f017e17042e685cb0af211443c980c9045632944f7820b188a00a403c80451bca3852223c44902ba32fc657803f0776114408980bf00a6310405280910c2a1bc43688dd10322120c249847d1996104c2088c69198a03d400a8dc88833185404843b18b92173400882e91c5a0cce2e685cb045a052c199829f076211442e08b0513de0b4c1048c3a8763170464a8c450256114446f43338b8232fc6208c9302560b4c22888e6803f004400f8caf053e0ccc0898cb1195e32ec2e685cb045a0eac61f8389041227b2199c01f195e0a7c0088cb10b9a17042e482e919220b4c171c4511609007e008801f053b043c089c0291bb5043e2e685c10b9608b41d5810f053e09d40898cd304f3082422889ee84eb17342e5822d0b82311422880f113dd044e2e0838908a22c72087c5cd0b9608b42e08cbf188233242288389142a03c661e80c9805a376a00fc011089217342e482e9003e02bc01f815d00a6026414f819f02a2184438586330ca607e41028e3d01e2049c089810f0192313a0a8c15119a6327405488d482a30ecc04880ad01563252078c0af0b9a38f40a480cb01e902662e4849f0b8232fc6498cc905a611442458b64803f17242e6801105d2172c1d5814b0b9a172c11685c10b92127c00f829f08a2237c58e8b2b160a27bc033817b1875007e2e4849f197e31046498cc907120b4c2458b5a802315ec2b78011013205440788c81190e31e402b803f048239440fe8c8d04361a840ff8203077a31dc61c8205001a007c13a806d014e028c6448c750bb605a46f2828d18c2322c13b841315b509d61c5838919060d7c64440f1802209d413c80f08537114462a8bc884f3027404a85770ade010c0078e2e84eb394400840f180a6004404e8cb70a922bf40788ce1196a) (q (ReplayFast.packedGroup 6 0xda4337474d89fe1d323bac26101be09b23b2c26104d91c76156805900b61c723accdfd04f11d260d382788e3b062c0a5400981260024021471b8b36380238cc7e10e2f017c02d820a8e2b148c0f982a909721c4e1bd86828e23190425c470f853a17f42ab46fb8b7e1bea13ec58f04f91c3629382a084fb09f4300c5a50c021c1a385c3ed07551c261318e02835306a40f04703806a01e237dc52303e6287c72382a2836317240d7c1af0362160a37bc59108f11bd6251847e8de316144018dae8dd3093c6e246e587d20a82283c02501c100f601e85068dc312c436fc5a10b050f061e084cb065d1b6e0b680d301f51b666fe86948dab01cc0a746d38da6253c27b8a8c8da713fc27989488da317842ea411d819a0472366c53d08f11b2e18a840e8d9315f425f46c586f619f2316c7fb00ae01543fb867d0dda112c31646c387f6102235cc43d1c211ad62c4829c8d670984224826a8d5b05cc24e46a78a3e187233ec51d0cf91a861fd840c8c5b18b43cd42a7856e0a9a34fc57908191a6e1fd8699863a1032347c523143e0d7c282468d8632103a345c5e309311a2613082b904f91a1e14e837b09cd19fe3408dfd168119f629e85048c5b014c02a862c8cf30dfc150467386be1ac2330c4af0031197e2c585a4858b0b1435c465b8dfe169232ac3d70ca7149c1cb465181ce1032327c4af095a006230ac4690c29192e1fd82088c8f0fec10741898312061404f4645849e0852321c43b1c0919061bd829c8c730b0c2b085a48c6f287c13186339c8e0aa2318c3790d9118b63ba862784c60aa230bc05700a2185a30ec05700aa184a30dc8030b49185e1eb83968c2b014c028817b0271184e25184e68c23002c0e4460f85e60d5419c4605806a01da2fcc6070d49151e014807685cb0f242a3423b8a6a0eb20fdc0cd02ce04f408e419f8476067c0fd4227817a089c71942e186c6012a113c67b044e0b9417085d48be7376c0b4800b01e917c61ae80468bdf004c07445eb85da0cb22eec1711cb917660c0806b0c0e191a2ebc2630545171e1c6806a8b6f0d84024457b878e0ce22b6c26b0cd61a4c16a448d891a060228cc0950595145e1798340874737a423f4283816a0e8c03c41fb80d20a0c0fd45158c12114c070451385860be622682d685ef0be417b85828a23032c33e80f48a1f0e1c150412d8062051409640e3807e038a1f7c3f707dd14362df8ca28a1716fc7314509806e0722282c5bb0a2d139e2dd8518897316ec28a44818b76144a23fc5870971075e01f81d680df014403741fb80aa07ea088c05302210cbe020832e80d30144034437180ae0dc2196c04106590cc6020833083b700fc0ed41d9807e0762077c03d01dd0dbe02b836e80d70144035439387ae0e4a137c58904dd09b62c4826c84e31624138426b8b1209aa151c5bf054511562de8454855316fc15442a78b7e0a9a152c5bf054911e62dc85dc88db1c0c33c445f8e0618b222ec7030dbd0a7e388829e88b71c4432d44598df61b0a229c6fb0c39113634d869888971a6c34344498d3619ca223c69b0cc1105e34d864287d31b6c36c43b18db61b2a1c3c6db0d690dfe36d864086f71bd437443798dea1aca1b4c6f50dc10a3638e828c86bf1c7437243338d1e1b52173c68f0d890b8e37886d085a71bc432542858e160a12162c70b0d3d0b0e38c85c685431c5c2e3429f8e1e171a14ec7150b8d0a6e38985c6851b1bdc2b640078bf2001a144c5f1000d0a162f5800684f3162473342758b3a386a139c0bb1b8d097602f837880f7016403d407980b201e212ac05f06f508a602f837e84070174101420180ba0802107c5c108b5082e2e0845c8413170422c407780b201da03ac05900e9047e02d811e823b016c08e412380b6048a103c5c108bd07fe17d8de683fb00b46ea41f9805e37620c7c5310ba9060e256830082c319bc0a8c6f50cbd04b6058805900ee01d40c7812d0a6a0aac115412d8162016403b80750322063c29a82291b99049611b80a905a60952087c1690c9d03ce1558db881db11d450d40458e1218c2008c00706d21942002c00500b61704008816718a60492008c00514a601142e680430c2e02540084099802617cc5144091812a010a036c0cd00310116015805b0b9a170456b4011829e186a002c0110bda001464381fd01da321402083b9008a024463e8c8118fe02dc2f68c7b047a22dc064804318ee002c00d8029005e081c0798c3919063184052838b02c201b2048cc8118ea31f416985c90b9a0ba472a8c7d0bda31ec2e685cb18ee08ac10381ed1255001600280110122026466780b70bda330467085cd0b9603240218ca7045600ac0148e39005e081c62d8c47021e3372002c091000a04b45a2857b0ade0a2466c8924825b02dc2b785c90096010c71c8193053203c622085ac800b024405b812d053e00442f680f1148a057445b85cd0b92172c16882e70192012c021822b001a002c01580291c720014079818304e60b0c34686d30c7205446688c5d189230f409788b0830715dc2b785c9052a078c2d6835d09b105460ae845118aa315a079c169050a03ca002c011012202dc2e480f10b9a0b9c0218cf90052003402583430b9617b4064822b05a204b414f8a4502ba22dc07681e103be07fc2648273050a0b0c344868d0d161bec36986f10d4e) (ReplayFast.packedGroup 6 0x285a0c3c18705d1327623a8b5e993715cc20285ac9933243423c4c05837609aa26fc1dd0673137c26d83cf06712fb62988bec81db11c40764be9980a11bc5f44c9795ba118c5654c95834a0722649c531063a1f92648c53d0902158c23c4c098b7216f46044c8f8376319a62ec58f18b9323614f869305b12c962948a3c942f149c2948a16946b14a42928a348ac32c942b085670f19322e29884be826f05e409b4b0588d22c12623c471188d32160e081bf12652f6606f817717b1320e1d0840e896716842598582990307040df893898ff11dc2388bda98fb31f45fb8465122931f6230846912212ef653e846115052c962c28b24976f2ef42308467176d31ee130878c97f3161430d4bbd977a118c5fc4bd58b1616345ea4b2598ba0a6c2b28b24977306ec4de49df94d2019c4ef48fb950e11a446248c19182119c23488fa94cf036c70848c1977211ac48948bf917e299c23588c0917f119c23488be98f30fec01dc03b006e1032359c5890d6531ae15c8dc48df30914635456d837e15b232dc2610df2196a63bc47717ad19860df893a8643131c26083210cc131d64868c3498e705f43724c71836a1302637c69518db117c0844929925236ba635c17305b1319e130826a83cf079c161425981820962359c6b3058531961e2849897b30ae45ec4c6387a21262630c3c504a931762c4861a98b70bec1e5825498b300bc1b242f985f21c92494c2611251315e04b838098ab05ec0bb888c98a7301c5f584771855313e1c083c5075d215e42b88e8989b017c204840b05ea01b2623c475179d0c7e18f86508da30aac3684c45819a03a261fc5850b0e2a32573c58d15cd30f60098202980302746004c3b8216189a61cc5df0ba90a0614085a48c27147c3094c3789f2275a61ac595057211e2618c0db02160532617c1ad0bad1c262df85890e1130b61e68c018406005c1c04bed862e1f925ecc5fb0ec91b9e3738bc99bfa09c25b6c47717b12d6e36c82d8968b189c0d68278966b0adc5a149ed93da36ba597c37b0e4611e2595c1c709892c966fe826c964314fc37b4b1d82ce027a587c56b05512c2e15b850c90af05e442b46878b0e1a1a582c17b026d142e15e850b0c1b183423c46878b76147c34346378b7e18da343c4a30d0d2c0e2928c2095fb16e42dd8a9895cf108c30d4a8b8a4a14745454ae382f61b923f0c46b0fc1176605185d88f7702dc025412d8b9604b22e3c0a70b8d185e293861680d7007403546f58a3e1bd22f6c0d311c115be2ef8dd689c7014c2e08057190e37d4642805518f617b463c8c65191a15dc2b784e285b71704091801505b602741c0816f00091dce23084670f791d1e1be825507f60bd4206474580a60154313468f8b9e1902271c4d109c618b22a8c7470aa21d142e7851b00ae014434783790ee51a3e30b83970d1e1faa3bbc5b90b7a1f8a347c3d10d1e12623b9c5890a360a742dc88008ea3070410b468f8aa210ec21e87bb09fa1ff2320c43b093118760c5849e8aa3146c3a2855100ae0154320861d0cfa1da429987f48c83146c2dd85890c8115462dd858900ae0154347805700a201546de82150aa20a741bc83968e8b162428d805700aa1d1429887c50b76190433e87c88e8b1d142c4851b0fe216ec320805700aa19f43fa47458ee61d1429a84f70ea11dce28d805500a2070410b865d1bfa111c2c4826b0ace0b0a3a2c4f70e891d1e3a38777049a1dcc3ab4ad7881215cc2d647778eee1d1c3b987570a36015c0288055042a19641af867d0ef91dce29984f70ee52ad628e85270a4a2efa2cbc5970b1a164c6144aaf89ea2aba26cc5a1095613624c5c4eb09fe262a12fc0b904bd26265578ba309fe2622557c50109fa272a555c3631169075e0cd824103ad151e0578546954f119470c42f78b060bdc54fc4b300310b1618382c507b50e56233839494ff04fc03b4a7b841e0e022ecc01d0bb1038e0cd80e28dcb1b94247469785b2123c1f4869694a7036c2074a4582c6106c0774a3f9c22372a50ec24f05b101ae09980a300d518d622986348bb304cc2ec49f58ae6102a4d5c01d014626aa4f7c4bf044f15f4206412d844e19ec110812c866711f4199862883cf112413840e383ce038a3c2c785168127b637f866b0ec9138625584c089bb13842b884dc935704cc28a492b8a6a01cc1d7436f85e20dba494c6ff0cd609aa492c1bf04f1145628a806a924317ec5a047958b3e0a3c3ca456d84c215b248ec25105b11dfe3bf826a921f16742d6490d85aa240e22687248dab0abc36a42358956137a071c23501c5239e33a82d691c305b407a48df85da0d1c19648dd9206108c48948b5805222d22dbc02f0b6d236604e80970329235604b854a918f0e8445cc2f504b922de0a0811c916b02bc02348b1864600dc262414382860472105c10b06ce082a450c189093d1b1e1af866882731b1c09c484b8bc637c2401c02b00911fee21f8e148fef151404047e5895612fa3f0c52f00ce1f5e14e8379073512462e783af09221022287c4670a1e0e4a3dfc2af0a6a01cc11647a385720b5a3cfc03500f51d262c487488f3714cc310c4ab0c411e5e2ce87958bc216ba3a6c74d0f451e4e38b87930fae11d43f2479388de11dc3f7412b9a6634c40958cfa8f1b09b43c2c4490e0e16923c1c5330ba91e0621d84088eff)))) (q (q (ReplayFast.packedGroup 6 0x17042ea4079805201e275dc44f05ea00126a5c0390811341615e826505452de65bc8d4b1a0939f629884c69a030334068820e9923017473e4b7982663412584c13302523402559c37506011c8e5bc8b09057a2aca301c5bb0a3a1c8c1bd84811922156c30147238e460a742ac847883db3aec0f681e91add3aee6b081eb1abd3ae62bd8d0d801e011a682cd0d025234126a5c12f1a953ace4e38eb3139613944e84eb79396253c0e089389d6b06ec0de8a8c938f13fc27984eb138d3ace27b84ef18393ac606780e89d5f0ab40a54ead888a047a755c3c507d53aa604a809d07d53a9e21e849c9d4b13d444b4ea380ce209a750c2650549340e02a80531a053a7e71084a085c302ec1704e9d805a073c0e48e9b8a6612fa246c0ab09193a6605b81949d2f0f2c17d8340921b2c84128890c901f203c5b9885b02f223ba407c80f122e05dc449480f82fa05ec407454b99b6152a632cc650411196e2c4865a925b286427f892c8d9f15f4107447d88fa044451586ce933b36b420442898a3a149c4ce402785de009c14440078d56001a74ac16308262fda46fc3bf11bd3a4e1dc82f106593a46063815302210c1e1768347060d3a3e05a83c5073e01dc007825c9d133a2434947858b1a1e12746c0db0d411f9629987e48a1f149c2874e8b88ce0a7a268cd9709a23642744c60b1d0d1e36130878c9d0f098c152478d88621e320ebc533044e13120d7c1af040500460cd801103ad3a0e07e8e829d0b01cc11d461d8bc61872377c5310ddd185e23386169cdb14cc7364b4d8b722d3261fc589187d3a0e0aa8bf696b72d6c5a0425784ae027a740c463053539fe21d849c9cfb02fc72e4e7b954e18f631e8b408f1b037c3c64cc9999237aa73cc51d0a4e2f1a73bc2b7193139d602c805f075901e605780789ce712b418984be822f162c08b4e71855a062c0a74839856e20e2737c3fb07fe2882114c229000939b625781c5098139ae0b38a2084d309a45104e579cae2dfa0b5c16b028d250623389409cd307cc10946ad8d5a0b5a363c6c70971397e1318e5e9ccf0c741d74b4d8b7e16ec5a64e6386260ff42064d658bb63592730c5d1029d38ee02f8e3a9cbf0adc1524e0182363802380c5d50e02052a72dc1f30545171e01085c68c23004c3084e3b85ea00626ebc229095a0bd42624d5d8912176c2438d5c97ef03140774bd39c762782227c44f000917ee1fd8caa8b2f31fc5e9847517ed05a62fd826a822f165c6eb40d9822e05240b480d88d1316543444e57969e0ad457f4deb856e0b5a201c4030412083c12a811b1bd5395608c820e9c9b07cc6174e498ae60ce271bc5a11c72160a717ce2f1c6d390e15b8a9c9c8314bc10c442d83762d12213c42d084d38f60dd82789c7729340f98a969c73099c71c4283806a0a0a71cc2690031331e2c58cc69c6f2c3415e8ab69c6736b400c80e508150eae03983aa8c6f162431b4e1b986a386c23c4853856a214a66accd5110211dc43a4e3188ea11c44d14e2f8572386e15b8aa89c3311b439040cf819e03442c14dcd8b163732617c279056e30ba701c2b716413806201820e9be30f641eb8b809bd32eb423b8b929bcf178c0c5849c98b331640214145862a0f8420784990b9e0ebc0a2849a9bc715cc2044ddb87fa0c3c2044dd99112118c4384dd78b222f9a6e9ca3b03822a4a6a2c0eb1a8937462ca82b90a7a093c64c4dcd8b26165456c4903920611e217cc2b905f230d26e5c59d01e3177c0784dc78572180c5904dbf911a10ac5eb4dbd894a12e26dac4231b5f10c443b4d33979e11c45f24d3184c234c462e4ae78b0a2b9a698c41f0816036c6524a9f89622a7a67dcbf718fe306a67cc40d06061dfe3bf86f499bb11746fe827104d6036c2b58cdd081933de2378bee99e713dc4dc445b88b61a4a678c17d0a250aee15d83da8cb7163c32d4c77887e2e6a63acbf118ee304220cc2b90a7a31d2171c41905c611f24d2c4f7134933be27b89c4932f265c23189b08cc307043304ced82160522330c66113c533ae6238bfe99d3092c4864ce587ae1b9216cc24f05b1338e14f8ce18d26287266fcc4717ca11bc5ff4cdd860611fa66cc4f71375222e4458cd788de21fa66ac47119a711d44394b2f965e128c25c4cd18a7a12e251ac51d1469333e2de85bb17f5333605b814e9997381c664c6d904d918ae335862a998f16946da8478998b05f44124cc389fe254a06bc0d701ed330612889f693fb093c12689788d4b0f141be41cd839a1a92387c24f0e1d24c6128893092f714f461a493392f627f4128893292f7093c126897a997f16e42dd8c2a997b0f5c29e8556997709846524c098956130a16cc17d05b11b7e2dd8c5c8c7312ac36f461b8b7630222b3c639089209ac2b385650c3532e62ca8478996f09341094cb584c2163c13d4cb184960b52657c0db02e6053a385c05900be024c04d870a995b0f5c1ec8a589957110c2044ca9995220a42128a5a995310bc210882a994f10242e786c897172e2c416842b14e12e2e21884231055217e27e84ff127d217627e8a5e885b10c4211842d10b9109e213842b08662e2a213c85f084e21d2381c0970e0532962c48e029947119c230886a8c731c1c31c4ac988ce11845644c4f989e0eb2650c31d05ea0952639c42f18e52c9628e8b2484eb178413a4a178a3a) (q (ReplayFast.packedGroup 6 0x297c5738a5a827304e422a478593b6283450489eb08c21e145338a0a820b05e421281049e9305dc53a4d019a023c5a5c0c46508d62e02478c46311e13d1e46584691579184e0f9861297073d1c235846917053d1e47a846711e139ae708840b07fe39ac0a64f4594423aba473c2b502fa239c78846f98daa1be474e4f4394be119c52c4f3d855e3cf27a0c1f9116a053a46bc26111ad19e608586789e7f05ec48e492182ee037c49048a1813a3aa445046d18a6a1b4279ec53500e608ba79dc18b1d5d22c62dd85b917551e7e19188b1081901ee03d879f00621032798c54f05a9346668c8f308bff17fc2474e6b9cd6053a79cc52b1d012a662988a9893eb179c21e89f49e6f0ed41964f358a66370a6c0cd81099e36a2740c5bd1d013a7615780730a6a08c26a4c2af0a6630e269fc41b1a7d134e2698d489c0b074c13f49ef8a620c744f74ca7863210fc65385ac945f15cc21f8e0493bb28bc4ee4da789ea2c6258ec05b1639342623b8a0893c7278c279898893c72abc4c484f7131d23961ab8e248343068478346f380a2015c6844331866203ba301c53d0c05162e2c6858a8d67015402880571a35136621d840e89ab36b420644d38836104c6d341a18de61acc0d084d509a63a7226ac4d51c4e00b437981a109b2073a26ac6f30d66068426a8e9c919324e4127897e8d6700b40d08319039d07560ea88c911c919862dc86b2837b19844a881bd037e278a799c2c91b2534662138ba1084a219a1e4c53b07912c1602a80511a3119e658284690cf13cc6213887d172610bc5ed4d478822104c6a347478c960954780874691730f3445c4f2f8a4e287a796c3ff01d12a9e75e857d0ddd19d633a82d68c7b037c31e8aa69e5710bc084456d84a215b2794ce4316353c9e2558efa9d133a2416b48ef91b6037c42448d78a3a32920eac1d51193235c47782bd11913c961598af89e43037c7904f2393b209445bf48d7856e0ad446b4f2182ee332278fc07101d13c76292851d112908f6120823d1ad93c6e0da8b0a95b704a46f5458b8b1e162c56d4e959b9a166c57f4e698b2e302a0c3c2ad030d334628e8cd08807148c734436f8026100a0a2c43b02890a2e1dc836e818303041454d0d876a3432748c0ff1d29237e20888de9a0704a47484b2f80a2340a357c16d0d5d1d4628f8b2e8acf16242b3470f8a521c3a201c00b0805195629687508967119c32a426784ce12ca199c33317ed02c605886049e3316142c48a8094ff02c453f4e0d806e383278bc0e900721b0a1d3c4a10b9e0e9a0b7c16f19cd0f061a483c09e2b10f4772c5df0931323607380e5153d2a6618b83a68d2f05ec34b4a8588ce3b9253ac2511919253654c8a75129a11d45424f1386ce192a750cea11e17042c3234a97848a3bd2530c43f1c2d25367858a97129a3c2c54b80f114c13c46132871a9e1b10f42054ced81b633b2548c4ab0ddd25362ce894d09de2a42530cf0d14c13c3e294829a9e1b14044a64f0b89fe25326a2c42b1a8932de2948cb68a7714f429f8c26879330a429d8c2a875b14c41ba831107590a2e1e483ec817b02f40ca410581d60412137c26304dd06ae0d5828a9b8f10f46f946758cea09ea6dec5b91b8d15062a08dbc9e1339bc0a34ec78206141a091c3171cf9023e1048122810b10d436084590d461924196808f010a06025dcc3bf091210441968ec708692d6615a82bd16b11c4e1e2825c89e3040c24684f10a0d18ae25c87130545041606f81050c561d92538cbb914e13c1e01680489b8b16246e24f0582ee037c5ad4f0388d60b0a780c015001e03a277fca3107ae286277ec3e1075d2f465e8847517e506460b38190993f05ec64f8ae29df714cc2624ef98ae638120d3c1a7191d3bde0f98d04908f110c75e48458886102a1d5c53507550a1e2bf8571050d20e641c884505720af44234ef5855a0ba20b5c16f02d53bce1a181fe835706ac0f0433b81760cea72ec0c11cb93bc622283809caf02ec0254def86ba07fa686c3450bd50cc631486ab06610d661ac81fe86770d6c686833a96f30bec6e44b49801637ba59ac35700992be633f8e86954b32c436c8c0482572de4095485b966a2dd2391c72316920ad457c48538e460ae415b8aa4908b20e4429885a907320e44224e2f9c5e395a558cab1057a2c1a1e0c2ed07811a5e23486969077000c1964839907220ea777c2b705722a8a721c2b91c853bb605c804c9dd70adc7604aa782f62a9a774c5bb15cd3b9e2338ce49dcb0f5c2474e758a6239d22b0c0df0ac13b8e18c86c90f0139d618e8e748d1b10ec3464ee18876102a76fc05900ba173c2e8822e8e33118c38c4edd8a6a370a76dc51d0ffd1ba629486e88737019c1cd4cc984c6332276cc53310951c2e298870b062e39d2571c46915c50c8629883209daf10fc3654227863a089c3774ed5861e0dd411d4ed386e60822595c53306462caa059c22f016601da768c4af038a1bba767ce73189d3b362dd851d17f1240e15b89031bd53b2e234829e9d930adc7448dea990b087472c4bb987b2296a4eec947150606f44ee4a2f990a2ee45174ec78d461b02755c39f016a3aaa34ec6a30d393b1629285271761335641a81c1112d0c1e01283069117335444588929d87098c0f982a89d8316fc6e24ebf8a6613020c8c0b703213af618e84088bab) (ReplayFast.packedGroup 6 0x162c27984bb146a0f442c282a1070e1f844a68a6913be0e5c1b5874714f91f86478827d087616142c584f3146a12ec27f83d1019e262c65d80db0fc213624c5c58513d22bd456983030d8611dc56f48f18b1613cc25d8a35019e23c23f0c3030fc123c63a388f118ba297463a48f195ea2ba42388ade8b1709f44c588f10b15262e2c5827d07c22ad406785a309761b4c27f84f3115626644ae89a7139a11ac698847707f626ca456cad3085621023c6c0cd1e2d162e13e8505019e162c3cd81e1019e13ac27f895f137e22b43c6881c8a0b13cc27f8505131529762118d329317033c4c5827d062a13cc27f8a5d119e26f252ec0cf0b1613cc7668c0d13b7308c23a8be0931713cc4c588f693372ba45788ee915a5262e27988c1156a033c25d8c5d12df2bd4574847515a5242e06d86ca91ef2a0c5398475151d23c62998ee291df11a42328bf0919f1184234890b11862344466c6a101b627b245ec3150a6a38543658e1707fa0ffc78f8c4e8e8f192c1e2874690df0c541d74853988e31d2391c8530e4521b65eb8db11119217e2df85bb12dd21765e8847116d91e16233886c8e0f10c4233886e83933d5c0e446018c0211a42358aca8c03233423388ce8a5b10ec70b45058e0e26f225dc5b90b7630dc7a6447f915a11ac4cd43938b1a163c56a427d84fa262a141c31d0a0909f613e8f5f09563c1c75f427d959a13f406785a313c6324c141839311de14b445e82610b1e24a4300827d03d211fa1c9c4fd198613f47b08b83050613f4458858510ba12ec53282b90dd10a0e3c285a313c60e4c0c585e3159a0ab442f8283083e379a477c82914ba299452d826514911e1627e85a313c6324c4778e43159a3d0c5cf858f1a32110c2d28c7b0f0a1bfc06d81f30c1638446828bb691df13f47b088b1159a163c5fc88bd89fa13fc6a5842b13050e4e27e85a313c6324c4ed88bd072623da45eca5908d622f21c9c4fd0b46278c64989db159a23c41fd83930bc623bc20f8a671c2231944798ca1188a081a477c5a313c6324c478858f0b4a31ec37e8ea111dd276e27e8f6111620e4c2f18acd0b1e168c4f18bf9083e299c4ed8b839e9634245094a678956302420784090e62388c72449db8b0a13f445885a313c6324c181885d18c63d5242ec4fd116216147b082c30892323c69883fb1eb90e4e27e85a313c6324c5c18acd1ec222c42c282a105860e1c224885d1e96281c4ed8a0f141a0dac6338f63072521762c784fd0b46278c6498b831ec222c45fc85850586112442e81b514cd21762d189e319262e0c458858518120c0c5c4885d195a3d525c4c8b10b0a0b0c2248c8f1ea52b3627e8cc294cf319c5334a0b940e118c5054a5d94b2118c52e48f791ee11ac5c4428393da24a406d81b5029e3024141849e8c03180465a47e1926a272445587e1133127a64f48af111a22b343f0c5bb0fc13d8e0da8f629ecb042c0308eae9ec70c0c6044cc3819e330a7b0c51d0a52283a7afc5a313c52f0e1898e3283bb12ac0048e7303ba12fa25dc4fd149d101625d840493df0c446454235834208d2174c257031a0aac17442f3895608d4179833883c313fc0f046cf836a274a282c53113de39f407286ce841707cc761820b0a09137e2f18dc0835714742938bc2819f033c0d584df13163b8c346843b0b9e150c25083e514493d764c8898508ee260a7adc6211e9d0cde19b84da9a9713f440a49d3898615f420441e189d6252a0d5c4df09fe274a065cc8b13de15c42bf85770afa06ac06580f502e207824e9c4eb13a626fc23a89a8931713f44c544df819e168425584df0632352c2614f5989fe205a6a5c02d0086068472984da89bf033c78384c18956168400484c11812172c191831309be352a0eec33903ba12ac1918d4a9eaf002c19184c78d9e131a7aac9db14b21f8445e46cf9ce6002425f857d0aee15c436742878c9e12fa0f0c4af03c20a1a202c4050b053d4e4c18423130d131e00484c709823d46191864e9e9f3c1c09084c68d930c743648ebc93bf277c4614ed3861a38ca745c52b1d15352e6d68e36989b0c6c015840e938f23cc626496d8afa323420548f39a96102a367ce0d0819033e27980ce8cbf160471c865186361942067c9c709fe269c27f865f139a033c23b89b2819f168c4f188f30b42170421d8e111e2e033436780ce8db309e436c865686df10ec1b7830d0d85197e27f89cd0b46278c479865f0876379a32fc4ff12fa206c4d3842b0cbe25b21b7c43b0b820fec1b7826701ce38ca32fc2b70cbd0dde1048ed30c3a0ddc63048f39e9e23ca1b7c5c107f6099c206831b062a0c341b780189e9f13fc4d384ff08ea2732798c31f1dcf039400c4cc78a4e3b9a383c423134d197e32f8707089a3cc46634e1f8b72387a7a6c5b90b76308a5c0cae7134d152672882ca866f0cdc2a442c7858e027a479c4ff137923c65c088f111e53ca61228f28973f2e7c2338b849e530acc5ac4ef58eca25320a5c0730295099613282bd1dea1c6a750c2bd1c8e3a8277ac6770c163a82721cb1508ce2c425acc5e303163bd2563c71f0d9914b62968aad0a5a2d64580452d9e520ad47218ac6820b0414452447f902a03ac4c1410592a624fc40a810513051176251852d0d021a0c22e815106f611fc32a838b09cd3d2e45889db14160fec6984a679162))) (q (ReplayFast.packedGroup 6 0x193640684691121192e72a809e8c032fbc45180eb15fd168e2d1880c8bef192c44544a187ca12822c0c4cd099635fa180c58106010ad659f8b73056a2bba059c0b3045512ee6d584ba8b8705e40bb8b708b4b149c2928bc08b4722440bd88588b2f13f4752458d8bbe16c22c2c5bd0b7e2cca2bfcc1708ea2faa2b3c72f17fd15862b0856709ca337a2b3c85d17d115862b084e518e9158642e8c148aa7165c67d8cf71cd10df62e085cb000a3aec1be45059a86364c13b8d7889ab019c72044b18962261a0d9c5f7036512ee5c383d7174111f640f847d12c112c623a8990895321f444484771145109e2138d1888ff102473a8dac884f109c23f44a7894e13342678da0894f35d42658d7c86fb0ebc1be447f88fe10bc210887c88ff22442148bda860315fc180447d81d626b2239c0eb15d902d62e0878280eb089c73a831d0a62398c627803309aa3b4403a8097016a0e046fd44319cbe2b6c5a044239592325a20ec227063a3b440e384d487ff017402c822e87eb14cc2f28dc283c7005c0f143f1849a27e21e8c2bf1d390e9e18e892a872f0c642214393840608ba1b2c04b116a200c666433d81ce03943274337844e1bbc07380e51cea193a197c0db10890c864958e3b075503662a28da481ab03dc07c80d501b101c60388c5510ae2dba185c33d05fa1022150c58d1d290a361908289895a27ba13fc0530de500fe2dd8710802300fc008427d82be11f2120c5311d9d009e02b8026846b16fc3a4407191d2202c0be89128073003c0388039189d07663258255013a047432341c9857a3c420d5c18b1ce20334757419b9c321b32003c007035609f427f819b09d60a24067831908763b8c36189d3127a204c298895712b206d44aa842b08c6159a0d5c19b000e13ac06781c9050606ac0ec8aeb159e2bdc1c984671d9907660d5819b03920a0c13e831909d613fc1448007019e30240da893d12b6255423385668357066c13e831909d613fc1448007019e107c5c589d30d8606d44ac895b08c2108a0cdc00709fe13cc067895c800f001c0d584ba800f07640d584ff09d613cc13e82350482066c18a8007111a20bc23089ed1d1a220a003c27d09e613ac27f81ab03b208d40cd83150b1e09042d286fd0d7e0d0c2d1827f08c20a3400380db13da1b4a003c0eb08c2163c20686a107e22ef45fd87db0fb2196c20e892913da11cc25484a7065e008c06e8006851b29cc4668bce833709040cd87851119066e2c785a50dfa161413f846717622efc53487c30f82066a13fc58f0b4a1bf42c28a830fce1fa46068bd70337098449489ed004603740cd42419b6a36fa11ac1ab09e607240ec858f046a16945fc8ecd0e0a154c55a8a35151630341f4848f055e01cc65789ec846b07640d584f304fa2e2c11a83971b7e10c478e4235835607642798ab50b0a0a7c37f886d15ce36ba0ecc27d087606ac27f84f3019e0a842d1881b052a35144d3419b8cda03ac38d827f033609040ec864d050a129c1fa828c83c312c419a830b08022aca0d5c4ff09d609f4144823503560c6460481b503c216ec2e184231299078613e81ab06322fb427584ff051208d40f0841f17161b0c1e889970862328a0f0c27d09d613fc144823503560c6460481b517da24a43788941128d06ae13e84eb09fe0a2411a80cf137e06ac0f0831905061b3c3838364851314744e78bed051108d613e83a7095610ec18c868d1df21e6c4e98731066e08d21d3c4ff09d609f406785a308760a54150881d1a8a26a21c3c5cf0ba208aa1b2c9ed1252036c0da840d0afa130a150c0f70bd20ffc20541c9839207840e481ab04fa168c36984ab08761a3470e8ef9189a3ac20e4c1ab039209f42d18601054206ac13e843b039231341b284ff09e611fc1c3436588760c543658e1706ca37d42a183a6854309f406785a309d613fc1508eb3139e257c18c85bb0a3a0f42150c4f309fe06ac13e843b189a033c23f881b0a0a269c2b0842b054115864688841115a1582300ceb30d1e3b8a282cab5117a28d223fc43b0d1a12ac70e8ef91d610a8642f8c5c835706ac4a6851d0b7609f40e48505115622fc27f894715ce250a0d5c4ff09d6072413e80cf0c020a84455847f03561d1a300c2a104fa0c6425584c3036a2fb43cd8a1709fe1804211c27d063213fc067842312b61b244e044238ace108c2188f588543033c13e84f3118222543f086df11ba0a8244ac4f30a3a230c60646df93361b7c1cb841f1c2e333a36fc56113361b7c44a48c389e614744ed48c1819e09f427987e109fe2ad44e489bd0b762e02455c3190a6238b41d746018632033c5f68c090c0206d4494841f0d86229a3f0c7e111811d1e18c86cf92be273c364c5bb07a1162e29886c88543246436f88d083930a8413e86cf062e322c25781230a62162c0e446cf8d9e1d1c27f88a79156229c23188a8915711ac23289948d9f162c50b82a10e8e186c13e83190d9e0f4427f894312a211dc4a246cf89fe033c4ab895908ee258a1e8c585058631741308449083e1b3c13542a18b1609f40678a35097613cc15083e107a21f863f088c308d22a0a3f0c7e1062a22ac3658e1701b627b447788dc91571f8420f88cf13da223406f89128fc32ba423488d087a325bc47b839798ba107c4858cba854313cc27f82a1070f22ac23589988543) (q (ReplayFast.packedGroup 6 0x8ac3498e1281032a4c0408b77056e0834122811704f230bc2868dfd03de042c3678bc5098e1efc29d4117841a02045bb84c7022e14ee1278a3a822f08340da82451d3a045a106c08116ee0adc16a844d0419045e0408b77056e131c15787d9022e11342258deb09bf05cc420411781022ddc15b87250a76045a106c58901022ddc15b85bf05aa1b6434981b50cd6182c5a085d71d0e036c0f7810b09be0b0c1068a3b0ff22f142908c268ff33cf426344df83de06d426384df1e7a374c1138c1c89bf2f1423184de8fb32f140408b77056e2a4c3348dfd1c8e3a1c08586cf952616242938e8109bf191c60144c781022ddc15b8a93123e248444d43c9856e01cc1e486930cd6182c5a08c311d0d0f266f5865702e609140a58e9d02163c6a1d6c4491081045e08b8478841714a4105427b863a14c4263861111b9082e64781bb0cde05443ec41ad8b2a09ea040c997133202040d68a3b18262d1c5498b410cd2391c337837b04c616fc65284611806309c1e4820a835b02046098999132e2d1c3678a9304c616fc3fc8ca508c222b460183ad035902064cb8081035b307427b89d081031b3c5498c27035a28ec2998080835b1b3c5a38b41035a262a040c4df0a8a0f240408c5f059e2d624ccc51d184d265e36780db055a265c60186a10fce38424cbcbe708ee30a2367c997178a149c5a38a9304c61b3c48f85bf1331266e0dd8cb6932f2d1c613899714762a4c0cd89d0932f247c5498b4704c6309c2df82ab0a6a14744cb8999994a037c44d499788d2119460987471805084e15b82129317098c0f98ec30546042c1598b5903160ab41678148930716e463547b7937a11d44d347b5800e38ba269cd4709a51e5e3288ee68e3705e4234848e8bdf00342f746c7800e0f2235bc64f19151a56228827c8c1b3adc3068eb519022782306c9cb1d6a28da1bec00f116a011c04b80bb1c520df22abc47702c914e638d846d0d2a1ab226dc47502c912162ce85ae871f098415c8cca867312ac2ce8e2706710b0629181f30d8e2d020b2c165171e13bc4c1428f837e25020b2c98302ca13dc5c6419b849a05820b2ca5b09562e540cd8a091d7e260c0da8165051e2e4c3ca8b5112822c4a147c0cf02c9066e5ca898302ca296c12681bb09fe2e4c3ca8b510db22c4a0b2c19b0a721edc3da88b115760a3c50485291306093452d85890376323c3378669089205442fe8db304322e542ca84790586155c1608165076e0e3c24280a70d6d0a3e4c18533095612fc73684ff172616740ef82f284f73bdc15e860c8337260c4c58b511722296c00384f717262e343cb828f0b3a12ac55d84db172a09840e9819b057a2c4a0cdc595033609ea4c5cb9114b609445ca84f7171a12ac589894102c206d475f8a0882c306ec20181611c7925be15c8ce912f5244e489897d049a27fa218c44d0892112c21841c5838e071400c49618522167c14c495f925e363a1d7c5cf075d256e4be817d1379255e2e885cf04b60b74673822e90a7323420640f981f2214c5f2495580c23cea4a0c2510db10eb603983ad07f610747688f30927b178c0c74937836a08d20f3c58903cd24d621d86ca9077209c0f988508acf198c351841b077e20ec52240f990a6159a048c0f701f2002c048492f8826104469e4225844a096a1f8c3f1125e093c4bb43f184a20fc2109c24b042502f60a780bd029916362cf858c92571744730814d02ce3a62494ccd5104d24661df8d74922709441278934921712bc478878091f30c6419e84be91ef10fc70748f59cda00640e3828c8d931b2447a44af8a6612bc0e284c491e315f45958dac8da3170436840bd82ce02f2477c31d03ad14b6232846b17fa14b45e048e98a522782468c3fb11a1237618e8e7c91a3170463c8c94919f3d4419e48cd9e121032464c9c313b211d44d648c38b0e3a2a460c94d037e25340e08936917f19bc33481511c8e08647b28e86917b043454048ad9826119c5e2457f8afe30aa455cc1b08ce2f2a44ac53d129911760f9845d1d85222e05d83ae84e709cc1d4486d9da6267242ece151e5a1b2a42bc66b0c162102422c3151df921065a08ced1d0d192e1fd864a87270c541c9464187c219021c9c2ab0bc636ec3c040b381660e4a409c5b90535202e292852714d111fe18e847e8fd328bc65340cb863a032a105c5230415077631081dc85d3024c174413988ca04e23f3c3611e8113063c284c088bb070422e47e19a023842325c71d06ee192a3ecc24d04311f0e29984e0816b0abc05a40b3806202ca19ec57d067a1032002cdd7000906ae0c581ab1e891f065958bc283af3bec19e81d68f0b0c646044749817208c20eccf0103b102ce10180b28e8f178c2ea41ed9bee07b2199c1630665116e22d88c88e6313dc40f44a18942200a116c09d04a9007e716801f04591c46444836b10e1116e12887108427084c22d8cb08423116c108472f89ee2752388c24d14051c1e4b884f716851a6e34d891108c623f234dc46b08ca2ed203ac69b00e912862a184a100851c16294852714311bfe12882808dfb248c2348c168de7147458146f1917611a451846df923611a460746cf923e11ac5e243a38b0e0e8a364c3d907aa23e235fc3d715c51a3e0be81771229196e29582c2856b0ad47778ab08b87170c32d817d1229196e42c85c311d9) (ReplayFast.packedGroup 6 0xd8c6ba8bb91af5009e03e8d3b075634d401380c3018e23846a6402780fa34ec0568d6f03fa357c04580831c4235cc0ac80451aee0eac69a8021064201746b6823d047e06746b88d7d004e177406082d300b601642418b090301017603e8d3b015a35bc7108d73008a35dc1d58d35004201740698d7d048635c40b881151aea03840e68d7b1556344c1c5806b0bf20f02070c3ab1a6a049c0998c851a25034e0228d7707760eac69a8e5d018205b42418d4d02521a52056c321046e08cc11c8d711ada35f402e85dc80fb38846b9844f1a2622d41d58d35018a01146bb83bb00420d0c1ad807d1ae9027e1d58d35008a35dc0108d3b018a22d404f8d12814f049c0778604813f0e2c4d54085875634d409980a680ff028c03bc8b51a25011603b8d1300fe35441d58d350266029c170804480ef01dc6ba8def008901de042839f1af201dc6b98345076a01fc6a880ab07060eac69a8021013e0564245818107b604a435d8d4d1c6a0c44686408580fe354401080851af202ac04f8159091606040938546813f011404f8def1ae9027e03b8d730c9238d403f8d51008a0eac6868311057502161f5804480ff0f4402283ab1a6a01fc6a6812f05c2029a03fc0771ae60eac69a802100fe34ec0628085013e35d448c8a45083618a435583490bd5027e1ac8044810b01fc69d83ab1a6a031403b8d7300420c846bc80851aea0f2c58e4085868a0ed403eca45083618a435585ea80ef01141d58d3500ee344c03e80a7026607e46a8407f81a6213a03ec39d008901de01a8321032e01161d583091a2601dc0228d7307420382022c07f024e01dc17d83cb00fa35340af83ab1a6a031c1848d131af600842838619008a0444222825d073e35e4278808480ef0c2468980291af60eac69a83211aea104404f807707060e7c1d08d791ae6343434e8306813f35ec6ba841112320eac69a807d1a9a031c1848d130042049c0e68d73074228fc6bc848704fa111445c84a709ba21e2042c1131aa101f61758d790612344c6bd8367075634d4010848700fa01fc09f8d5102b2021405581810c92189422c8e911a7605b404f8d730742131c1738254813f02ac243802102b20604324845900be0d9c190834f05ce027a03fc3091a260eac641854680fb0c2468982eb1af235ec24383b70042049c2a38383074235cc1a7807d07b61aec22c8007087101f61758d791af60c24689812706ce151c1d08d73069e0eac69a80250706396424383b70216008403f807d015602b46a88d6f062e08741118d3b1ada357c209819d06660fbc09c42eb86620eac70840858912008417582f505f635cc6ba834708220212198c3091a260e7c1e28d7b00423a3c4638dcf04ba04fc6b98d7505d635441a38bb886130cc41848d5086630cc417d8dc9066206446b983cb1af60eac69a8d79014e0e34093812f1a9a0c5c69d841309250cc61d983ab06860cc451f840e866335d46bd83ab1a6a00846bc80a7024e0c5c69d8487082a03141da81630ace0cc436084eb086d0c5e6f0868b1bb90c261d58d351af600840518159026612240538181147e19246b98e3511be0e02173c4871aee00841e583091ae9029e1d58d35062e114c1908b35014d03867088dce814f35e424b8d7b014e131c1d58d35003a00846ba80e10c3e0b9c20884870869131e1a58ef31ae9029e6bc80a7075634d400e80211aee0e2428a44978b6e114e6bc83ab1a6a00740108d730b8e182422980e1075634d418bc0c5018e0c5a1cec39d07d5124e1d58d3500420c840b18bf70c462c74303806b1aa1113e1d58d35018a04cc00e80210bea3a0a1f5c3c506420d8c1f5438196f235d20e6c8df039a141a188c41b06210cb61ae804a8613104421a419186422cd2077c38307420e041ed40038d46198c196800301dd00860108d7905c2113c6a881910a8634d2068c0e901a210220c8c0211af2388452940219c5a00846b983210395008619080210686012a010cd13092600b40158d5f1a6a12dc1c68021076e0c241c680a7089e354430486bb0b8e0f6c093812f090606446a6444f8642113c69d80fd144a34d2249c3210085113e2f683ab1a6a040c1eecd7b057716dc6b98d4d1a6a04a41d9834306c60d746bc89190156122c15d83d19c5a344a1d9c32100950eae1908a2485770e3415d85c6874f001c40f4381876635da190c321017235ba190c0bb0aaa35e218bcd4d062317b469d42ff80e614d442242df8b320ae429f8c98851b14f42e282a30c56112c2b1828c8553100c3ac865c851b1c94366414d829a07bc61d414b968219a47238263055e3cf474e81ef048a0aa45ad810b02e6052a144c71f02e6215a05fc4a30b8a1d442b2862a812715dc29984bf062e22d42e68eed0ec1005e00b86d5055e052c066805b051a005c36a82af0296033402d82890389005e04980bf002e0054007831106423a1424982ff081102fe0498073055e14cc1d383dd092e0b7c22740938126236405f8289070102fe1d580bf098d0e0638583d101262364700838087a3024c0e283d081373004514409381261434477409380be024c04d871d098d143614482af11ea032436a80cd0295131e1d58e85062e0fb2040c081168d0eb629386be84570dac3014081810230a2106c5890b7e149c79785130586391c0b983ac822f143474381b50c16))))) (q (q (q (ReplayFast.packedGroup 6 0x16742cf81e5036507c61d381f110362084109820081c716e414f871f0d260a6c23682b913060b5c12980e2842707c440d859d09ca2072100c201103211d440b420189ea03c408241f7968202aa0f8c3a703e21fa408284ed103a07d62ce85e683e3205c40c8475104104462ef81108137170404d41dd8632242a0cec46b033906462f18190839b39d420e40cb9926032a0dec02b0941069e2d081dc833b14bc1cd41998a5219120cbc4670e19064604a82e8826f037c2348136820b0414077c99112ca059449f80ef02ce06440b9818b12ea332406d86b908ee26120c8c1670322177c24e4191887a059a0c0c06f1a8105c6164816d8b820df411440ef81de0416258816481df20544c880ef12ea2294082895317b224fa082c15b02cd03be077899102ce10f426d898681df059c7078953127e229440a8775089204144c388a5127e16240b388b1131a147416180ef08ca2612082c1671c1e04120b3c007131d057e19c8e230a6639ca0acc15712a6056427f8ac482b320f44a988b102b2057c0b3816d02e2232c06f80f303022792079c09301e506062c48f0f03762f220b8c01713ca05c454e416d953a05b400b89e502e3066c561416d9e8e10f42c5416792a620f40ac815f052212142778ac082bf162445885e10bbe2ab455e817d123a1a4c0af829f05063d1a0afc51d1585056655c8527107a22c40ac88cb01be11ac65282631539056655c895302b227940dd815f0bce371c21e8de712c1058e06d89f482bf149c55e8467046a2a720acc5331e9d055e0ab8159157d055e5d2815710c22e9458b826502c903be077864682bb3c440b2415982ba0562013c251004d05665ce84db1749038e1308c350cc237e41e1815901c505760678ba302b7167c2f341578aae2e5a052c59d05e6130a032c94709ee2a0c0528a870a020192052c4ff128d01963f48a5e80c70dac290810d1cf62be45a081570cde19a4338837b1bfe391c1bf8db70c4e04ec2b483f707f207d40fb806500c612041e18664804b0704251852304c607cc13c8b450efe19bc334802502a20dec7238655080612e427385d7014a04bc1c58243077a057471f414d862a0f8421d8641075e19ec24d4127849a093c4c0411f916a012c090888a822725ac0af812712d62c1c128815f1546044c59c82df167d04564b5811f022a2cda08fc15b029a1fa459e411582be056c27c8b3d022a09d408f415f819e2cf40ad815f0fd22cda0afc4f712d5056e58a850112d5053627f896a824f2cdc08fcaa3160e0ad42b68a4a82272a8c58384ab167e2cec4bd896f0e3e27c433581131d7d04562728b38822706d46338a4a8223178415a40ef8d7210f43c640e1970a2c44503819b14b1035e593885101d62aa206ac0070101034e3358693123a26e2063c47317b5030e1bd86128183001c21f887d0876224423a88a281630fec10786a118f23112055c0ab106a13fc40840ab816220bc3f480ab105213b441840b189ee2042056c2511dd502ae2ce85e7105a20ac23a8836814f0c64346843b006f00dc068409f9bd22e62045c711113d02160f98212810712b4262407f90e23a8c406407d837a273451c81bb151d01de5bf8c1b02f6249a037c5e901ae0352035c1f3051a1bea02ec2b3152d016601880cd028203a2022c2af00e6053479e40358a7e234a014c589034d009e15b853d0b263262010c02113c6033c14980cf04b613fc279897d12ba244c2c7881b134e10ac6c682810876256a010c25b011a116c30682991ac1000e001819100420eac207402180060c841964003804e35442f98d751a76106c00183ab1a6a34ec06280451aee35d417883b90082009c6a8805700423a4c01486231c56181c1458371088a11446a68035024e04fc689801d00de0a14102819903e208046b64035804e35440b383431692047a014cd751a760eac69a80c500b100861d58d35018a00843548ded1489000e69d80451aee35d41c180351af201746b9838b1a260eac69a80c5008a35dc1dc80271aa20084014854714fe37940938d4d1af6056c1a384150a0e000c30c405d9a7635d40b180271aa207e46bd8415075634d40228d7700422fdc31486ab069a3a4a01ac383008a35dc0138d5107120e146898d73006a02c453f81271a9a056c1d58d35018a01146bb805d0c4628ac228811080bb0eac69a80c51aea01660108a44804f0164013808500ed01660138d79091602ac0228d7707760eac69a834300b235cc01282ef070a0b1202cc05906ae35d202cc343004e02146898d79091602ac0ac80451aee008419082f100b235cc1b08d7b08223cdc3548e3505a61aec053848c80b301146bb82f1004e35e424580ab07760e141ed86bb00ba38d479b402780b20d8c01083ab1a6a01146bb81591c4235cc013848300d6344c555805880d70e2c2ec402780b2009c0228d77075634d41dd815900ae0c841f383ed07060f1c6ba804100fe20cc303806b1556344a02ccd7b1c4235cc0228d77075634d402c8d4d0106027c03e835102c9020e0228d771c4235cc177802106860d6c5dc8d7480fb05b40228cb308221b6c6ba83c70af60cfc17e86e1041209a202cc0c70252114476386351a05009e190802700b2017475c8d7480bb0eac208831107b901661ad83631aea10446bd4027808a35dc7108d7305de0084013834306b6) (q (ReplayFast.packedGroup 6 0x21e2c3865a809f000402b8055009e021c3a082fb0111021e029805700aa11a404386150c7e18ec1bd8e470cfa0a9c3ce4087826e014c02a87870f5e147405f404f809e021a044c001026e014c02a8739054e1cea027c05700aa19f4376844b0002014c04482a7009e1ce2044c137027d013e02b80550cfa1bb4225841700a60144153876b047e05dc0274087860e050c3f5404f81be04d2016c43b10d9000600087a100020c4417e4001826e021c0004019849e0b7a000c02d0002014c02a804f00320a9c15b860b0d260b546f5808904961d9c0be872881131d4c70387268033014c02a80190ed1013e00081150eb6014402a823f0ed61d2c0be824b0376084435e402d80021d743c3805300aa1db45a281bb0e9d00663be842d0ea9000604d80af013209fc028805700aa346c0008d270a3205ba000c0570132014405780011a5e00640274001815e014402b809904fe1cb4693809b00321abc67f8205025a106c2098d2b1a5a183c694854d00021f9407c400180a2015c02a8d1b0002022426484d71a2a09dc25b81db1a22392c10d86671a4207ac0928d0f005a02dc2f8409b803202bc04c805100ae09fc3578cff0e5a349c04d83cf03a234aa04dc05700a2013c69740998032026c04e83cd059602640c4409b803202bc04d8b2f00a201543968d17043e1efc16e8198843f01540288b2f0d5e33f46e78b0503a3106c09641999442005406682bf0daa09720c4c0af165e1cb402880af00aa347400c804f1a2d026e00c8c2d01360b2c04cc099003202bc02980511a16013c683409b80323002027c5db025a1fb423787e2803302bc157804f0136005c29a8a611daa0fec323831f0236006417880bd01b606240cc879909ea1e220ccc227061201920c4c7a5030b089c3be412d8f521f4c15b878e8137026c096413f8f0e1d143b640bf8c6e1db2057c05300ae015405f8073013702bc04d412d80a6015c02a80bf8f5a1fac3f6867d0dda112c1538114815f014c02b805100aa12cc3588e47015e1e743d782a7100102be02b805109661ac41af8e470a4e014c02a80af09ce2c3c3d2409b80a6015c02a87a70f921f1433e86ed08960a9c3c54087826e014c02b805503120abc0438c390136088405f8d4f087a04fa05fc0870bbe3b7405f86a50932110445a40bf810e0abc61c80bf030a04b435c40bf8bbe127424f84411d55026e2ef80871dba352402b805100aa026c59786b318b62c142f68cfd08361ea43e6878f0fa61f3c15b86030a7a02fa04dc43d0136015c02882af010e30e410f8d210bbe127424c81851922153c697409b8136177c0438edd1e2a1a946308401041d026e2ef809908ae3c340fd8ea681333004619408780ae014402a84e3010e310404d8c48810f138c04c8e650406138c043805503a231a20c4c137031104fe2ef813f093906260cc84410bbe3b9424e83df009e06220ccc05300a20154196876d0eae1dac0cc86591c8e0a9c3be432d887a0cc419687890bbe13b4487862c86631d7c3ad822701b61ae43b184770ed10cb6029805100aa1d145a28683037605440cc874e826f04dc1838321887a034204dcc3d01350c46341837b00aa201c02b867d0ff90bf63a28778826f0bf41888137100e0bf4188813708e21f7a09bc13708de11c43e94317887e0342113c67f0e8904de395877101a217840298055087e1ee43c88745168a1a043418685036a37f41bc837b06fe2d0409b80db0e7e0c5c11387dd0d4e1f6a18bc05700a21ef43b983d3072a1544181869f1b810c4617e87cb0faa11dc3f642fd860e034417e843f0f1214043a542fd85fa0c44029805700aa1d145a286810d0606d46fe837906f62d0430b80db062e19f435387c9044e1fd218bc1b50f8a1b4411388c10fe10bf602b805500ca1fb417e87ea86231df4184c4750edd0c1e02b8055100e1de43fe87a105fb1d1417dc6c50d0502be02b805100aa12cc339867c808f07e402380af029d0be629a803885e722f452642f190f608c20e7c03b039d0bbe45a8749008d0ba62e185a285cf165c10942cf85863294224826304e225c40dd89f285431bcc73c80171649061e6e682a117dd034617380d10bc2383c64d840b11e6072c1678e4f030d0346174840f01a20ba63f082e90bc2048448787e90ac10bae20780d180560342174c9f50bc206f2173c5e115ad0b5e21783d90e350b4e0bc8f2a858b0ab41b242bb8f6e273215ac24d09a90a4e4b085e685170c744f142859c421022140c4f3010109f6082824d198109d629a80731bb6313a134c4f70209095606d81cc82533a1c0948b4084a711042ef82438b5a25842da4037863a01d401b8aa6847f08dc111884d0fd207c411ec501042508de42884ff03e108a6060844281a30344207421390ca07c41098823049a02ac0b088488427084c1148795046e07c410984ef10c6057c3e14237843a07c2114c1f1045213bc431422990aa07c412888690446055c3e181b501561b64424422389ee07c210ec4f702ad02162918084814b12ac0524213800e219a100c2bd197106ce0a181b31342265423b89928367050c23189bb114e26dc29e8463087a177c6f3849d12f205cc17c815b12b1050e35c85df087a06f208cc6b9087a1b0c1fd8647023222dc2ef8143027a1c0406688f30e2e170479a83130c9e12f471985e70aea) (ReplayFast.packedGroup 6 0xa40428b550ba6173c2e5878313ee041413e8161160102162e9809f0b9609a40ab85310b9e1e0c07780e108ce11ac0428a0d116604645054085820a174c04f85cb04d2055c07780e108ce056429885cf0f0600a40dd816f010903862e985cf0b9609a40ab87830a62038408240ef82b2174c2e5826902ae00a42e787830a62162428d88b105861134082827d015a24740b9815f03e6043407741f38ba6173c2e5878313d5057e2e985cb04d2055c01485cf0f06162428d88b1058611340ac8105123a05cc056827d053a17f429880e1021a283c65e8a0c821b162428d85d311620a740a881bb021a08640f3806101b6053c46d415d9c0610c43924099856e02647014085941a2e7c5a980851c85022e075897b1c321a22014c0290a66022a014c105005208440ae81f302ae2b0c50784ef04c2323c5d386690cda084c04f816502be03ac2cd8e05014907ce10b84b50a6d05764a68029805214f40acc10503e614cc10e4029820a13dc0828213005208442e985cf0b96055c0ac878303e6080415e872108da057210bc531043900a60828211013e03442e985cf0b96146c27b81570f0614c421e88b1153a29244f58e43005108463ca809e83ef35946b541f39756299458d819b1425027e003809e83b739d40bfced111e2211a071c5891b7a038a04fcbad02ca027c5ab8b19020a009c5d441678a4e3c0a04fcb19013e284453181671751027e4f1817f17423b642e0809e82cf066c0b341d18b2a0af442b8ac6833b0abc1e44199815204d20c4c44307ce12ec2138da2830b3c04731418389a605542c08d8082ff059423a8bac82b30564521416f8526371a0aac16f02aa2f7a0b7c0d5135214043f4816482ab13dc4d441438a5206ec11a413f85520452041c313010504ee1fe81828127024c76c41399e0e048426240638a62399a000c00100c5038e00080e2826f000417140118002004209ac0010cc903be07080ee82632f1c50c81f3163d049e0938a0504a224ea097c5250b0e3d22096c00705d1049629e8e1e800b14cc0498004821b06ec15a40f993f633145134045808a382437c40bf93fa24c44fd409b800e302c04d8c76813b001c605809b173633643f48bfe813714044dd40698a5205ec04d403d800205540628e83007a188c31286070c9201a4123817e81170874082408988ea26fa03fc4ef1371015e2ca850a8073178c73f403789523c4c0128891006e21c444f85bb01561624254850f060608a43614037813a227c0558037002e02fa01bc89f0a3a00942dd80ab0b12193403a80370586036c0608449042609c427681b515220202012c4a90b82022442c85e3004a0aac3c1809c804b3c2c01c802500fe209c438880d08d602ac2c4889f0a4216ec16184170d6a0de409d80db07f61034770830304260f540ce4039811221642f18039095202d41fd820f0156209c44f810b047e20ec761868302a2266c40f40518bc622840d540398072036c44b808910b20094438889f01561cd425483fb06ee3954028810b047e117441382571e4a2d62028c647095100e644b808910b20ab40c58149021639c4030802510e204b443e803907f63b8427a82128073227c43885211112376404583f3073218c46db40258002227c05587330072014441380f9112e009402b40f98112216407c8039055a178c0c785770ddd015e055808910b200e40288827113e24a4138823f107619bc334826302a2391c2018f290545014600b82ff13c500e611b8057101a03e444f80ab0072209c41d88a3021a0494337866902a20dec72380511d8602040988a910caa225a092c05703ed043644f85230e1202aa01cc535011221641558057101a03e42f183931b72175416d8889021a314401c82ee80af036c03a805705cd03e611b80ab04c6022442c85e3025e0aac07c8dbb026e036c44f8125112e06d467c40f9836a02ac09a86e3089203e209bc237011221642f1812f055602ac0da889f024a225c137866f06d204d46dd86f506061e041734135824a225c44f81b50dea0c0c438830510ce030436184a8825f0494046412d86060c1426c8866804b009411f4125836a049409a866f0cd237f40a88e47046e227c28e808910b2178c0558589025e0aac12a85330baa04b2097c0ab04c6227c0448859104e20ec2018ec31cb6085c12282b3025e2d644064135836a03e40554125836a02ac5e4808910b204941558533026a024c49e41358156022442c85e30baa227c28e8589025b37640964125824a08da096c81311450496413865d113e06d4201824d103d03e613c823e817f209c11f819b103d022604488a2815f036c022409d8e62225a044c089046d026e7658ce08113022440f40998512240a044c0ab056e098c55288271282243414781b50102225c79383190479015e06086ca80ab29ac462806713c1014e373848080a3148c2a04001800e0002027ce090cad000602a80010e8604dc3d9804f0fc6014c02b80510fa60fcc09c81770e6d0156027809b0dda112c09b805300aa02243d582a70f21022602780890eee026c37583b101320d7c029805708ca11542ae851d143d026e027805700aa19f404cc7dd08ee1f3a044c04f00021cfc23b873c809f013c3d28001009e1d0c027830701121fb435c80db0309022602780890c2a18ec7238745009e1df2044c1370f65))) (q (ReplayFast.packedGroup 6 0x15cc2d94031800e018c2a980310b9e1902018c935108a00c421d885d028a027204fc0070c190276003855300c7018c5f68e170876026e003808309ee2322041cc0f17c611d46124063862a3acc0918283016100ce00389ac80570c5401580330106018c010843f05d500ae041802b0fd20a64065402b80c600ac04183e300423b5c0738042810700ac1f088f70106385c04d408385c200aa019c3150246020c63c80330481020e73a8063062a184435b406380560b8418a86cb1c2e09d417c885c805700ac29a8e2d10dd00ae18a802b0b821c5c35083fb14c205340318bed03c2099c3cb8b4d07f61a84067820906ce30fc51a80db0c1a020c3838271059e19bc37886fd01861b7a041c94d151a2f4c47d868680c7027418a802b07f61a8404f85310106018c54c805906e629ea04fc02b14c23aca04ec27b011900ae015814d013500ae18a8ed70ff60ff40158e2d0086315c1d4409b819e154a040ca7701be2412039c119005100962cf85ae803301cc01480190102009403982c4810314044bc407381021fa4040809b0882034400c807312f2020422080d10032372c2748b688137020418b809d00322d7c23a8b6480e70064040831716cd00660398019010229f404d80190a022512045c313064638e2039c4f7128a006605f814b017a00642418073013a162404580d301c6324c1278529056e108c760408b817e02f404f801902fa027404082610b2a0ae4045867508ea06d40e98bcf0fd20292071c0bf02962a8205fc0ed003102f605e84f709ca26d205ec09f003205f404e80bd05721e8c23a86911b662c840aa40bd829602040698ae10fd201fe27680288033020405e814b0032034c56e87e90bbe10f4014890f017d0066039809d0102038c00c85df087a01fc0b18764803300645f940e3813a01cc071824f08322fd2071c1f5010102fe2768ae0817b02f403981c1096a08141688157011a02fc12d82911ac1034e0a58ade8117098415c816880e7022c071807317e202f627b89b080e7027404582d1004a034c15780e30b72027c0be80f108ea2b445e7826105720e3c703816901b61a4c0da88c3175e01cc05e8e9c81f310bc01440f1829603b604e84f71c61034e045809d01da289a045c0e301a600a404584f50295034e04080e301a6022e045808105a20a442b7408b81d6027404f8bfb15be022c5e740e385a2020401284b5029603e42ef80e31e6a005c129817081c703e404f84b5029602744f3826113ce0ae404085df087a14e450d409f813a027c412888701c60704726823e81c7221c04f88250296374441f409f804a081404f886b002e03c204fc825004a0e0c4438873013a0b44040853d08ea22042ef843d01c6052c44182531a92243c04f40e3910e11d444080e301020e0c27b81b281c7148404080e302b620fa0a5c14b02af056c040414b8296055c07cc0f902ba00a40b08501136105860128017013a05740148df102c2149c23385b90b1231cc66941618a02265207cc0810136289c04e85b90b120b44012882501f210bc66382831429055e6758bf08297052c0ab809d136606ec4a08b2c82af055c014815d8fd202020abc09d0a0226c423a89a282970204168816e805b19440164081800e0202075c4f50051020607589b9029614cc277850101021884014414b945a2ccc603815715010116022814a82b30f54014407f857219ac34986ac804b01fc0038159004a057444185df087a1fa4487802909da22120aec07f096a03c60b081f080ff001c03f40d38b3e03c203fc15d00fe0564069825300510576540809d00fe2dac48880df02ee332459940d389fa0574075816502ba01fc27e8b6b02ee05b406f8179036a034c138417982ba13f40b2816d01be237434d8bb50a4e1c24599416d82ba2a04219816500fe29440bb8bd500fe294437f894482cb22a40ae85031221057603f816f02b302740b6816502da05640b6815d013a11d447f415d82f202740bd81f30a361474598847504c60adc0ae892102d206d45e784e1110907ce2c485b902f611a40708ecb0d263cfc4b4417982f611a42c48525013a186c07084f712d105b6032807f02262d94484809d056e2484440416580fe32720afc50101371fa4014407f80fe057c067809a82c313dc441415f8f2a01fa0acca6f08ea027204dce691666161404d891115023c6401b80df168211240b38bb5012603aa04dc09b0139055e0cd89b88137055c04d869b029a00a428089b8813726e451685291e32204c6fe809b1501055e516852915023c6463e88131bfa26e404dce3d166501fe04d800700fe03ae6798bfc80ff026c0038a8115ca24440758a2d137201fc105808100ce2ed45f681078a0200a2075c09d0136001c0758bb50a4e1a6c2998a8115ca098478c88131bfa26e413581b509de138404040eb84aa02742dc809b000e024c63e8ae51502235c603409b81a210f408380eb01360342083c317005229bc5688bcd11fe21cc3ba817901be19c43178f2a81d711d4068841f00ca242456e888101be1dd407586710c5e041a0a6c14d1269046627684fd010104361a78028820b139414040ef969e14f45a540e1856e144a014c105043a00a47a7404581b6011204fc7f702d9026629f8591013102161278e76805304140428029149e29244a68a65004e0592042c26902ae) (q (ReplayFast.packedGroup 6 0xb2c100846f041109de035812382ce00fe091803e815f03b40574029864e00a2132c329005109361a58028848f0d4c014422b87b200a210ac3470051083e2148028840f0cac01441f3884200a200cc20f003107361038018835b0dd400c41a78b8200620c2c463045505362c38f3882770c4c09d40058b820012035c06b0da502d623a806480d706ec0a6806b0b82092c29981bb057e07740148289006e099412384ed0127069c06a406b849601ac13e81bb057e006405a806503ba00a41ea809304fa14cc028884b02c20b6c03a82f303e6322464381850e25024e0dd806b04fa118c12982b7045601d2035c1bb0246024c03541ab88ee0a22049c09304a6005c0b08289006e164c0bb8903049501ae00b816100ca00ac0e6802901b600dc16b86d708be0b4a01fc075049606ec0d68247007e09fc06a403f80ea092c0af84f7000e16840dd808504a6056c01f88d1098100fe03a824b02be093419183170b7e006410a803f0ad601ac15981ab03b2058450f82f30c6506ae5ac836d1c5a06aa01fc03f03b2118c13b42158496156c2af8cd10e2a1bb408582f3088e05844aa8214810b021415b85590aca01aa16ac3d704f909fe277815e84ef0cb413e42618b120b3a12ac467044d09063e08408847f11d410841d982320c440ec86a10b6e38420ecc11903b20c4211ec4f7000d04660158029155e00ac0148c93023108de27d8028846300ac075421b9c5a012c40180b7012a23320d2c1a5039d0746131826103a107ce1b580a48237088423a80328227046c00c408780ea021c105811302c711d41504087810e056e0dd814d80ca02d623a8288810f00ac157851f0792098c0228201036a08d43bf8461060617ec00c40638cd6182c0314083842611d413f4075929a058c03a824103e60adc041808704a9020e0ad8083043608dc03a80b50bca07740a6421b8462058a043c921006d020e043808304a9021e043814d805214040a64087810e001c0b1833300ea090410d824f05aa1a446d98b2101aa1e144a681b50db207ca043c163066601d4120821b049e0b543488db316420354349866b089a0cc413b82df046e230c043823d08c600642e083fb09ea00a40168ee104ce036c77a823e866701d41208163056e07ca118c01908ee08c2198c08304aa0cb6015802909ea0a0c0034083843601d4120824f006e253478281f2800f001c04140c7800e031a077c00701dd020600380808313001c0c44131800e04c202ac00700a900de0038036830f001c0c342cf800e0b3a179c00705e5035e00380d680ef001c03b4323800e2f4a18bc00711d10c5600388aa8623001c34d4309800e12ea183c0070d1d0c16003870485ff001c2d242fd800e180217dc00708f90be6003845a85e3001c6d342ef800e3c8a175c0071dfd0ba6003871885cf001c76d42e3800e386a16fc007197d0b460038b248597001c63f42c7800e1bca162c0070f8d0afe003877a857b001c3e842b9800e1ec215ac00710110a9e00388048547001c56c42a1800e2c9a149c00717b50a260038a768503001c586427f800e2dc213ec00714d509ee0038bb284ef001c5e34275800e2d72137c007177509a600388fc84bb001c48a4257800e22ea12ac0071245094e0038a548497001c5264247800e291a120c00716f508fe0038afa847b001c60b4237800e1ffa118c00717d508a60038ab6844f001c4e14221800e276210fc007146108760038a028437001c51e4219800e290210bc00715d9084e0038b7e8423001c5e5420b800e2d3a104c00717dd08060038c1a83e7001c5a541e1800e2c7a0e9c00713e507460038aa88377001c54d41b3800e23b20c8c00711c505e6003897082e3001c493416d800e267a0b4c0071445059e00389e082cb001c49c4163800e30aa0b0c0071189057e003894e82bb001c4bf4157800e24120a5c00701a6024c37940d3800e39e203ac00718a6001c0ab80750a66001c03a82ab0e8e15fa03ac00702ae001c0698b2500ea062c5a5894d04c628f40a582b313aa06ec12688bf1809052e00380d3164a01d40c58b4b129a098c51e8b59048a0db44ea81bb180a19bc0a8821900c23abc28080291cde190a069c14b000e305c230846700322f1c1fd80d28297001c4a68a3d02962d2a03ac00712462d2c4a682630b1232fc01b80df04da11240b38bc700ea0c742f785091cf9056e00381578e5e020a0a6c00713a9052e0a189d4828b001c1504123800e225454d40f19c020062076c3fb0031038e12682511401034e75e802b0885033e1b780188197036c77040c38d42006205fc8530b0502f67168230815f082400c40a58c8e006204ec08b080901462f1871d013a005c05a80a5116a0142052c09d0e3a077204ecde708760c844f14083813a02945468b43123600dc06f8b411bfa1bcc0418589184a204c29689e2814b02945ba409d813a3092052c0af014a020a058cf0b003102be51b8a8d18422d0c0cd89ca814b2d0c61280af014a0062057cc21055a062c54681d115e61fcc30e80af0162064432540b1858e0f944c440af812e192a052c47717c502764e582d110b60274168885b16f9027661086911b661b342c98be2809f013c72f403180622d8427b8976806300c40af897680c709e45a081b5015d00c60038b62805700c421f80d100560a44018843f0ff6) (ReplayFast.packedGroup 6 0x1c06b803701ba008c031819d063e19dc15c8031039211dc103822901e2035454f809e8047002402980d7006e0efc03680010da60104003804f004613dc0ae4023856e008a027c483055e161c000803104f614ac1a38463014a042c764804f015205d4124813681bb0abc2c3800101da11dc018819d0a4a09ec231834681af01b4000802b01ae03b423b8075006209ec15b818481af1b4c0368ee101b62d0433586930ce218bc3c0803708760004710849b02e637ac0848411006101b600380d700da041206bc0530002002415780cf8f6a0b24000829701ae0602036c6d3000e0d1403682f303c101b602982a104161b4c16f80070a560374067847700d9033e29583830e9a161c14d814d019e02ca06ec2f1000d027e0d385a11c6e160c18781ad060100ce000823702b900a613182b716162a94085803308ee0292011c09d0b2601041328029004611e423b847b047202940858b0b1d122be40dc81c3015204d204ec04f013711dc05840238e3e1c94335860b089a09e45a085d71d0e37ac0dc802301ba08cc0a9819880a7002416f82f303b2001c2c382ff143e36cc029806b00ae0aec003858705be0b0c14d8dfd08620ce202ec2c308960a6c6fe81290a25015e0ab81710322164c15b834c80a7000417f81d905be06cc140806b0073098c01c8ca480a305dc671403f800206ec12982b7049500e606f8036804308ac1a1400980420006000812300ea00040048039007e07640c58316807f14742c482df059d000600081a7001200e4035805102963b640ec800709ee0d2a000c05308ee002401f805103b201d403585e300720a9c0b88221041613dc000800701e6084201fc053007e11dc10c403f813600fc02b8075024601740da8a91013d0176004818b00a6178c01c82710cd2391c02e847704150176131805d0551015e02b81e102ca05b204dc00903b216f401c82770b120b3c02984770319015e231852f0b7a002401c82610245014e02981690542059401940538512002401c80510296076438482a0801309fc00480ed013a00ac02b830500ea048c0e8805301b610341818319000e1dfc0e0809a80a7074416f805280af0274076805701b61034181802b007e1e6c17f800700ea05e4251806b05be066c1d14057813a00ac01f879b05fe002403581d105be01d4029cca5062a02cc29e805700a5027607b81d9013903de004832d0235015e05880568167045423381e0813b03b4655828b013a0024059830501da0b7c161815b08920cbc0a440b3816600240ec80f702370a540c440f7802e278a059c03f016603dc1638a911da2046a07bc0f70a4e08fc13d40b3801201ac0e8858905be00fc16184490166001c255853318e209aa059c4f70165066e0df80b2823700ac0e3844308fd029e0ec80a704ba09fc1a780af00ce09b204ec58902b5026e0b4821f08ea0862004c0b30236026c29981230a6201d410b85cb0a3600fc0cd82df0b421624167814301b611c416580c30012027426042178666057c233819b80ca04540cd821e82f313dc0afc25502d904ee13f81a6817f030c07681a70b4202fc047411b8276046c16b80b2823704ec08d82ff02f205b4113846702bd05e611e813b9eb600fa08dc2f30056110c1748ebc8167046c11340a7842209ec23a826e80db03b466e4053842e11d4151403f80a600fc0538e9702f1014e759803f014e01cc18c84af005614cc155827f034e030c3c180531dbe075c05940539d6600fc039831901da030c01580d30d8e01d425781b5038e014c00c805b00d9014e06d80d5094a3acc01f806b02760d9c02941bd8636084201fceb300e600fc2f1843b037a1a3201fc0d506563acc03983190d8e0024015803f098615f419e84ad081a09fc04742c187fa10220bcc27f015d00fe06a8075094a0b7c0da807300560c14759831904fe030c06d803f0666079c16084670229057e0af823502f1023e076808e869f087c23a8168869b1b3403a434b8e1205e20a1c2190442050c105405d80ba396a1a4c0d50d8e1bda1a3c2b70b720b0c07084490896137a0b2c075033600fa042c15d0442059429e8084868b06fc0bc42d9806205f41494145828a0b7c16c408f811e006209ac0dd026902fe32f80be845b2a14237822c868707cc37242bb89ee05e207bc52704dd004e009826701ed03ae08380eb05750ba613f80ec84bb097423a8156845b03b4705411d89ee0882047c0cd011e08b408e42c585d20b1216cc5890e120b0c0e981150502113416c42d585aa019219fc289006205a41278dc4867324941104333925a05b413e819b03c1073602f81cc866307040d5432b89de0592194c47702d10c9e23b82128483233c478824086370f5c10040a79d6614cc03982ab014e0ffc0ee40a780e63acc02880a6838b071475f43178bc6127c170849c85e700ac4f142ad88ee09ea136c3670ca50636294821882930744136408182b209f201cc08100721eea040c5e3093e0c8401b8e210bc6127c01c832101b610342bc80ed010239c41568dc1074a05247548e6e81030bcc040403981b6136418d8039031a010a179c47705e50c4629e807485e706ec06f817081fb350c07e8d5485b70c64090407181d601c216bc007037e01ac04f42d381b60b2e076840a857f0afc54484ef12910afe27b84e5129505be190816e84ff)))) (q (q (ReplayFast.packedGroup 6 0xb603a8009000a01ac0038533005a07641578033056e098c146803703de09ec08b8463016100de0028593056e01d4366871f0c16026c15240338012001c0098027000a0a8423b802381da008c205840911e60394189864f038900b600980d3000e002401381dd000a01ac2c485b90a660a7c38f802d054203bc23b859305c6069c03f8092805b001400480d300d616242dc829f0e3e001c29982b7126e13841a440278012001403585890002001c73a82b9057a0b143a682e700ea164c15b812480270014009805f057a11dc057401380260004003800902760fd2009c0130002001c00480050f36035414c812d032614fc2a28d568027004c00480070002110c21385e507ce0c2467a8f35025a064c6ad40138012001c015817e800b00dc004806b0002082c002817104260bbc7824005802600240038001055e005c1088213056a082c10081dd000a118c0d380ed009e008c204808b0c7201ca011c0ed000e00240ee82af0a6603c4467879f00463c1c0eb4023880e011a002c007001207740ac852700d6162416f82af041a24dc38482b303ae036c00283031e6a1f5c0308e6b092a053a009c009000e0004241801307ea082423781a6802700240038001002600ac18c8211095e084c15a817100d623c416f85890812107c1d640138906001c004801303b60842009c1d90002120c1eb8213041205c403b82df03e617fc01f8589075900260048001043a0a0403a816501090026003800901da00b4321801302b2009c0ec8023000e00b418280330b720024076864300260204134803903c1004e01985b90046009c0ec8013125a09f42c4870f0bb61ba2009c041006616e40118305004e0764009806700760152020c0330b72009c0ec825702c21624188870e802700cc2dc8023060a009c0ec801302ce00ee01c81d28027093c01985b900460c1400480ed004e01ec0ec80010026312c12c8c428067008c182802703b206ec10c81710b120b7c009402d804e0764011800901da001c182802d05aa0bac0de83090b1216e418c82c3081211340608307143900b60ad802305be0c1401381d90b120a741bc80a7004e0864100806902e1009e0048027000e03b401480330226233c01685d3098a0c64020402d801200cc085802302460c14000803b00a6014406d8037005a0512028c0c3029e1c0c02840538012001c01d8033027a0b2c1cb80c280a3001c65080ae807700240768029000e00cc08988cf0c8600ec020c139000d00ee00480ed0066173c01d8409059607ec74f403b8066002401d813d0fce030a01dc0230002048c2c4807505be0c1401d814f01b6101c02082f904b60ccc1678d870722347a020c001053100ee01180788067002405240279c46009a016c09f0165009e0038009004e030c18c80ed00760122013c00901da00ec0da8023000e00a418281a70002036c07280271c1a12f4112896105f2210c16f80191b0e360c0a081310646347c1c881e68053016c0e6402781ce001c47c80488047001c1418009034e001c18e80ed0d320004158818f0046124402c80a4804700042f2400985a20022009c051006d00260048013041607642318007043206ec1088337036a09e43378151049e100c03a40138012050c0dd4009801201b42de8001056e11dc19f400986520764231800700120a0c0f0400988c6076400381ab005206d419b805d04f5001e020800908ee004c163800900820bcc003827b02d20a841448463066208d2009c06b00260b1c0048053008200cc004847700ad004e157806b00120104179801308c60ab2009c2c7001200cc02080070b0e0d1c036400985e60bfc004800101da01044f182f30046018c0ec82c50ca20abc0418087002600b443680750a7a01bc04780270a920a646d04027808201d429e8033056e00dc01180011b52394c72881951ab205f416c8027044d023e19a8355017d01be0208033056e000401b818705920a5c03789031a8205f40634013808200cc15b800101da069c003826700260b2414b806b051e0bec6a0408781aa0104019806303b20abc041809900d5020e07689e303b20bcc16281a7000e02cc016808304ce0412041c001019d018e07689e300c6021c08a80cb0105021e03180330082001c2c38087015a089a043c0330082001c2c38087055e0d1c035408793c603b43c0830d1dc20bcc047408380c6010400385870b720b0c22480ed13c60bcc3a681151dc21e0418684e501aa023c4f180ed0f020c3421d88f3034e25b40358e370291018e0208163006601042dc82b7006e00cc003858719e10176127809c806700041408253006606cc0ec800705e609d429582130b7200e2019c0010502017401982530876001c1098031057211dc0d380ed05a60294016810b09ca2be406a82670f690176000806280af082415b82a080a70b7c0ec80070b0e0a7c029871f00ae0174105806d88ee0a82029c001064e00c2019c033000d008e000802300a6018e041803080a7014c004802300c60004043800680c7001c27b8023000e1b4c029858700c6000400482af01060bfc036822102be0d1a04fc70915f20adc18a4063800e09ec2958001004601b40298009055e1b4c00385870062082413d829308ce0d1a027c0010f6a0b2417e82970301008e0118041823a001a011c06d0012000402986d3064a) (q (ReplayFast.packedGroup 6 0x5402a801300020554036800306763622001c055099e07940014015800200da009c0550026000400a803700ed0056027802f0ae61024090801380ae003403e801b002601c41e78e45002a014c01885cf0ae2239425f401580b6000403d808d03ee121c4ee40138002023402d8037090e27746b3806f1ac1000603e805500fe0004031805900d60054009800100ce015428b80808027000c00984a700b9004e6a084d11b22004c6ca40159c5a000405c806700c6339c035805500b2091403f8003040a01ec28886db021e03ec0a3812b002a017c1a08d851aa6365c2688d371a4600d402180a3003a10640cf40018002014c2e785d1017900060188573050a0154029808111ca015c02d806900fe01ec62c80910192235471481831aba0002040cde3006101a6034805700ed01a6034805280ff01f402a81e480d3019c034407b80fe01ec02a805900ce00c402b804703ca020403884a6810330540aa8425113901fe02b805a80f7015403d801700ae01dc27b801b183d01f6023803080f713bc00b40799b1201e4006805505ca153c6d040798aaa362203bc05b00ee0f9c123800c80ef22d402d812100f601e403b407b83fe09ca03cc8b5049a08540068d87017610441f6806d078a08ea03bc12100b636640868e57001901be208806c80b7015402d4069817207f445a806880b7016c03b815500f606a403c8d8d00de06841c3805280f7363403c81eb000501e6044801680ef00c402380770a8a369426584cd1b3e000c0f1834080ef019c6c6854f01b101d611586c880e711bc23b802c80e30d0428b82c0804f009c499406f804e038a036c02707e10006088800080d7009c1664069804e255a033c02719b5018e01382dc80c3009c495405f804e075202ec0270e45016e013825e80b3009c2a540579be6000202acddf0001014e2da800080a316b4000404f8bbe0002026c5a90001011e2cf8000808b10fc0004043804e23aa01ec02716dd00ee0138192806f009c12d40338b5e0002018c5b3000100be2d88000804b16ac0004023804e0a4200dc7e9000100460138030801b0004008800d0b3e000421f85b2801b009c00688391e65004600080111bbe004400d80331b39006e0088da3042a04846cd40118002200c21e8025000200dc0088d9d087a200c69c800d003622d4017804d03f2375469280a11aaa362c00e8133014a0efc01185ed040e00f46a140378002009c21e88030b3a00dc2d782db116a07e449580711aa900de000843d10060096061801b801a0022008c00103fe10f42fb800d801a35540088da30202040c6a185111a710046000843f001a200c024804b1a72002c04a80f501f90036000800d0f76004422080368023009c00085431c5a064c4958024801b000401380b71c5a150c08787bb0192010c0e58d391a8635a4006801b1b3603fc0628da308820d740c98e991b3a077c0b582ed0006364c28281e9002100de0008da30b1a00dc69c85e91a8604042a18d54806f040c07f8d55021e350a014ce97015d007e076801f11e60b2c07480cd0149007e000843f007d006600080e701da007c20382af01ca00a401b85cf0b4e0a1c2e780ed034e06940d78018806f000400f843f0076069c79a80ea803f0004013824301da00a40728037055e039c2e7801f039e080c00c401f8002009c2e78017004216742cf896103ca07b40d1801e8043173c07681a7034a008201bce6d048100860d88019845e016400c4017804e260401d89c512a2005c42f802101b625cc0f8817d024e2d6a010c027002e24ec4c089510b1200ec4e280470596030c20f81f102fa00844d08231063a2732010c4670a5e339200bc02710be275c4d7898112a2162401d89c50a3a005c457846902f600dc010802b1341005e013800112e6217c4d7898112a2162401d89c5008e069c07681f102fa10944738cc712c626842cf8045002e0692023c9af007611bc4e24037832e0fa40bd846f045a00dc0524041804e023403e812704b6358a01cc43d000100b60168cef182100b601680650fde0b6c19e8039008228cc2618c19036a04fa020c7ef067a3a6a01cc02716e609444e2402d804e245c0168b7280673894185402d804e00b440780390082037c02380331389011e01c822b08d2037c2478c6d0dad010644984690456123c36e844d123a07c201cc03910fe07cc4494039841e03e45ee402d805a010454a807f000200b4055803900561fa45368a8f08d6254457e812e80830004013802d14f200e40558041087e00ac3f48dcb14da202c547806503260f5c2c38425193d0106016810712a100fe0908803018500e60138a57005b00fc01c802d03ea000201fc02700ca00e405a8031128629c41288ca90d2d00ee0b780008073000421f87e90076102c479803f007203a40668018807f00043f482be807700043f480ed007211dc4a184ef02a900e6000802708ca16e46e58065015611bc0188a73025e250a01bc0db0cf100ce637891c805b01fc083894a804f000406881b70002034421f832110063c1c206857d098603aa011c88f113a11d40aa40098012335c449400988ee0022009c41502a900262388874800f045403289011e422f72002c5e700030464004800500d600042dc80d3005a0a0400381d9007206ca003c005000e004c000802d006211dc00480270045) (ReplayFast.packedGroup 3 0x29cc5eb8ec5134e119c2dc858902fa29d2006c5cf00363d3a005c04f0016226423a888c8017013c005842500ca00f44de800d1821002e027801d00163044020846f0596006400f400b809e002c02780b5009e11d44de800d84a20032000c04d000100760128000802b257c4978d3e80272c8c27b8966801f008c000400d813a0452005c4750079000e2db821a8003000c716800b001a018400085b7006615cc206400d80020114401400b8006000401d8045116a200c02585b700920b8401f8095012e002c007800d1d5a04ac03a8ef10751000e01c800180ae016c0008411002a01e402a8013078e01c2000c031008e))) (q (ReplayFast.packedGroup 2 0x6009800b001a17442e4804f0002007423a84770f2603b416580a5015e102447985ed019a0bd44e38e3905ee00840148037004e0052005c0170015004e00580170026088a00bc4f7002d004e005804f134a00442dc800b0a4a161c006817d09ee264c23380e10025002e006804f0016004443b8bb117ca) (q (ReplayFast.packedGroup 1 0x11c002802d007e11dc008800710e9002601f8003090601cc238800900222ca453c863d120d000e001800f0002011c0284001801e00042e7802b023d) (ReplayFast.packedGroup 0 0x1001e011c001804500a1000e001800f0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21542 : (runProg 6 (evenMask 217) (s21542,get4 s21542 0) p21542).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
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
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  intro h28 h30 h47 h52 h56 h64 h68 h76 h84 h87 h90 h93 h106 h107 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s21542 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4719 u117 117) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5242,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 Z2126 121),(R Z5828 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3339⟩,⟨⟨(R u7 Z304 7),(R Z4876 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1372,(R Z5395 u90 90),Z1372,Z1372⟩,⟨(R u47 Z2427 47),Z6260,(R u47 Z2427 47),(R u47 Z2427 47)⟩,Z3593⟩,⟨⟨Z553,(R Z5022 u107 107),Z553,Z553⟩,⟨Z1706,(R Z5509 u93 93),Z1706,Z1706⟩,⟨(R u56 (R u52 Z2685 52) 56),Z6919,(R u56 (R u52 Z2685 52) 56),(R u56 (R u52 Z2685 52) 56)⟩,Z3860⟩,⟨⟨Z780,(R (R Z5126 u84 84) u127 127),Z780,Z780⟩,⟨(R Z1923 u117 117),Z5655,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2963 121),Z7604,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4328⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4767 u76 76) u84 84) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1112,(R Z5280 u107 107),Z1112,Z1112⟩,⟨Z2247,(R Z5858 u117 117),Z2247,Z2247⟩,Z3422⟩,⟨⟨Z334,(R (R (R Z4900 u76 76) u117 117) u127 127),Z334,Z334⟩,⟨Z1464,(R Z5423 u93 93),Z1464,Z1464⟩,⟨(R Z2506 u110 110),Z6348,(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3635⟩,⟨⟨(R Z649 u93 93),(R Z5050 u127 127),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1757,(R (R Z5551 u93 93) u107 107),Z1757,Z1757⟩,⟨(R u62 Z2780 62),Z6986,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3883⟩,⟨⟨(R u65 Z840 65),(R (R Z5147 u84 84) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1957,Z5691,Z1957,Z1957⟩,⟨(R u121 Z3059 121),(R Z7753 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4415 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4807 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5312 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2285,Z6056,Z2285,Z2285⟩,Z3456⟩,⟨⟨(R u71 Z370 71),(R Z4945 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1571,Z5449,Z1571,Z1571⟩,⟨(R (R Z2608 u116 116) u122 122),Z6460,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3725⟩,⟨⟨Z683,(R (R Z5077 u84 84) u90 90),Z683,Z683⟩,⟨(R (R Z1817 u67 67) u107 107),(R (R Z5573 u93 93) u117 117),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨Z2836,(R Z7248 u28 28),Z2836,Z2836⟩,(R Z4107 u117 117)⟩,⟨⟨Z882,(R (R Z5174 u84 84) u117 117),Z882,Z882⟩,⟨(R u7 Z1996 7),Z5741,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 (R u121 Z3156 121) 126),Z4529⟩⟩,⟨⟨⟨Z247,(R Z4843 u76 76),Z247,Z247⟩,⟨(R u57 Z1239 57),(R (R Z5359 u90 90) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 Z2351 62),Z6172,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3534⟩,⟨⟨(R Z462 u42 42),(R (R Z4975 u93 93) u117 117),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1646,Z5483,Z1646,Z1646⟩,⟨(R Z2664 u116 116),Z6580,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3780⟩,⟨⟨(R u7 Z722 7),(R Z5100 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u68 Z1859 68),(R Z5619 u107 107),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2938 57),(R Z7512 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4221⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5206 u90 90),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z2067,(R (R Z5803 u107 107) u117 117),Z2067,Z2067⟩,(R u126 Z3303 126),Z4644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4732 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1079,(R Z5249 u107 107),Z1079,Z1079⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R Z5834 u117 117) u127 127),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,Z3375⟩,⟨⟨(R u7 Z309 7),(R Z4881 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1390,(R Z5403 u90 90),Z1390,Z1390⟩,⟨(R u47 Z2461 47),Z6276,(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3609⟩,⟨⟨(R (R Z572 u4 4) u28 28),Z5029,(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨(R Z1738 u42 42),(R Z5516 u93 93),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2729,Z6926,Z2729,Z2729⟩,Z3866⟩,⟨⟨Z799,(R Z5132 u84 84),Z799,Z799⟩,⟨Z1928,(R Z5662 u127 127),Z1928,Z1928⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7690 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4375 u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4787 u76 76) u90 90),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1119,Z5286,Z1119,Z1119⟩,⟨Z2251,(R Z5868 u127 127),Z2251,Z2251⟩,Z3430⟩,⟨⟨(R u7 Z342 7),(R Z4913 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1472 u30 30),(R Z5429 u93 93),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 Z2525 57),Z6376,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3647⟩,⟨⟨Z653,(R (R Z5059 u84 84) u93 93),Z653,Z653⟩,⟨Z1770,(R (R (R Z5558 u93 93) u107 107) u127 127),Z1770,Z1770⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7010,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,(R Z3983 u76 76)⟩,⟨⟨(R u65 Z849 65),(R (R Z5160 u84 84) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1972 u110 110),(R Z5703 u117 117),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3104,Z7781,Z3104,Z3104⟩,(R Z4435 u107 107)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R Z4814 u76 76) u93 93),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨(R u56 Z1191 56),(R (R Z5328 u90 90) u93 93),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u47 Z2299 47),Z6080,(R u47 Z2299 47),(R u47 Z2299 47)⟩,Z3471⟩,⟨⟨(R u1 Z398 1),Z4953,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z5456,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2613,Z6476,Z2613,Z2613⟩,Z3738⟩,⟨⟨(R Z701 u110 110),(R (R Z5082 u84 84) u90 90),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u52 Z1821 52),(R (R Z5580 u93 93) u127 127),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z7261,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,(R (R Z4133 u84 84) u93 93)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5179 u84 84) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2013 71),(R (R Z5749 u117 117) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3195 126),(R Z4551 u127 127)⟩⟩,⟨⟨⟨Z268,(R (R Z4848 u76 76) u127 127),Z268,Z268⟩,⟨(R u121 Z1277 121),(R Z5367 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2364 62),Z6188,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3563⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4985,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1656,Z5488,Z1656,Z1656⟩,⟨(R u52 Z2670 52),Z6632,(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3806⟩,⟨⟨(R u71 Z736 71),(R (R Z5107 u84 84) u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1873,Z5627,Z1873,Z1873⟩,⟨(R u57 Z2945 57),(R Z7526 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4251 u127 127)⟩,⟨⟨(R u52 Z974 52),Z5216,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z2078,(R (R Z5810 u107 107) u127 127),Z2078,Z2078⟩,Z3318,Z4651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1097 u30 30),Z5256,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u47 Z2194 47),(R Z5842 u127 127),(R u47 Z2194 47),(R u47 Z2194 47)⟩,Z3384⟩,⟨⟨(R u7 Z317 7),(R Z4887 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5408 u90 90) u117 117),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2497,Z6300,Z2497,Z2497⟩,Z3614⟩,⟨⟨Z621,Z5034,Z621,Z621⟩,⟨Z1744,(R Z5521 u93 93),Z1744,Z1744⟩,⟨Z2738,Z6953,Z2738,Z2738⟩,Z3875⟩,⟨⟨(R Z806 u76 76),(R (R Z5137 u84 84) u127 127),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1942,(R (R Z5676 u107 107) u117 117),Z1942,Z1942⟩,⟨(R u57 Z3029 57),(R Z7734 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4391 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4794 u76 76) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1128,Z5296,Z1128,Z1128⟩,⟨Z2261,Z5918,Z2261,Z2261⟩,Z3441⟩,⟨⟨(R u71 Z362 71),(R Z4923 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1547 u90 90) u93 93),Z5436,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u121 Z2547 121),Z6408,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3671⟩,⟨⟨Z661,(R Z5065 u84 84),Z661,Z661⟩,⟨Z1790,(R (R Z5562 u93 93) u117 117),Z1790,Z1790⟩,⟨(R u126 Z2815 126),(R Z7058 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4036 u76 76) u117 117)⟩,⟨⟨(R u65 Z856 65),(R Z5165 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1977,(R Z5719 u107 107),Z1977,Z1977⟩,(R Z3120 u122 122),Z4464⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4824 u76 76) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u56 Z1200 56),(R Z5344 u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u47 Z2310 47),Z6108,(R u47 Z2310 47),(R u47 Z2310 47)⟩,Z3505⟩,⟨⟨(R u65 Z422 65),Z4960,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1606,(R Z5473 u107 107),Z1606,Z1606⟩,⟨Z2632,Z6512,Z2632,Z2632⟩,Z3754⟩,⟨⟨Z705,(R (R (R Z5087 u84 84) u90 90) u127 127),Z705,Z705⟩,⟨(R u52 Z1832 52),(R Z5589 u107 107),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u56 Z2888 56),(R Z7413 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R Z4147 u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5185 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2030,(R Z5791 u107 107),Z2030,Z2030⟩,(R u126 Z3203 126),(R Z4616 u107 107)⟩⟩,⟨⟨⟨Z292,(R Z4857 u76 76),Z292,Z292⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5383 u90 90) u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u47 Z2404 47),Z6212,(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3569⟩,⟨⟨Z519,Z4991,Z519,Z519⟩,⟨(R u1 Z1672 1),(R Z5495 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u52 Z2675 52),Z6660,(R u52 Z2675 52),(R u52 Z2675 52)⟩,Z3823⟩,⟨⟨(R u71 Z748 71),(R (R Z5113 u84 84) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1894,Z5636,Z1894,Z1894⟩,⟨(R u121 Z2955 121),(R Z7588 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4283 u90 90)⟩,⟨⟨Z1030,(R Z5228 u93 93),Z1030,Z1030⟩,⟨Z2083,Z5817,Z2083,Z2083⟩,Z3323,(R Z4679 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4761 u76 76) u84 84),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1102 u30 30),Z5266,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u47 Z2206 47),(R (R Z5849 u117 117) u127 127),(R u47 Z2206 47),(R u47 Z2206 47)⟩,Z3412⟩,⟨⟨(R u71 Z324 71),(R (R Z4893 u76 76) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5414 u90 90) u117 117) u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2501 u110 110) u111 111),Z6324,(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,Z3619⟩,⟨⟨Z629,(R Z5043 u117 117),Z629,Z629⟩,⟨(R u106 Z1752 106),(R Z5530 u93 93),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2744,Z6975,Z2744,Z2744⟩,Z3879⟩,⟨⟨Z811,(R Z5142 u84 84),Z811,Z811⟩,⟨Z1949,Z5685,Z1949,Z1949⟩,⟨(R u57 Z3033 57),(R Z7741 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4399 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4799 u76 76) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1139 7),(R Z5302 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2268 u42 42),Z6040,(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3447⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z4929,(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨Z1560,Z5443,Z1560,Z1560⟩,⟨Z2585,Z6428,Z2585,Z2585⟩,Z3690⟩,⟨⟨(R Z676 u30 30),(R Z5071 u84 84),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R (R Z1813 u67 67) u107 107),(R Z5567 u93 93),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨Z2825,(R Z7132 u28 28),Z2825,Z2825⟩,(R Z4067 u93 93)⟩,⟨⟨Z873,(R Z5170 u84 84),Z873,Z873⟩,⟨(R u7 Z1990 7),Z5732,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 (R u57 Z3125 57) 62),Z4483⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4836 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5352 u90 90),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R (R Z2342 u110 110) u111 111),Z6124,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3527⟩,⟨⟨Z436,(R Z4966 u93 93),Z436,Z436⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5479 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2660 u116 116),(R Z6548 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3762⟩,⟨⟨(R u47 (R u7 Z714 7) 47),(R Z5094 u84 84),(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨Z1849,(R Z5597 u127 127),Z1849,Z1849⟩,⟨(R u57 Z2933 57),Z7454,(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R Z4197 u93 93)⟩,⟨⟨Z940,(R (R Z5192 u84 84) u127 127),Z940,Z940⟩,⟨(R u56 Z2047 56),(R Z5797 u107 107),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u47 Z3230 47),Z4625⟩⟩,⟨⟨⟨Z296,(R (R Z4871 u76 76) u107 107),Z296,Z296⟩,⟨Z1359,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1359,Z1359⟩,⟨(R u47 Z2415 47),Z6244,(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3575⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),Z5005,(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨(R u65 Z1695 65),(R Z5502 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u52 Z2681 52),Z6700,(R u52 Z2681 52),(R u52 Z2681 52)⟩,Z3835⟩,⟨⟨Z771,(R Z5119 u84 84),Z771,Z771⟩,⟨Z1919,(R Z5646 u127 127),Z1919,Z1919⟩,⟨(R u121 Z2959 121),(R Z7592 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4307 u90 90)⟩,⟨⟨Z1044,(R Z5238 u107 107),Z1044,Z1044⟩,⟨(R u57 Z2102 57),(R Z5822 u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3327,Z4704⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4720 u117 117) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),Z5245,(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u121 Z2128 121),Z5830,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3341⟩,⟨⟨(R u7 Z305 7),(R Z4877 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1373,(R Z5397 u90 90),Z1373,Z1373⟩,⟨Z2454,Z6264,Z2454,Z2454⟩,Z3594⟩,⟨⟨Z559,(R Z5023 u107 107),Z559,Z559⟩,⟨Z1712,(R (R Z5512 u93 93) u107 107),Z1712,Z1712⟩,⟨(R u52 Z2686 52),Z6920,(R u52 Z2686 52),(R u52 Z2686 52)⟩,Z3861⟩,⟨⟨Z782,(R (R Z5129 u84 84) u107 107),Z782,Z782⟩,⟨Z1924,Z5656,Z1924,Z1924⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7633 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,Z4340⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4772 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1114,(R Z5283 u107 107),Z1114,Z1114⟩,⟨Z2248,(R (R Z5859 u117 117) u127 127),Z2248,Z2248⟩,Z3424⟩,⟨⟨(R u7 Z336 7),(R (R Z4903 u76 76) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1469 u30 30),(R Z5424 u93 93),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 Z2512 57),Z6356,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3642⟩,⟨⟨(R Z650 u93 93),(R Z5052 u117 117),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u106 Z1758 106),(R (R Z5553 u93 93) u107 107),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u62 Z2781 62),(R Z6992 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3884⟩,⟨⟨(R u65 Z843 65),(R (R Z5157 u84 84) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1963,Z5696,Z1963,Z1963⟩,⟨Z3071,(R Z7759 u28 28),Z3071,Z3071⟩,(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R Z4809 u76 76) u117 117),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨(R u7 Z1149 7),(R Z5315 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6057,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3458⟩,⟨⟨Z387,(R Z4946 u90 90),Z387,Z387⟩,⟨Z1574,(R Z5450 u117 117),Z1574,Z1574⟩,⟨(R (R Z2610 u116 116) u122 122),Z6464,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3727⟩,⟨⟨Z684,(R (R (R Z5079 u84 84) u90 90) u107 107),Z684,Z684⟩,⟨Z1818,(R Z5575 u93 93),Z1818,Z1818⟩,⟨Z2851,(R Z7252 u28 28),Z2851,Z2851⟩,(R Z4119 u127 127)⟩,⟨⟨Z884,(R Z5176 u84 84),Z884,Z884⟩,⟨(R u47 (R u7 Z1997 7) 47),(R Z5743 u117 117),(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,(R u62 Z3182 62),Z4531⟩⟩,⟨⟨⟨Z262,(R Z4844 u76 76),Z262,Z262⟩,⟨(R u57 Z1242 57),(R Z5361 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 Z2356 62),Z6176,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3545⟩,⟨⟨(R Z465 u42 42),(R Z4977 u93 93),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨Z1649,(R Z5484 u117 117),Z1649,Z1649⟩,⟨Z2665,Z6584,Z2665,Z2665⟩,Z3783⟩,⟨⟨(R u47 (R u7 Z723 7) 47),(R (R Z5101 u84 84) u127 127),(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨(R u68 Z1862 68),(R Z5623 u107 107),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z2939 57),Z7518,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4223⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5207 u90 90) u127 127),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2069,(R Z5805 u107 107),Z2069,Z2069⟩,(R u126 Z3306 126),(R Z4647 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4745 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1082,Z5250,Z1082,Z1082⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z5837 u127 127),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,Z3378⟩,⟨⟨(R u7 Z312 7),(R (R Z4882 u76 76) u127 127),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1391,(R (R Z5404 u90 90) u117 117),Z1391,Z1391⟩,⟨(R u47 Z2463 47),Z6280,(R u47 Z2463 47),(R u47 Z2463 47)⟩,Z3610⟩,⟨⟨Z599,Z5030,Z599,Z599⟩,⟨Z1739,(R (R Z5517 u93 93) u117 117),Z1739,Z1739⟩,⟨Z2731,Z6931,Z2731,Z2731⟩,Z3868⟩,⟨⟨Z800,(R Z5133 u84 84),Z800,Z800⟩,⟨Z1931,(R Z5673 u107 107),Z1931,Z1931⟩,⟨(R u57 Z3019 57),(R Z7692 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4379 u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1124,(R Z5288 u117 117),Z1124,Z1124⟩,⟨Z2252,(R (R Z5871 u117 117) u127 127),Z2252,Z2252⟩,Z3433⟩,⟨⟨(R u7 Z343 7),(R Z4915 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u126 Z1541 126),(R (R Z5430 u93 93) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2535 121),Z6380,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3651⟩,⟨⟨Z654,(R Z5060 u84 84),Z654,Z654⟩,⟨Z1773,(R Z5559 u93 93),Z1773,Z1773⟩,⟨(R u62 Z2789 62),Z7016,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z4019 u76 76)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1974 u110 110),(R (R Z5704 u117 117) u127 127),(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3116,Z4439⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R Z4818 u76 76) u93 93),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨Z1193,(R (R Z5333 u90 90) u93 93),Z1193,Z1193⟩,⟨Z2304,Z6081,Z2304,Z2304⟩,Z3472⟩,⟨⟨(R u65 Z415 65),Z4954,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),Z5457,(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R u52 Z2619 52),Z6480,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3739⟩,⟨⟨(R Z702 u110 110),(R (R Z5083 u84 84) u90 90),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1823,(R (R Z5582 u93 93) u117 117),Z1823,Z1823⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z7297 u28 28),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,(R (R Z4135 u84 84) u93 93)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5181 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2016 71),(R Z5752 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3197 126),(R Z4595 u107 107)⟩⟩,⟨⟨⟨Z269,(R Z4851 u76 76),Z269,Z269⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5371 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u62 Z2368 62),(R Z6196 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3564⟩,⟨⟨Z503,Z4986,Z503,Z503⟩,⟨Z1659,Z5489,Z1659,Z1659⟩,⟨(R u56 (R u52 Z2671 52) 56),Z6636,(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩,Z3808⟩,⟨⟨(R u71 Z739 71),(R (R Z5108 u84 84) u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1879,Z5630,Z1879,Z1879⟩,⟨(R u57 Z2946 57),(R Z7530 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4259 u90 90) u93 93)⟩,⟨⟨(R u52 Z977 52),(R Z5223 u93 93),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R Z2079 u120 120),(R (R Z5812 u107 107) u117 117),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3319,(R Z4659 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4753 u76 76) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1098 u30 30),(R Z5257 u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u47 Z2196 47),Z5845,(R u47 Z2196 47),(R u47 Z2196 47)⟩,Z3385⟩,⟨⟨(R u71 Z318 71),(R (R Z4888 u76 76) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5410 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2498,Z6304,Z2498,Z2498⟩,Z3615⟩,⟨⟨Z623,Z5036,Z623,Z623⟩,⟨(R u106 Z1746 106),(R (R Z5523 u93 93) u107 107),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2740,(R Z6961 u28 28),Z2740,Z2740⟩,Z3876⟩,⟨⟨(R Z807 u76 76),(R (R Z5139 u84 84) u107 107),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1945,(R Z5678 u107 107),Z1945,Z1945⟩,⟨(R u57 Z3030 57),(R Z7736 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4392 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4795 u76 76) u90 90) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1132 7),(R Z5297 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2262,Z5930,Z2262,Z2262⟩,Z3443⟩,⟨⟨(R u71 Z363 71),Z4925,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1553,Z5438,Z1553,Z1553⟩,⟨(R u121 Z2548 121),(R Z6412 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3675⟩,⟨⟨Z663,(R Z5066 u84 84),Z663,Z663⟩,⟨Z1791,(R Z5564 u93 93),Z1791,Z1791⟩,⟨(R u126 Z2816 126),(R Z7072 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4041 u76 76)⟩,⟨⟨Z859,(R Z5166 u84 84),Z859,Z859⟩,⟨(R u7 Z1981 7),(R Z5723 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z3121 u116 116) u122 122),(R Z4467 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4825 u76 76) u93 93) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u56 Z1202 56),(R (R Z5348 u90 90) u117 117),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2313,Z6112,Z2313,Z2313⟩,Z3519⟩,⟨⟨(R u65 Z424 65),Z4961,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1614,(R Z5475 u107 107),Z1614,Z1614⟩,⟨Z2652,Z6516,Z2652,Z2652⟩,Z3756⟩,⟨⟨(R u7 Z707 7),(R Z5090 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u52 Z1835 52),Z5591,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u56 (R u52 Z2890 52) 56),(R Z7444 u28 28),(R u56 (R u52 Z2890 52) 56),(R u56 (R u52 Z2890 52) 56)⟩,(R Z4163 u84 84)⟩,⟨⟨Z917,(R (R Z5186 u84 84) u127 127),Z917,Z917⟩,⟨Z2041,(R Z5794 u107 107),Z2041,Z2041⟩,(R u126 Z3208 126),(R (R Z4619 u107 107) u127 127)⟩⟩,⟨⟨⟨Z293,(R (R Z4868 u76 76) u107 107),Z293,Z293⟩,⟨Z1341,(R (R Z5384 u90 90) u107 107),Z1341,Z1341⟩,⟨(R u47 Z2406 47),Z6232,(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3570⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z4994,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u65 Z1689 65),Z5497,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u56 (R u52 Z2677 52) 56),Z6672,(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩,Z3829⟩,⟨⟨Z758,(R (R (R Z5114 u84 84) u93 93) u127 127),Z758,Z758⟩,⟨Z1899,(R Z5637 u127 127),Z1899,Z1899⟩,⟨(R u121 Z2956 121),(R Z7589 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4291 u90 90)⟩,⟨⟨Z1032,(R Z5233 u93 93),Z1032,Z1032⟩,⟨(R u57 Z2095 57),Z5818,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3324,Z4688⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4762 u76 76) u84 84),Z35,Z35⟩,⟨Z1103,(R Z5277 u107 107),Z1103,Z1103⟩,⟨(R u47 Z2207 47),(R Z5852 u127 127),(R u47 Z2207 47),(R u47 Z2207 47)⟩,Z3413⟩,⟨⟨(R u71 Z326 71),(R Z4896 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1458,(R (R Z5417 u90 90) u127 127),Z1458,Z1458⟩,⟨(R (R Z2502 u110 110) u111 111),Z6328,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,Z3620⟩,⟨⟨Z632,Z5045,Z632,Z632⟩,⟨(R u106 Z1753 106),(R (R Z5531 u93 93) u127 127),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2772,Z6976,Z2772,Z2772⟩,Z3880⟩,⟨⟨(R u1 Z814 1),(R Z5143 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1950,(R Z5686 u127 127),Z1950,Z1950⟩,⟨(R u57 Z3034 57),(R Z7743 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4403 u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4800 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1141 7),Z5305,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u106 Z2279 106),Z6044,(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3451⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z4935,(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨Z1564,(R Z5445 u107 107),Z1564,Z1564⟩,⟨Z2596,Z6432,Z2596,Z2596⟩,Z3691⟩,⟨⟨(R Z677 u30 30),(R (R Z5072 u84 84) u127 127),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1814 u67 67),(R (R Z5568 u93 93) u117 117),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u56 Z2826 56),(R Z7217 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z4071⟩,⟨⟨Z875,(R (R Z5171 u84 84) u127 127),Z875,Z875⟩,⟨(R u47 (R u7 Z1992 7) 47),Z5736,(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,(R u62 (R u57 Z3129 57) 62),(R Z4499 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4837 u76 76) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R Z5354 u90 90) u107 107),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R (R Z2344 u110 110) u111 111),Z6136,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3528⟩,⟨⟨Z440,(R Z4967 u93 93),Z440,Z440⟩,⟨Z1637,(R (R Z5480 u107 107) u127 127),Z1637,Z1637⟩,⟨(R Z2661 u116 116),(R Z6568 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3763⟩,⟨⟨(R u7 Z716 7),(R Z5095 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u68 Z1851 68),Z5601,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u57 Z2935 57),Z7479,(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4199 u93 93)⟩,⟨⟨Z943,(R Z5196 u90 90),Z943,Z943⟩,⟨Z2052,(R Z5800 u107 107),Z2052,Z2052⟩,(R u47 Z3231 47),Z4627⟩⟩,⟨⟨⟨Z298,(R (R (R Z4872 u76 76) u107 107) u117 117),Z298,Z298⟩,⟨(R Z1363 u28 28),(R Z5390 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u47 Z2420 47),Z6248,(R u47 Z2420 47),(R u47 Z2420 47)⟩,Z3579⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z5006,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R u65 Z1698 65),(R Z5504 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u52 Z2682 52),(R Z6891 u28 28),(R u52 Z2682 52),(R u52 Z2682 52)⟩,Z3854⟩,⟨⟨Z774,(R Z5120 u84 84),Z774,Z774⟩,⟨(R Z1920 u117 117),(R Z5648 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2960 121),(R Z7593 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4308 u90 90)⟩,⟨⟨Z1046,Z5239,Z1046,Z1046⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5824 u117 117),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3333,(R Z4707 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4729 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1076,(R Z5246 u127 127),Z1076,Z1076⟩,⟨(R u106 Z2164 106),(R Z5831 u127 127),(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3372⟩,⟨⟨(R u7 Z306 7),(R Z4878 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1375,(R (R Z5399 u90 90) u117 117),Z1375,Z1375⟩,⟨(R u47 Z2456 47),Z6268,(R u47 Z2456 47),(R u47 Z2456 47)⟩,Z3595⟩,⟨⟨(R Z569 u28 28),(R Z5027 u107 107),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1724,(R Z5513 u93 93),Z1724,Z1724⟩,⟨Z2722,(R Z6922 u28 28),Z2722,Z2722⟩,Z3863⟩,⟨⟨Z788,(R Z5130 u84 84),Z788,Z788⟩,⟨Z1925,(R Z5659 u117 117),Z1925,Z1925⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7643 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4776 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1115,(R (R Z5284 u107 107) u127 127),Z1115,Z1115⟩,⟨Z2249,(R Z5862 u127 127),Z2249,Z2249⟩,Z3425⟩,⟨⟨(R u7 Z337 7),(R Z4909 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1470 u30 30),(R Z5426 u93 93),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 Z2518 57),Z6360,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3644⟩,⟨⟨(R Z651 u93 93),(R (R Z5053 u117 117) u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1765,(R (R (R Z5555 u93 93) u107 107) u117 117),Z1765,Z1765⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6996 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3886⟩,⟨⟨(R u65 Z845 65),(R (R Z5158 u84 84) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1966,(R Z5697 u127 127),Z1966,Z1966⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7765 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R (R Z4419 u93 93) u127 127)⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R Z4812 u76 76) u127 127),(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨Z1182,(R (R Z5323 u90 90) u117 117),Z1182,Z1182⟩,⟨Z2295,Z6060,Z2295,Z2295⟩,Z3469⟩,⟨⟨(R u1 Z389 1),(R Z4950 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1579,Z5452,Z1579,Z1579⟩,⟨(R Z2611 u122 122),Z6468,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3732⟩,⟨⟨Z689,(R (R Z5080 u84 84) u90 90),Z689,Z689⟩,⟨Z1819,(R (R Z5577 u93 93) u117 117),Z1819,Z1819⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z7253 u28 28),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,(R Z4123 u84 84)⟩,⟨⟨Z897,(R (R Z5177 u84 84) u127 127),Z897,Z897⟩,⟨(R u71 Z2007 71),Z5745,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u62 Z3191 62),(R Z4539 u117 117)⟩⟩,⟨⟨⟨Z265,(R (R Z4845 u76 76) u117 117),Z265,Z265⟩,⟨(R u57 Z1248 57),(R (R Z5362 u90 90) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2358 62),Z6180,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3546⟩,⟨⟨(R u106 Z473 106),(R (R Z4978 u93 93) u127 127),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1652,Z5486,Z1652,Z1652⟩,⟨(R u56 (R u52 Z2667 52) 56),Z6600,(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩,Z3801⟩,⟨⟨(R u47 (R u7 Z725 7) 47),(R (R Z5103 u84 84) u93 93),(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨(R Z1865 u116 116),Z5625,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u57 Z2941 57),(R Z7522 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4224⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z5210,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z2074,(R (R Z5806 u107 107) u127 127),Z2074,Z2074⟩,(R (R Z3315 u120 120) u127 127),(R Z4648 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4749 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1083,Z5251,Z1083,Z1083⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5839 u117 117),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3380⟩,⟨⟨(R u7 Z314 7),(R Z4883 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1393,(R Z5406 u90 90),Z1393,Z1393⟩,⟨Z2472,Z6292,Z2472,Z2472⟩,Z3611⟩,⟨⟨Z609,Z5031,Z609,Z609⟩,⟨(R u106 Z1740 106),(R Z5519 u93 93),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2732,(R Z6936 u28 28),Z2732,Z2732⟩,Z3873⟩,⟨⟨Z804,(R (R Z5134 u84 84) u117 117),Z804,Z804⟩,⟨Z1937,(R Z5674 u107 107),Z1937,Z1937⟩,⟨(R u57 Z3021 57),(R Z7693 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4380 u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4792 u76 76) u90 90),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1126,Z5290,Z1126,Z1126⟩,⟨Z2259,Z5890,Z2259,Z2259⟩,Z3434⟩,⟨⟨(R u7 Z344 7),(R Z4916 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u126 Z1542 126),Z5431,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2541 121),Z6400,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3663⟩,⟨⟨Z656,(R Z5062 u84 84),Z656,Z656⟩,⟨Z1787,(R Z5560 u93 93),Z1787,Z1787⟩,⟨(R u62 Z2790 62),Z7023,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4033 u76 76) u117 117)⟩,⟨⟨(R u65 Z853 65),(R (R Z5163 u84 84) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1975 u110 110),(R Z5707 u127 127),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R (R Z3118 u116 116) u122 122),Z4443⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),(R (R Z4820 u76 76) u93 93),(R (R (R u68 Z193 68) u76 76) u84 84),(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨(R u56 Z1195 56),(R (R Z5338 u90 90) u93 93),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u47 Z2306 47),Z6100,(R u47 Z2306 47),(R u47 Z2306 47)⟩,Z3500⟩,⟨⟨(R u65 Z418 65),Z4955,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1604 u87 87) u127 127),Z5458,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u52 Z2620 52),Z6492,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3742⟩,⟨⟨(R Z703 u110 110),(R (R (R Z5084 u84 84) u90 90) u117 117),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u52 Z1826 52),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z7322 u28 28),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,(R (R Z4136 u84 84) u93 93)⟩,⟨⟨(R Z913 u84 84),(R (R Z5182 u84 84) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2019 71),(R Z5789 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3199 126),(R Z4599 u107 107)⟩⟩,⟨⟨⟨Z270,(R Z4853 u76 76),Z270,Z270⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5372 u90 90) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2370 u42 42),Z6200,(R Z2370 u42 42),(R Z2370 u42 42)⟩,Z3566⟩,⟨⟨Z514,Z4989,Z514,Z514⟩,⟨(R u1 Z1663 1),Z5492,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u56 (R u52 Z2672 52) 56),Z6652,(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩,Z3809⟩,⟨⟨(R u71 Z742 71),(R (R Z5109 u84 84) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1888,(R Z5631 u127 127),Z1888,Z1888⟩,⟨(R u57 Z2948 57),(R Z7568 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4263 u90 90)⟩,⟨⟨(R u52 Z983 52),(R Z5224 u93 93),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R Z2081 u120 120),(R (R (R Z5813 u107 107) u117 117) u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3320,(R Z4671 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4756 u76 76) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1100 u30 30),Z5260,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2198,(R Z5846 u127 127),Z2198,Z2198⟩,Z3386⟩,⟨⟨(R u71 Z320 71),(R (R Z4890 u76 76) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5411 u90 90) u127 127),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2499,Z6308,Z2499,Z2499⟩,Z3616⟩,⟨⟨Z625,Z5040,Z625,Z625⟩,⟨(R u106 Z1749 106),(R Z5525 u93 93),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2741,Z6965,Z2741,Z2741⟩,Z3877⟩,⟨⟨(R Z809 u76 76),(R Z5140 u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1946,(R (R Z5679 u107 107) u127 127),Z1946,Z1946⟩,⟨(R u57 Z3031 57),(R Z7737 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4393 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4797 u76 76) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1135 7),(R Z5299 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2264 u42 42),Z6032,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3445⟩,⟨⟨(R u71 Z364 71),Z4926,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1554,(R Z5439 u117 117),Z1554,Z1554⟩,⟨Z2560,Z6416,Z2560,Z2560⟩,Z3677⟩,⟨⟨(R Z673 u30 30),(R Z5067 u84 84),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1794,(R (R Z5565 u93 93) u127 127),Z1794,Z1794⟩,⟨(R u126 Z2818 126),(R Z7097 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4044 u76 76)⟩,⟨⟨Z864,(R Z5167 u84 84),Z864,Z864⟩,⟨(R u7 Z1984 7),Z5730,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z3123 u116 116) u122 122),(R Z4477 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4826 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1203,(R Z5350 u90 90),Z1203,Z1203⟩,⟨Z2320,Z6116,Z2320,Z2320⟩,Z3522⟩,⟨⟨(R u65 Z427 65),(R Z4962 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5476 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2655,Z6532,Z2655,Z2655⟩,Z3757⟩,⟨⟨(R u7 Z710 7),(R Z5091 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1846,(R Z5594 u117 117),Z1846,Z1846⟩,⟨(R u56 (R u52 Z2897 52) 56),(R Z7448 u28 28),(R u56 (R u52 Z2897 52) 56),(R u56 (R u52 Z2897 52) 56)⟩,(R (R Z4187 u84 84) u127 127)⟩,⟨⟨Z926,(R (R Z5188 u84 84) u117 117),Z926,Z926⟩,⟨(R u56 Z2042 56),(R (R Z5795 u107 107) u127 127),(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u126 (R (R Z3210 u110 110) u122 122) 126),Z4623⟩⟩,⟨⟨⟨Z294,(R (R Z4869 u76 76) u107 107),Z294,Z294⟩,⟨Z1352,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1352,Z1352⟩,⟨(R u47 Z2407 47),Z6236,(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3572⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z4995,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R u65 Z1692 65),(R Z5498 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 (R u52 Z2678 52) 56),Z6676,(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩,Z3830⟩,⟨⟨Z764,(R Z5115 u84 84),Z764,Z764⟩,⟨Z1902,Z5641,Z1902,Z1902⟩,⟨(R u121 Z2957 121),(R Z7590 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4295 u90 90)⟩,⟨⟨Z1038,(R (R Z5234 u93 93) u127 127),Z1038,Z1038⟩,⟨(R u57 Z2097 57),(R Z5819 u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3325,(R Z4691 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4763 u76 76) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1105,(R Z5278 u107 107),Z1105,Z1105⟩,⟨Z2213,Z5855,Z2213,Z2213⟩,Z3415⟩,⟨⟨(R u71 Z331 71),(R (R Z4897 u76 76) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1459,(R Z5419 u93 93),Z1459,Z1459⟩,⟨(R (R Z2503 u110 110) u111 111),Z6332,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,Z3632⟩,⟨⟨(R Z646 u93 93),(R Z5047 u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u106 Z1755 106),(R Z5534 u93 93),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6981,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3881⟩,⟨⟨(R u1 Z817 1),(R (R Z5144 u84 84) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1951,Z5687,Z1951,Z1951⟩,⟨(R u121 Z3046 121),(R Z7749 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4407 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4801 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5308 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u106 Z2280 106),Z6048,(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3454⟩,⟨⟨(R u71 Z368 71),(R Z4940 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1566,Z5447,Z1566,Z1566⟩,⟨Z2605,Z6448,Z2605,Z2605⟩,Z3696⟩,⟨⟨Z679,(R (R Z5073 u84 84) u90 90),Z679,Z679⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z5570 u93 93),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u56 Z2827 56),Z7241,(R u56 Z2827 56),(R u56 Z2827 56)⟩,(R Z4087 u107 107)⟩,⟨⟨Z877,(R Z5172 u84 84),Z877,Z877⟩,⟨(R u7 Z1993 7),(R Z5737 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 (R u57 Z3130 57) 62),Z4523⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4840 u76 76) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5355 u90 90),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R (R Z2345 u110 110) u111 111),Z6148,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3530⟩,⟨⟨Z443,(R Z4968 u93 93),Z443,Z443⟩,⟨Z1638,Z5481,Z1638,Z1638⟩,⟨(R Z2662 u116 116),Z6572,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3764⟩,⟨⟨(R u7 Z719 7),(R Z5096 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u68 Z1853 68),Z5606,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2936 57),Z7482,(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4203⟩,⟨⟨Z958,(R Z5201 u90 90),Z958,Z958⟩,⟨Z2058,(R (R Z5801 u107 107) u127 127),Z2058,Z2058⟩,(R Z3233 u64 64),(R Z4635 u117 117)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R (R Z4874 u76 76) u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1364 u28 28),(R Z5391 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u47 Z2423 47),Z6252,(R u47 Z2423 47),(R u47 Z2423 47)⟩,Z3589⟩,⟨⟨Z547,Z5010,Z547,Z547⟩,⟨(R u65 Z1700 65),(R (R Z5505 u117 117) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 (R u52 Z2683 52) 56),Z6905,(R u56 (R u52 Z2683 52) 56),(R u56 (R u52 Z2683 52) 56)⟩,Z3858⟩,⟨⟨Z777,(R Z5121 u84 84),Z777,Z777⟩,⟨(R Z1921 u117 117),(R (R Z5649 u117 117) u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2961 121),(R Z7596 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4311 u90 90) u127 127)⟩,⟨⟨Z1049,Z5240,Z1049,Z1049⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5826,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3335,(R Z4715 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4731 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1077,Z5247,Z1077,Z1077⟩,⟨(R u106 Z2177 106),(R Z5833 u117 117),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3373⟩,⟨⟨(R u7 Z308 7),(R (R Z4879 u76 76) u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1389,(R Z5401 u90 90),Z1389,Z1389⟩,⟨(R u47 Z2459 47),Z6272,(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3596⟩,⟨⟨(R (R Z570 u4 4) u28 28),(R (R Z5028 u107 107) u127 127),(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,⟨(R Z1734 u42 42),(R Z5514 u93 93),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2723,Z6923,Z2723,Z2723⟩,Z3864⟩,⟨⟨Z798,(R Z5131 u84 84),Z798,Z798⟩,⟨Z1926,Z5661,Z1926,Z1926⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7689 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4782 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1118,Z5285,Z1118,Z1118⟩,⟨Z2250,(R Z5864 u117 117),Z2250,Z2250⟩,Z3427⟩,⟨⟨(R u7 Z338 7),(R Z4910 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1471 u30 30),(R (R Z5427 u93 93) u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u57 Z2524 57),Z6368,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3645⟩,⟨⟨Z652,(R Z5056 u127 127),Z652,Z652⟩,⟨Z1767,(R (R Z5557 u93 93) u107 107),Z1767,Z1767⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7003,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,(R (R Z3979 u76 76) u84 84)⟩,⟨⟨(R u65 Z847 65),(R (R Z5159 u84 84) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1971 u110 110),(R Z5698 u117 117),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3103,Z7778,Z3103,Z3103⟩,Z4427⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R Z4813 u76 76) u93 93),(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨Z1184,(R Z5325 u90 90),Z1184,Z1184⟩,⟨(R u47 Z2297 47),Z6068,(R u47 Z2297 47),(R u47 Z2297 47)⟩,Z3470⟩,⟨⟨(R u1 Z392 1),(R Z4952 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1585,(R Z5453 u127 127),Z1585,Z1585⟩,⟨(R (R Z2612 u116 116) u122 122),Z6472,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3733⟩,⟨⟨(R Z700 u110 110),(R (R Z5081 u84 84) u90 90),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1820,(R Z5579 u93 93),Z1820,Z1820⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z7258,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨Z909,(R Z5178 u84 84),Z909,Z909⟩,⟨(R u71 Z2010 71),(R Z5748 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),Z4548⟩⟩,⟨⟨⟨Z267,(R Z4847 u76 76),Z267,Z267⟩,⟨(R u121 Z1276 121),(R Z5366 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2362 62),Z6184,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3547⟩,⟨⟨(R u106 Z484 106),Z4983,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1654,(R Z5487 u127 127),Z1654,Z1654⟩,⟨(R u52 Z2668 52),Z6628,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3805⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5106 u84 84) u93 93) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1871,Z5626,Z1871,Z1871⟩,⟨(R u57 Z2944 57),(R Z7524 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z4227⟩,⟨⟨Z971,Z5214,Z971,Z971⟩,⟨(R Z2077 u120 120),(R Z5809 u107 107),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3317,Z4649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4750 u76 76) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1088,(R Z5254 u117 117),Z1088,Z1088⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z5841,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,Z3382⟩,⟨⟨(R u7 Z315 7),(R Z4884 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1427,(R (R Z5407 u90 90) u127 127),Z1427,Z1427⟩,⟨(R Z2480 u64 64),Z6296,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3613⟩,⟨⟨Z620,(R Z5032 u117 117),Z620,Z620⟩,⟨(R u106 Z1743 106),(R (R Z5520 u93 93) u127 127),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2735,Z6940,Z2735,Z2735⟩,Z3874⟩,⟨⟨(R Z805 u76 76),(R Z5136 u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1939,(R Z5675 u107 107),Z1939,Z1939⟩,⟨(R u57 Z3022 57),Z7714,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4387 u93 93) u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4793 u76 76) u90 90),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1127,Z5292,Z1127,Z1127⟩,⟨Z2260,Z5906,Z2260,Z2260⟩,Z3437⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R (R Z4920 u84 84) u127 127),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u126 Z1546 126),Z5435,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2542 121),Z6404,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3666⟩,⟨⟨Z657,(R (R Z5064 u84 84) u107 107),Z657,Z657⟩,⟨Z1788,(R Z5561 u93 93),Z1788,Z1788⟩,⟨(R u62 Z2792 62),Z7026,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z4035 u76 76) u117 117)⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5164 u84 84) u107 107) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1976 u110 110),(R Z5717 u107 107),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R (R Z3119 u116 116) u122 122),(R Z4455 u117 117)⟩⟩,⟨⟨⟨Z194,(R (R (R Z4822 u76 76) u93 93) u117 117),Z194,Z194⟩,⟨(R u56 Z1197 56),(R Z5340 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u47 Z2308 47),Z6104,(R u47 Z2308 47),(R u47 Z2308 47)⟩,Z3501⟩,⟨⟨(R u65 Z421 65),Z4959,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z5459,(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R u52 Z2623 52),Z6500,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3752⟩,⟨⟨(R Z704 u110 110),(R (R Z5086 u84 84) u90 90),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1829,(R (R Z5586 u93 93) u127 127),Z1829,Z1829⟩,⟨(R u56 (R u52 Z2885 52) 56),Z7337,(R u56 (R u52 Z2885 52) 56),(R u56 (R u52 Z2885 52) 56)⟩,(R Z4139 u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5183 u84 84) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2022 71),(R Z5790 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3201 126),(R (R Z4607 u107 107) u117 117)⟩⟩,⟨⟨⟨Z272,(R Z4854 u76 76),Z272,Z272⟩,⟨(R Z1312 u28 28),(R (R Z5382 u90 90) u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u47 Z2402 47),Z6208,(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3568⟩,⟨⟨Z515,(R Z4990 u127 127),Z515,Z515⟩,⟨(R u1 Z1666 1),(R Z5493 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u56 (R u52 Z2673 52) 56),Z6656,(R u56 (R u52 Z2673 52) 56),(R u56 (R u52 Z2673 52) 56)⟩,Z3820⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1893,Z5632,Z1893,Z1893⟩,⟨(R u121 Z2954 121),(R Z7578 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4279 u90 90) u107 107)⟩,⟨⟨Z1023,(R Z5227 u93 93),Z1023,Z1023⟩,⟨(R Z2082 u120 120),(R (R Z5816 u107 107) u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3322,(R Z4672 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z4759 u76 76) u84 84) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1101 u30 30),(R Z5264 u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u47 Z2200 47),(R Z5848 u117 117),(R u47 Z2200 47),(R u47 Z2200 47)⟩,Z3388⟩,⟨⟨(R u71 Z322 71),(R Z4892 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5413 u90 90) u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2500,Z6316,Z2500,Z2500⟩,Z3618⟩,⟨⟨Z626,(R Z5041 u127 127),Z626,Z626⟩,⟨Z1750,(R Z5526 u93 93),Z1750,Z1750⟩,⟨Z2743,Z6973,Z2743,Z2743⟩,Z3878⟩,⟨⟨(R Z810 u76 76),(R Z5141 u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1948,Z5681,Z1948,Z1948⟩,⟨(R u57 Z3032 57),(R Z7740 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4397 u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4798 u76 76) u90 90) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1137 7),Z5301,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2267,Z6036,Z2267,Z2267⟩,Z3446⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R Z4928 u107 107),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨Z1557,Z5441,Z1557,Z1557⟩,⟨(R u52 Z2576 52),Z6424,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3689⟩,⟨⟨(R Z675 u30 30),(R (R Z5069 u84 84) u117 117),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1797,(R Z5566 u93 93),Z1797,Z1797⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7128 u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R (R Z4047 u76 76) u127 127)⟩,⟨⟨Z866,(R (R Z5168 u84 84) u117 117),Z866,Z866⟩,⟨(R u47 (R u7 Z1986 7) 47),(R Z5731 u127 127),(R u47 (R u7 Z1986 7) 47),(R u47 (R u7 Z1986 7) 47)⟩,Z3124,(R Z4479 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4832 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1222,(R (R Z5351 u90 90) u127 127),Z1222,Z1222⟩,⟨Z2339,Z6120,Z2339,Z2339⟩,Z3524⟩,⟨⟨(R u65 Z428 65),(R Z4965 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5477 u107 107) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2658,(R Z6536 u28 28),Z2658,Z2658⟩,Z3760⟩,⟨⟨(R u7 Z713 7),(R (R Z5093 u84 84) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u68 Z1848 68),Z5596,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z7452 u28 28),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩,(R Z4191 u90 90)⟩,⟨⟨Z938,(R (R (R Z5189 u84 84) u117 117) u127 127),Z938,Z938⟩,⟨(R u56 Z2044 56),(R Z5796 u107 107),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3229,Z4624⟩⟩,⟨⟨⟨Z295,(R (R Z4870 u76 76) u107 107),Z295,Z295⟩,⟨Z1358,(R (R Z5388 u90 90) u107 107),Z1358,Z1358⟩,⟨(R u47 Z2413 47),Z6240,(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3574⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R Z5001 u127 127),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R u65 Z1694 65),(R Z5499 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 (R u52 Z2679 52) 56),Z6688,(R u56 (R u52 Z2679 52) 56),(R u56 (R u52 Z2679 52) 56)⟩,Z3833⟩,⟨⟨Z770,(R (R Z5118 u84 84) u107 107),Z770,Z770⟩,⟨Z1908,Z5645,Z1908,Z1908⟩,⟨(R u121 Z2958 121),(R Z7591 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4299 u90 90) u117 117)⟩,⟨⟨Z1041,Z5235,Z1041,Z1041⟩,⟨(R u57 Z2100 57),Z5821,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3326,(R Z4695 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z4766 u76 76) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1106,(R Z5279 u107 107),Z1106,Z1106⟩,⟨Z2242,(R Z5856 u127 127),Z2242,Z2242⟩,Z3420⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u87 87),(R (R Z4899 u76 76) u117 117),(R (R u71 (R Z333 u67 67) 71) u87 87),(R (R u71 (R Z333 u67 67) 71) u87 87)⟩,⟨Z1461,(R (R Z5422 u93 93) u107 107),Z1461,Z1461⟩,⟨(R (R Z2504 u110 110) u111 111),Z6335,(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,Z3633⟩,⟨⟨Z647,Z5049,Z647,Z647⟩,⟨(R u106 Z1756 106),(R Z5540 u93 93),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u62 Z2777 62),(R Z6982 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3882⟩,⟨⟨(R u1 Z823 1),(R Z5146 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1954,(R Z5689 u117 117),Z1954,Z1954⟩,⟨(R u121 Z3048 121),(R Z7750 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4408 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4805 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5309 u117 117) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u106 Z2282 106),Z6052,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3455⟩,⟨⟨(R u71 Z369 71),(R Z4941 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1568,Z5448,Z1568,Z1568⟩,⟨(R (R Z2607 u116 116) u122 122),Z6452,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3716⟩,⟨⟨Z680,(R (R Z5076 u84 84) u90 90),Z680,Z680⟩,⟨(R (R Z1816 u67 67) u107 107),(R (R Z5571 u93 93) u127 127),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨(R u56 Z2830 56),Z7244,(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z4091⟩,⟨⟨Z879,(R Z5173 u84 84),Z879,Z879⟩,⟨(R u47 (R u7 Z1995 7) 47),(R Z5739 u117 117),(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,(R u62 (R u57 Z3131 57) 62),Z4524⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4842 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5356 u90 90),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R Z2347 u111 111),Z6168,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3531⟩,⟨⟨Z452,(R Z4971 u93 93),Z452,Z452⟩,⟨Z1640,Z5482,Z1640,Z1640⟩,⟨(R Z2663 u116 116),Z6576,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3778⟩,⟨⟨(R u47 (R u7 Z720 7) 47),(R Z5097 u84 84),(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨(R u68 Z1857 68),(R Z5617 u107 107),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 Z2937 57),(R Z7491 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R Z4219 u107 107)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z5202 u90 90),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z2061,(R Z5802 u107 107),Z2061,Z2061⟩,(R u126 Z3302 126),Z4643⟩⟩,⟨⟨⟨(R u7 Z303 7),(R (R (R Z4875 u76 76) u107 107) u127 127),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1365 u28 28),(R (R Z5393 u90 90) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u47 Z2425 47),(R Z6256 u28 28),(R u47 Z2425 47),(R u47 Z2425 47)⟩,Z3591⟩,⟨⟨Z550,(R Z5021 u107 107),Z550,Z550⟩,⟨(R u65 Z1703 65),(R Z5508 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u56 (R u52 Z2684 52) 56),Z6911,(R u56 (R u52 Z2684 52) 56),(R u56 (R u52 Z2684 52) 56)⟩,Z3859⟩,⟨⟨Z779,(R Z5125 u84 84),Z779,Z779⟩,⟨(R Z1922 u117 117),(R Z5652 u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2962 121),Z7598,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4316 u93 93)⟩,⟨⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z5241,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5827 u127 127),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3337,(R Z4716 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21542 ok21542)
