import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s41382 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342667) (lf 7305703374689027883040) (lf 57349)) (node (lf 123705863954589) (lf 8486529180390187106332) (lf 123705863954589) (lf 123705863954589)) (node (lf 13758963909) (lf 8412724203990356328502) (lf 13758963909) (lf 13758963909)) (node (lf 9076870068535266394310) (lf 1130525563267301412) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 106507) (lf 3473789) (lf 855785096081817648) (lf 106507)) (node (lf 26940786663433) (lf 112157300195368) (lf 26940786663433) (lf 26940786663433)) (node (lf 99739700883462732043010058) (lf 1116998268757950528) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040902862) (lf 6051198663690790535176) (lf 16040902862) (lf 16040902862))) (node (node (lf 12013707411) (lf 1008911878707740736) (lf 8781695136252470034526) (lf 12013707411)) (node (lf 12282388627) (lf 900814490588217388) (lf 12282388627) (lf 12282388627)) (node (lf 14497120404) (lf 1026943867054456918) (lf 14497120404) (lf 14497120404)) (node (lf 1007707) (lf 8191327221019652587528) (lf 1007707) (lf 1007707))) (node (node (lf 87421711769747) (lf 774704903854850076) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738356211743) (lf 112155958018100) (lf 35738356211743) (lf 35738356211743)) (node (lf 123710025179297) (lf 1130491476795719692) (lf 123710025179297) (lf 123710025179297)) (node (lf 3277083) (lf 8191327227616722354196) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1204359) (lf 3391835) (lf 8781695102167609573408) (lf 1204359)) (node (lf 1351843) (lf 94565113888808) (lf 1351843) (lf 1351843)) (node (lf 98531217821735768226848774) (lf 8265042167208377647162) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7047258153) (lf 101166881923120) (lf 7047258153) (lf 7047258153))) (node (node (lf 774704907479523460) (lf 94567060045864) (lf 8781541988576371720240) (lf 774704907479523460)) (node (lf 26941055082509) (lf 123152416636968) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939107644646129676) (lf 8486421118188385828936) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1007715) (lf 6051225685288554807304) (lf 1007715) (lf 1007715))) (node (node (lf 1286293) (lf 123154362794070) (lf 1286293) (lf 1286293)) (node (lf 11437512780695877238806) (lf 1008900880974168108) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1549304248956297288) (lf 15301640282) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 141303889002688) (lf 8559955859918876213260) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 51129505521677) (lf 7084369465202851627036) (lf 51129505521677) (lf 51129505521677)) (node (lf 175926223028256) (lf 136347495645236) (lf 175926223028256) (lf 175926223028256)) (node (lf 15369789635) (lf 1130500273425743892) (lf 15369789635) (lf 15369789635)) (node (lf 3309863) (lf 828759098526138390) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630683653) (lf 3359079) (lf 891813892295540772) (lf 4630683653)) (node (lf 55528088969221) (lf 918834384642424872) (lf 55528088969221) (lf 55528088969221)) (node (lf 48933166964745) (lf 8412724206189379584058) (lf 48933166964745) (lf 48933166964745)) (node (lf 136355080077512) (lf 118759604789336) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1302673) (lf 327691) (lf 999907981276201030) (lf 1302673)) (node (lf 130303739076749) (lf 94563771777068) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989319) (lf 1026930673317609544) (lf 6375989319) (lf 6375989319)) (node (lf 1126035161941164210) (lf 828753600028393480) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 12416376981) (lf 125351439925259) (lf 12416376981) (lf 12416376981)) (node (lf 9076653869361651925158) (lf 136350985551916) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357895706) (lf 136354743648356) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178761) (lf 882806691430170636) (lf 3178761) (lf 3178761))) (node (node (lf 846764701413179532) (lf 8265006121918684200988) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 7121298999747529801888) (lf 8264979114614571089974) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 128108474179749) (lf 1130531059885998102) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522869) (lf 8781541974282720559126) (lf 3522869) (lf 3522869)))) (node (node (node (lf 581639) (lf 3424627) (lf 855785095410728998) (lf 581639)) (node (lf 56628540153895) (lf 1026926274868150312) (lf 56628540153895) (lf 56628540153895)) (node (lf 128106595147913) (lf 109964048269376) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315693645) (lf 1130531063375659082) (lf 7315693645) (lf 7315693645))) (node (node (lf 401425) (lf 425995) (lf 8781541996272953114686) (lf 401425)) (node (lf 35737416572945) (lf 7527109346167288709164) (lf 35737416572945) (lf 35737416572945)) (node (lf 794697) (lf 13690945612) (lf 794697) (lf 794697)) (node (lf 1693419988264583272) (lf 972878683709308936) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14564139145) (lf 837755296490520604) (lf 14564139145) (lf 14564139145)) (node (lf 12819325107) (lf 900825483422728244) (lf 12819325107) (lf 12819325107)) (node (lf 12913153249393488019486) (lf 1130494775062216712) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3293455) (lf 8191093040436098662420) (lf 3293455) (lf 3293455))) (node (node (lf 10671579287) (lf 112160655638556) (lf 10671579287) (lf 10671579287)) (node (lf 14161600707) (lf 918834385582129206) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777123) (lf 1130494776672829472) (lf 131407277777123) (lf 131407277777123)) (node (lf 3440961) (lf 891813891624452122) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 548869) (lf 3211601) (lf 891813892027105312) (lf 548869)) (node (lf 12953329821) (lf 1035913683316555804) (lf 12953329821) (lf 12953329821)) (node (lf 125907571875973) (lf 1026920777712959542) (lf 125907571875973) (lf 125907571875973)) (node (lf 9076870068535266164902) (lf 1130500274633703462) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42334217805837) (lf 9060024331) (lf 972878686393663536) (lf 42334217805837)) (node (lf 57727649128485) (lf 123151745466408) (lf 57727649128485) (lf 57727649128485)) (node (lf 113263389532354) (lf 123158187999296) (lf 113263389532354) (lf 113263389532354)) (node (lf 909421) (lf 7231790284410349322248) (lf 909421) (lf 909421))) (node (node (lf 14161207443) (lf 918844280247222279) (lf 14161207443) (lf 14161207443)) (node (lf 1387172460461703204) (lf 8265060173910305767468) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 52232641470487) (lf 125351439925334) (lf 52232641470487) (lf 52232641470487)) (node (lf 893021) (lf 5682263784414951669772) (lf 893021) (lf 893021))) (node (node (lf 86871888846994) (lf 94568469331996) (lf 86871888846994) (lf 86871888846994)) (node (lf 11732412989545260630046) (lf 1035940071326974004) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123709958062240) (lf 138001058463756) (lf 123709958062240) (lf 123709958062240)) (node (lf 3440925) (lf 7305604289999667413014) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597587) (lf 3178845) (lf 7305658340891777351716) (lf 1597587)) (node (lf 12013854883) (lf 102258474123304) (lf 12013854883) (lf 12013854883)) (node (lf 8486430125394151096454) (lf 918836584605384762) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8121032777) (lf 891809491497566256) (lf 8121032777) (lf 8121032777))) (node (node (lf 918828892453707908) (lf 102263641554984) (lf 882809992917844030) (lf 918828892453707908)) (node (lf 1351139264859242508) (lf 125351439925288) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 112713499443340) (lf 1008916274136924232) (lf 112713499443340) (lf 112713499443340)) (node (lf 679987) (lf 8781343808202534502408) (lf 679987) (lf 679987))) (node (node (lf 47832447049751) (lf 704523) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015777091751) (lf 8412724198492798189612) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711885001) (lf 8486529217773582450784) (lf 16711885001) (lf 16711885001)) (node (lf 3227907) (lf 8191048000041778364428) (lf 3227907) (lf 3227907))) (node (node (lf 10478164980977407000588) (lf 8412535038512355262492) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691421873) (lf 1117015860944044084) (lf 106115691421873) (lf 106115691421873)) (node (lf 1876069) (lf 1130534358286712852) (lf 1876069) (lf 1876069)) (node (lf 3391789) (lf 8560081966206000955414) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074084997) (lf 3441003) (lf 7305766427282834440228) (lf 11074084997)) (node (lf 88255274378863047984037892) (lf 1035927976698888232) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4899512329) (lf 9150611983537613340730) (lf 4899512329) (lf 4899512329)) (node (lf 109412288176133265261609034) (lf 138004682702958) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1695903) (lf 1026915279751708683) (lf 1044946176573243466) (lf 1695903)) (node (lf 7449485359) (lf 94565113954348) (lf 7449485359) (lf 7449485359)) (node (lf 14966972619) (lf 1117002666804592712) (lf 14966972619) (lf 14966972619)) (node (lf 8121147495) (lf 8560036922513145774088) (lf 8121147495) (lf 8121147495))) (node (node (lf 14563942551) (lf 15301640203) (lf 14563942551) (lf 14563942551)) (node (lf 9076653868811560468630) (lf 918834384642424884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869853) (lf 137999045009434) (lf 6241869853) (lf 6241869853)) (node (lf 3293449) (lf 1044936278015803404) (lf 3293449) (lf 3293449))) (node (node (lf 4228128799) (lf 7527172387765978988572) (lf 4228128799) (lf 4228128799)) (node (lf 9445602264933327044768) (lf 7379562420672666271798) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1062975421309026468) (lf 1130494776270176282) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3359035) (lf 6051252716781923729434) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1630343) (lf 3408249) (lf 972878685722574886) (lf 1630343)) (node (lf 88859811120682653817520134) (lf 918844280247222312) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107668906121) (lf 8412634137495366893632) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906676909) (lf 1130534363252768862) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805715081) (lf 918834384642424839) (lf 8191327254005001420868) (lf 10805715081)) (node (lf 105564995944592) (lf 864785692495446060) (lf 105564995944592) (lf 105564995944592)) (node (lf 5839151171) (lf 123158993305676) (lf 5839151171) (lf 5839151171)) (node (lf 136905775456441) (lf 7305766411889671651336) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 972878684649324680) (lf 85767947091996) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 9224227824150620029082) (lf 1008911876090232884) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15034212510) (lf 1130507969201946632) (lf 15034212510) (lf 15034212510)) (node (lf 3227925) (lf 7305703368091958116372) (lf 3227925) (lf 3227925))) (node (node (lf 14966579351) (lf 10469687324) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 918834386655871030) (lf 1613893) (lf 1613893)) (node (lf 131407277777095) (lf 1130514567882424352) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178821) (lf 8191210137324945391642) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 286739) (lf 3277139) (lf 7305766425083811184672) (lf 286739)) (node (lf 15100813457) (lf 94561490010152) (lf 15100813457) (lf 15100813457)) (node (lf 15369543813) (lf 126456051843126) (lf 15369543813) (lf 15369543813)) (node (lf 66527500755045) (lf 1130507971215212582) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 81000834017453136398098442) (lf 123154362793995) (lf 7305766433879904206896) (lf 81000834017453136398098442)) (node (lf 10920940892388331929608) (lf 704552) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1679437) (lf 126456722931776) (lf 1679437) (lf 1679437)) (node (lf 909361) (lf 8781316786604770230280) (lf 909361) (lf 909361))) (node (node (lf 1220629) (lf 1035937874518523976) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 112161729380396) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 16643981398) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056381) (lf 6493920523659648335884) (lf 2056381) (lf 2056381))) (node (node (lf 1286173) (lf 900805692213329948) (lf 1286173) (lf 1286173)) (node (lf 864796144299327646) (lf 6040502324) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1859683) (lf 972854493581082636) (lf 1859683) (lf 1859683)) (node (lf 3244321) (lf 6125057705276382412822) (lf 3244321) (lf 3244321)))) (node (node (node (lf 872488965) (lf 3342687) (lf 7010555471708161441828) (lf 872488965)) (node (lf 1351717) (lf 5771788328) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 9150503897146556252218) (lf 1646665) (lf 1646665)) (node (lf 136904835916005) (lf 1130522265537675312) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 253963) (lf 123154362794024) (lf 1044939579503476798) (lf 253963)) (node (lf 11879686285) (lf 1117019159478976552) (lf 11879686285) (lf 11879686285)) (node (lf 1695823) (lf 1008916274136957000) (lf 1695823) (lf 1695823)) (node (lf 2023635) (lf 6125057697579801018376) (lf 2023635) (lf 2023635))) (node (node (lf 10256777044239291965446) (lf 1106010) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 135802102669479) (lf 123156845821996) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272265) (lf 126458870415456) (lf 15101272265) (lf 15101272265)) (node (lf 3318163) (lf 7453223273088327909388) (lf 3318163) (lf 3318163))) (node (node (lf 103914654638235) (lf 7527109337371195686940) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115691323553) (lf 1117018059967332404) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731139018789) (lf 1130494776001740822) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178801) (lf 972878684648833046) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221601413) (lf 3375473) (lf 8191327236412815376420) (lf 13221601413)) (node (lf 125355869642914) (lf 102260621656104) (lf 125355869642914) (lf 125355869642914)) (node (lf 5973286921) (lf 136351925076026) (lf 5973286921) (lf 5973286921)) (node (lf 1941613) (lf 1130525565012131902) (lf 1941613) (lf 1941613))) (node (node (lf 2214731789) (lf 109960223064116) (lf 1044957171689521246) (lf 2214731789)) (node (lf 1450033) (lf 7527091331768779194412) (lf 1450033) (lf 1450033)) (node (lf 16040845519) (lf 1008918473160179788) (lf 16040845519) (lf 16040845519)) (node (lf 7986798647) (lf 7305703361494888349704) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805747849) (lf 1106026) (lf 10805747849) (lf 10805747849)) (node (lf 16711688377) (lf 1026920777309929524) (lf 16711688377) (lf 16711688377)) (node (lf 12839366271999406604316) (lf 138002266234954) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3244301) (lf 8191327223218675843084) (lf 3244301) (lf 3244301))) (node (node (lf 6375596059) (lf 900805694495195164) (lf 6375596059) (lf 6375596059)) (node (lf 5033730115) (lf 105565330604086) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616103) (lf 1130511268944838682) (lf 61029942616103) (lf 61029942616103)) (node (lf 3522875) (lf 6493992588950267789338) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9740205138888510980100) (lf 3506553) (lf 7305766428382346068006) (lf 9740205138888510980100)) (node (lf 100066766635142) (lf 1035937872303685672) (lf 100066766635142) (lf 100066766635142)) (node (lf 1044953874296258696) (lf 105559156768832) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7449960551) (lf 6124949611188743929864) (lf 7449960551) (lf 7449960551))) (node (node (lf 1204243) (lf 1026920779659116598) (lf 8560262136579375169606) (lf 1204243)) (node (lf 12886352016) (lf 9150449846254446313516) (lf 12886352016) (lf 12886352016)) (node (lf 1728659) (lf 1035940071595622476) (lf 1728659) (lf 1728659)) (node (lf 136904835801273) (lf 7305793433487435923464) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 50029725442067) (lf 85769020833820) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953559213) (lf 12885426228) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 1130525561388253192) (lf 1843297) (lf 1843297)) (node (lf 3211543) (lf 1044936278552674324) (lf 3211543) (lf 3211543))) (node (node (lf 53330676293661) (lf 85769021243420) (lf 53330676293661) (lf 53330676293661)) (node (lf 97926681079912863791333380) (lf 1026920777310191670) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608413863) (lf 792723702222815268) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162439) (lf 6493992592248802672672) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1106053) (lf 3227993) (lf 7969903254934091546656) (lf 1106053)) (node (lf 2617548835) (lf 94563771711528) (lf 2617548835) (lf 2617548835)) (node (lf 56630687883331) (lf 864793390150582330) (lf 56630687883331) (lf 56630687883331)) (node (lf 7047274537) (lf 1130522264866586662) (lf 7047274537) (lf 7047274537))) (node (node (lf 95118293049477) (lf 1026906486007955484) (lf 7305793455477668479024) (lf 95118293049477)) (node (lf 1523884) (lf 136347495645224) (lf 1523884) (lf 1523884)) (node (lf 42336231399437) (lf 918844280918343752) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657385143260479536) (lf 828744803935240200) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1243008891726479364) (lf 1035940073541779532) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 65425170161703) (lf 1035922479141011500) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526426882121) (lf 1117015860944044122) (lf 66526426882121) (lf 66526426882121)) (node (lf 140754267504828) (lf 7305577262904345001996) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 15944730714125) (lf 1008892084880834588) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015844192414) (lf 136347495612468) (lf 105015844192414) (lf 105015844192414)) (node (lf 6778806307) (lf 1130488178797658132) (lf 6778806307) (lf 6778806307)) (node (lf 3162407) (lf 828753600967917590) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3391845) (lf 7969786163542802956324) (lf 1409392645)) (node (lf 24741763391493) (lf 136347495333928) (lf 24741763391493) (lf 24741763391493)) (node (lf 5973286983) (lf 12482953274) (lf 5973286983) (lf 5973286983)) (node (lf 1117020816129425608) (lf 1130534360165761072) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 647199) (lf 126450682626059) (lf 999906881764573252) (lf 647199)) (node (lf 15906218125) (lf 819749693805723692) (lf 15906218125) (lf 15906218125)) (node (lf 909391) (lf 8486511190180933402696) (lf 909391) (lf 909391)) (node (lf 2056371) (lf 7969732104954111623176) (lf 2056371) (lf 2056371))) (node (node (lf 100615985488019) (lf 1117015861950873696) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015642742935) (lf 125355869110316) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909840411) (lf 9150621013826612281444) (lf 52232909840411) (lf 52232909840411)) (node (lf 3449251) (lf 828759097855049740) (lf 3449251) (lf 3449251))) (node (node (lf 720662262378037388) (lf 7379562406379015110684) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115557105825) (lf 868404) (lf 106115557105825) (lf 106115557105825)) (node (lf 107598678076771388835266596) (lf 1130512368188047382) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375413) (lf 7969849206241004863510) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1105927) (lf 3482023) (lf 7305703377987562766374) (lf 1105927)) (node (lf 1368103) (lf 918839882200645672) (lf 1368103) (lf 1368103)) (node (lf 128106595147973) (lf 8265042170506912530496) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742765) (lf 1130514570432561222) (lf 7315742765) (lf 7315742765))) (node (node (lf 3288473609) (lf 125351036878859) (lf 7969876249829001691198) (lf 3288473609)) (node (lf 4362477615) (lf 8486322023603420708908) (lf 4362477615) (lf 4362477615)) (node (lf 6510190665) (lf 1008918473160212556) (lf 6510190665) (lf 6510190665)) (node (lf 16577781943) (lf 8781442887394336833544) (lf 16577781943) (lf 16577781943))) (node (node (lf 14564139157) (lf 16643981323) (lf 14564139157) (lf 14564139157)) (node (lf 1414197357364863026) (lf 1008908577555300404) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 53332690001951) (lf 1130485978969063432) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162383) (lf 8191029990041315360788) (lf 3162383) (lf 3162383))) (node (node (lf 10805829787) (lf 8265060165114212745244) (lf 10805829787) (lf 10805829787)) (node (lf 13624713411) (lf 8486403093894271664182) (lf 13624713411) (lf 13624713411)) (node (lf 65428391780391) (lf 1130525562596212762) (lf 65428391780391) (lf 65428391780391)) (node (lf 3309887) (lf 828753601236353050) (lf 3309887) (lf 3309887)))) (node (node (node (lf 9731907717) (lf 3375485) (lf 8191246172719034187814) (lf 9731907717)) (node (lf 1035927981061849222) (lf 112156226453544) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 50032947060803) (lf 12885606464) (lf 50032947060803) (lf 50032947060803)) (node (lf 7449927727) (lf 7969624018563054534664) (lf 7449927727) (lf 7449927727))) (node (node (lf 5570207763) (lf 102263641784378) (lf 8191327257303536304202) (lf 5570207763)) (node (lf 3557187603) (lf 900814489514475564) (lf 3557187603) (lf 3557187603)) (node (lf 14497235140) (lf 136353133035596) (lf 14497235140) (lf 14497235140)) (node (lf 1121531562716496056) (lf 7969885227341442498568) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 50031738707987) (lf 6715389547731715719196) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738356244535) (lf 1008916274136809524) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321753) (lf 666609718919331852) (lf 6510321753) (lf 6510321753)) (node (lf 3326231) (lf 7453376399873705295892) (lf 3326231) (lf 3326231))) (node (node (lf 87046201075363972919820304) (lf 8486511165991677591580) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125907571876035) (lf 1026920777310224438) (lf 125907571876035) (lf 125907571876035)) (node (lf 135805726941383) (lf 138001058660388) (lf 135805726941383) (lf 135805726941383)) (node (lf 3293511) (lf 8191093047033168429088) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 90117) (lf 3457357) (lf 8560081971703559094304) (lf 90117)) (node (lf 12953329823) (lf 1026906484061798428) (lf 12953329823) (lf 12953329823)) (node (lf 125907840344261) (lf 8486511180285328752694) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266394278) (lf 1044925281758674980) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 221195) (lf 3506557) (lf 882806693846089776) (lf 221195)) (node (lf 57727649128487) (lf 1117004865827602472) (lf 57727649128487) (lf 57727649128487)) (node (lf 99740291179273090748661770) (lf 12885639232) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1958094) (lf 6124985639985762959368) (lf 1958094) (lf 1958094))) (node (node (lf 14161191059) (lf 1035933476472012864) (lf 14161191059) (lf 14161191059)) (node (lf 12550824099) (lf 109962706092076) (lf 12550824099) (lf 12550824099)) (node (lf 52232775721031) (lf 1035951066443415638) (lf 52232775721031) (lf 52232775721031)) (node (lf 1007675) (lf 8560262102494514708488) (lf 1007675) (lf 1007675))) (node (node (lf 102815008792731) (lf 8264916049926136627228) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638576148527) (lf 112156226453556) (lf 34638576148527) (lf 34638576148527)) (node (lf 141302345490593) (lf 1130493675819008012) (lf 141302345490593) (lf 141302345490593)) (node (lf 3326235) (lf 8560262109091584475156) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1335431) (lf 3440987) (lf 6494001601647080685604) (lf 1335431)) (node (lf 12013838499) (lf 1116987273641295912) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768159698950) (lf 8486403096093294919738) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500738633) (lf 138001058758704) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 918820095555379332) (lf 9060122664) (lf 8191327243009885143088) (lf 918820095555379332)) (node (lf 59926672416805) (lf 1117015860944044072) (lf 59926672416805) (lf 59926672416805)) (node (lf 112713566560397) (lf 918844282260521032) (lf 112713566560397) (lf 112713566560397)) (node (lf 1007667) (lf 6125012661583527231496) (lf 1007667) (lf 1007667))) (node (node (lf 1220741) (lf 125353386082390) (lf 1220741) (lf 1220741)) (node (lf 105015777091763) (lf 94565114265644) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101272265) (lf 15435874394) (lf 15101272265) (lf 15101272265)) (node (lf 3162371) (lf 8781316788803793485836) (lf 3162371) (lf 3162371))) (node (node (lf 51129237020685) (lf 7527091322972686172188) (lf 51129237020685) (lf 51129237020685)) (node (lf 1441187619047604256) (lf 737332) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15369789603) (lf 1130507970007253012) (lf 15369789603) (lf 15369789603)) (node (lf 3408169) (lf 7231916392896497319958) (lf 3408169) (lf 3408169)))) (node (node (node (lf 4630814725) (lf 3457383) (lf 972878685588357156) (lf 4630814725)) (node (lf 29140078338053) (lf 100061329932328) (lf 29140078338053) (lf 29140078338053)) (node (lf 57729259986953) (lf 1008908578226700346) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030211084363) (lf 118759604838488) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1695889) (lf 94561490010123) (lf 1044943977549987910) (lf 1695889)) (node (lf 8707709976289488437388) (lf 94564040212524) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449731143) (lf 9150611991234194735176) (lf 7449731143) (lf 7449731143)) (node (lf 991349) (lf 7010510420318724866056) (lf 991349) (lf 991349))) (node (node (lf 14563860629) (lf 1117018060974129252) (lf 14563860629) (lf 14563860629)) (node (lf 9076653869361651925142) (lf 837769590141796404) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584816600607743361050) (lf 15435907174) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3211529) (lf 891813890684928012) (lf 3211529) (lf 3211529))) (node (node (lf 1302559) (lf 8412580074508629049372) (lf 1302559) (lf 1302559)) (node (lf 9445602264933595545776) (lf 8412553067204515938358) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1062977070778040516) (lf 1130534358420930582) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3359031) (lf 8191327228716233981974) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122439) (lf 3506547) (lf 882806693175001126) (lf 1122439)) (node (lf 56628540203047) (lf 105560230330408) (lf 56628540203047) (lf 56628540203047)) (node (lf 128107668906181) (lf 918839882871832640) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315693613) (lf 1130534361910591562) (lf 7315693613) (lf 7315693613))) (node (node (lf 9731940489) (lf 864791193073483830) (lf 8191327250706466537534) (lf 9731940489)) (node (lf 4362477609) (lf 837764095804915756) (lf 4362477609) (lf 4362477609)) (node (lf 12396644405983100600336) (lf 8412724216084984234060) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 1693419988264583256) (lf 999900281473581064) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 828750302433935496) (lf 864776894657396764) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 105015911276699) (lf 918839882200645684) (lf 105015911276699) (lf 105015911276699)) (node (lf 12913148743045081579550) (lf 792708309462679560) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3326223) (lf 6494001592850987663380) (lf 3326223) (lf 3326223))) (node (node (lf 12819095707) (lf 85767947468828) (lf 12819095707) (lf 12819095707)) (node (lf 15235342531) (lf 8265060179407863906358) (lf 15235342531) (lf 15235342531)) (node (lf 128108608643271) (lf 1130500274231050272) (lf 128108608643271) (lf 128108608643271)) (node (lf 3473729) (lf 999900282681540634) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 155659) (lf 3244369) (lf 972878685319921696) (lf 155659)) (node (lf 15100813469) (lf 126454307012636) (lf 15100813469) (lf 15100813469)) (node (lf 15369609413) (lf 9150611981338590085174) (lf 15369609413) (lf 15369609413)) (node (lf 9076870067985174806694) (lf 101166210785318) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 80999653353768227677749252) (lf 100064618266635) (lf 999900284157935664) (lf 80999653353768227677749252)) (node (lf 57727112224777) (lf 125351037157416) (lf 57727112224777) (lf 57727112224777)) (node (lf 13826097355) (lf 1026926275271098432) (lf 13826097355) (lf 13826097355)) (node (lf 7449976881) (lf 7305577260705321746440) (lf 7449976881) (lf 7449976881))) (node (node (lf 12013756563) (lf 109960223178824) (lf 12013756563) (lf 12013756563)) (node (lf 1387172460461703188) (lf 8412634126500250615852) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 52232641372183) (lf 15301640278) (lf 52232641372183) (lf 52232641372183)) (node (lf 1711434936395595868) (lf 5903624713299868942348) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 102265185861787) (lf 819740897712701468) (lf 102265185861787) (lf 102265185861787)) (node (lf 106115691405495) (lf 112157300195380) (lf 106115691405495) (lf 106115691405495)) (node (lf 1153045214564909216) (lf 1130507969470382092) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3522845) (lf 7010483406417541988374) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597603) (lf 3162463) (lf 7969741127546529169444) (lf 1597603)) (node (lf 15235080355) (lf 105557411659816) (lf 15235080355) (lf 15235080355)) (node (lf 1035937878814244998) (lf 8265060181606887161914) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8121032745) (lf 1130512369932877872) (lf 8121032745) (lf 8121032745))) (node (node (lf 253969) (lf 109960223064104) (lf 891817192172601406) (lf 253969)) (node (lf 11068532859376786243596) (lf 1117018059967332392) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 129756131049612) (lf 1026930672914841672) (lf 129756131049612) (lf 129756131049612)) (node (lf 111830139851395718072385586) (lf 6051252706886319079432) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10256632915856606773254) (lf 126452897726554) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015777091735) (lf 8486511174787770613804) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777865) (lf 1026943867457142880) (lf 1777865) (lf 1777865)) (node (lf 3252619) (lf 7305631306099873546252) (lf 3252619) (lf 3252619))) (node (node (lf 10478164982626875768844) (lf 819740901202378780) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 106115691421857) (lf 15033172020) (lf 106115691421857) (lf 106115691421857)) (node (lf 57731139264549) (lf 1130488178931875862) (lf 57731139264549) (lf 57731139264549)) (node (lf 3440941) (lf 8781442895090918227990) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221568645) (lf 3457387) (lf 8191210142822503530532) (lf 13221568645)) (node (lf 125905692565667) (lf 100062672109608) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166948361) (lf 125356808634426) (lf 48933166948361) (lf 48933166948361)) (node (lf 13355992209000642732130) (lf 1130511271360757822) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 113260302041222) (lf 94565113888779) (lf 999917876880851032) (lf 113260302041222)) (node (lf 4228243495) (lf 1116987273641361452) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 13422641224) (lf 16040714443) (lf 16040714443)) (node (lf 8121147479) (lf 828759097586614280) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416376969) (lf 15436144742) (lf 12416376969) (lf 12416376969)) (node (lf 12953526455) (lf 100061329932340) (lf 12953526455) (lf 12953526455)) (node (lf 6510321741) (lf 137999850315814) (lf 6510321741) (lf 6510321741)) (node (lf 3326217) (lf 8191210129628363997196) (lf 3326217) (lf 3326217))) (node (node (lf 6375612447) (lf 900805693421453340) (lf 6375612447) (lf 6375612447)) (node (lf 9445602263833815416992) (lf 7527136373262611120182) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1062977070777794724) (lf 1130500273828397082) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3391803) (lf 7010483408616565243930) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122313) (lf 3424633) (lf 999900283486847014) (lf 1122313)) (node (lf 88859811120685952419553286) (lf 109956934729768) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1044953874296258756) (lf 918839884214009920) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15906480301) (lf 1130534363923857512) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879456905) (lf 918834384642424843) (lf 8560262135479863541828) (lf 11879456905)) (node (lf 12886352044) (lf 8265006130714777223212) (lf 12886352044) (lf 12886352044)) (node (lf 5839151123) (lf 1026932872340865100) (lf 5839151123) (lf 5839151123)) (node (lf 141303956185305) (lf 7969849198544423469064) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 972878685320429704) (lf 1008892084880736284) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12953559227) (lf 1026926274868150324) (lf 12953559227) (lf 12953559227)) (node (lf 123160269275294) (lf 1130512367248523272) (lf 123160269275294) (lf 123160269275294)) (node (lf 3277077) (lf 7969786154746709934100) (lf 3277077) (lf 3277077))) (node (node (lf 14966841503) (lf 1008892084881145884) (lf 14966841503) (lf 14966841503)) (node (lf 55530505150531) (lf 9150503894947532996662) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407277777063) (lf 1130525562998865952) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195205) (lf 7305793443383040573466) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548883) (lf 3359063) (lf 7969849211738563002400) (lf 548883)) (node (lf 15101075617) (lf 819749693805658152) (lf 15101075617) (lf 15101075617)) (node (lf 8412634141899923931268) (lf 12214681654) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273498665) (lf 1130511269750145062) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 95118293082253) (lf 1105931) (lf 7969849220534656024624) (lf 95118293082253)) (node (lf 10920940892388331913224) (lf 123151745499176) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 5167996997) (lf 1116998268758081600) (lf 5167996997) (lf 5167996997)) (node (lf 893033) (lf 6051207670890045292552) (lf 893033) (lf 893033))) (node (node (lf 29139004465171) (lf 1117002667811340360) (lf 29139004465171) (lf 29139004465171)) (node (lf 34638307680295) (lf 94564040491052) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777753) (lf 1026943867054456922) (lf 1777753) (lf 1777753)) (node (lf 2105581) (lf 828743704692031500) (lf 2105581) (lf 2105581))) (node (node (lf 18143888236565) (lf 918820090991247388) (lf 18143888236565) (lf 18143888236565)) (node (lf 105565935583414) (lf 123151745466420) (lf 105565935583414) (lf 105565935583414)) (node (lf 6913040483) (lf 1130525561656688652) (lf 6913040483) (lf 6913040483)) (node (lf 3277089) (lf 6493992586751244533782) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1409359877) (lf 3490145) (lf 7231916400593078714404) (lf 1409359877)) (node (lf 29139809902627) (lf 6040223784) (lf 29139809902627) (lf 29139809902627)) (node (lf 4899528773) (lf 112162668904506) (lf 4899528773) (lf 4899528773)) (node (lf 128108608659657) (lf 999895882152001584) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 385035) (lf 125351036780551) (lf 891820490707484740) (lf 385035)) (node (lf 15906250925) (lf 15435874344) (lf 15906250925) (lf 15906250925)) (node (lf 647243) (lf 109958277054536) (lf 647243) (lf 647243)) (node (lf 2023603) (lf 6493992579054663139336) (lf 2023603) (lf 2023603))) (node (node (lf 84023517546408279781031942) (lf 737291) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802102669463) (lf 8486529189186280128556) (lf 135802102669463) (lf 135802102669463)) (node (lf 16711950553) (lf 1117015860944126048) (lf 16711950553) (lf 16711950553)) (node (lf 3326211) (lf 8191093036038052151308) (lf 3326211) (lf 3326211))) (node (node (lf 86322065875085) (lf 837755298638151708) (lf 86322065875085) (lf 86322065875085)) (node (lf 141300197744817) (lf 15301640244) (lf 141300197744817) (lf 141300197744817)) (node (lf 107598678076773038304280644) (lf 1130500273559961622) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244337) (lf 999900282413105174) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074183301) (lf 3408241) (lf 828759099599880230) (lf 11074183301)) (node (lf 1026915284114751620) (lf 102261695397928) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7047028745) (lf 7527172407557188288576) (lf 7047028745) (lf 7047028745)) (node (lf 893035) (lf 1130531062570352702) (lf 893035) (lf 893035))) (node (node (lf 3288473613) (lf 9060401204) (lf 1071978769453793374) (lf 3288473613)) (node (lf 26941189365801) (lf 819749695953223724) (lf 26941189365801) (lf 26941189365801)) (node (lf 1071978770998051014) (lf 1026932871938097228) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7986667575) (lf 7969786148149640167432) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416458901) (lf 868363) (lf 12416458901) (lf 12416458901)) (node (lf 136352328261814) (lf 12214255668) (lf 136352328261814) (lf 136352328261814)) (node (lf 1826911) (lf 138003608412254) (lf 1826911) (lf 1826911)) (node (lf 3260685) (lf 8560262104693537964044) (lf 3260685) (lf 3260685))) (node (node (lf 4228112407) (lf 109961632350236) (lf 4228112407) (lf 4228112407)) (node (lf 5570601027) (lf 7527172402059630149686) (lf 5570601027) (lf 5570601027)) (node (lf 57731273252903) (lf 1130512368456482842) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162431) (lf 7305649328194964455450) (lf 3162431) (lf 3162431)))) (node (node (node (lf 79791760605864921497911300) (lf 3539321) (lf 8560145025396877279270) (lf 79791760605864921497911300)) (node (lf 126455045701766) (lf 1117002666804314152) (lf 126455045701766) (lf 126455045701766)) (node (lf 1044953874296242312) (lf 1008911876090413120) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7449960527) (lf 6493884492663606050824) (lf 7449960527) (lf 7449960527))) (node (node (lf 1543675923) (lf 100062672109579) (lf 8781623065464292442182) (lf 1543675923)) (node (lf 1466419) (lf 105564659515436) (lf 1466419) (lf 1466419)) (node (lf 14564352197) (lf 126457528238156) (lf 14564352197) (lf 14564352197)) (node (lf 1153058410315186392) (lf 7969876220142187741192) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 50031738724379) (lf 1116978477548240924) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953559197) (lf 918844280247222324) (lf 12953559197) (lf 12953559197)) (node (lf 6510338137) (lf 1130531058946473992) (lf 6510338137) (lf 6510338137)) (node (lf 3227927) (lf 7305766418486741418004) (lf 3227927) (lf 3227927))) (node (node (lf 10625612834976808796176) (lf 1116978477548650524) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 11953940559313576148996) (lf 1035927976699150390) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407143526599) (lf 792723702625468452) (lf 131407143526599) (lf 131407143526599)) (node (lf 3211591) (lf 7231862355198526914592) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 8191264183819008819232) (lf 1204357)) (node (lf 3422871587) (lf 1008900880973791272) (lf 3422871587) (lf 3422871587)) (node (lf 98530627489893313900199942) (lf 105565599039546) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273269289) (lf 1130525563401519142) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 112710479093893) (lf 1035913685262712860) (lf 7969876242132420296752) (lf 112710479093893)) (node (lf 12483657890) (lf 737320) (lf 12483657890) (lf 12483657890)) (node (lf 6241755205) (lf 918844281186779208) (lf 6241755205) (lf 6241755205)) (node (lf 1007735) (lf 7305586267904576503816) (lf 1007735) (lf 1007735))) (node (node (lf 1220755) (lf 13690830855) (lf 1220755) (lf 1220755)) (node (lf 65425170161687) (lf 94565114232876) (lf 65425170161687) (lf 65425170161687)) (node (lf 66526963769417) (lf 15033172058) (lf 66526963769417) (lf 66526963769417)) (node (lf 17249018081) (lf 7453151215494289850380) (lf 17249018081) (lf 17249018081))) (node (node (lf 51129237069845) (lf 1026906483658752028) (lf 51129237069845) (lf 51129237069845)) (node (lf 1581121) (lf 704564) (lf 1581121) (lf 1581121)) (node (lf 7181492323) (lf 1130491477332590612) (lf 7181492323) (lf 7181492323)) (node (lf 3211559) (lf 7305658333195195957270) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483134469) (lf 3424613) (lf 8191147092427720228900) (lf 2483134469)) (node (lf 55528357437477) (lf 426024) (lf 55528357437477) (lf 55528357437477)) (node (lf 7047028807) (lf 1008908577555562554) (lf 7047028807) (lf 7047028807)) (node (lf 136355080093924) (lf 138001461477438) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 647215) (lf 7113867275) (lf 1044942878038360132) (lf 647215)) (node (lf 103915728511141) (lf 837764092583641132) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302214727) (lf 1008916274808094792) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 8191093033839028895752) (lf 1859795) (lf 1859795))) (node (node (lf 819742003734659206) (lf 15033491552) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135802505322647) (lf 126455380754476) (lf 135802505322647) (lf 135802505322647)) (node (lf 50033349713947) (lf 126459138850916) (lf 50033349713947) (lf 50033349713947)) (node (lf 3482023) (lf 7969786150348663422988) (lf 3482023) (lf 3482023))) (node (node (lf 846764701413228692) (lf 7527136358968959959068) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 106115288670369) (lf 16643981364) (lf 106115288670369) (lf 106115288670369)) (node (lf 107598678076773038304034852) (lf 1130514567211335702) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3391797) (lf 8191210135125922136086) (lf 3391797) (lf 3391797)))) (node (node (node (lf 73735) (lf 3539313) (lf 7969786164642314584102) (lf 73735)) (node (lf 30239321546787) (lf 105558888153128) (lf 30239321546787) (lf 30239321546787)) (node (lf 110514274869385) (lf 8412616123096857378880) (lf 110514274869385) (lf 110514274869385)) (node (lf 893029) (lf 1130525565549002822) (lf 893029) (lf 893029))) (node (node (lf 139273) (lf 126452897726516) (lf 7969885257028256448574) (lf 139273)) (node (lf 35737416605737) (lf 819749697295401004) (lf 35737416605737) (lf 35737416605737)) (node (lf 630857) (lf 1026932871938129996) (lf 630857) (lf 630857)) (node (lf 136356019617974) (lf 855785093397463048) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 12416458889) (lf 774704900767809564) (lf 12416458889) (lf 12416458889)) (node (lf 11585104751532957909018) (lf 1035930175722176564) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 52232909938767) (lf 1130488177992351752) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211535) (lf 6125057704176870785044) (lf 3211535) (lf 3211535))) (node (node (lf 10805829783) (lf 8412634117704157593628) (lf 10805829783) (lf 10805829783)) (node (lf 14161584323) (lf 900819988146356278) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 1130531060154433562) (lf 61029808136231) (lf 61029808136231)) (node (lf 3350935) (lf 7305658335394219212826) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13490004101) (lf 3391869) (lf 8191327237512327004198) (lf 13490004101)) (node (lf 26940786663461) (lf 1008918473160097832) (lf 26940786663461) (lf 26940786663461)) (node (lf 58829040083011) (lf 1008911876090445888) (lf 58829040083011) (lf 58829040083011)) (node (lf 61030076833871) (lf 8781280757807751200776) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1812127763) (lf 12482723851) (lf 8560262138778398425162) (lf 1812127763)) (node (lf 3959873587) (lf 8265042159511796252716) (lf 3959873587) (lf 3959873587)) (node (lf 14497235092) (lf 125351037190230) (lf 14497235092) (lf 14497235092)) (node (lf 1153058409375531192) (lf 8191246156226359771144) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 85231410240267290920763402) (lf 7379472334386467536924) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244527) (lf 1035937872303685684) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510321697) (lf 1130484879725854732) (lf 6510321697) (lf 6510321697)) (node (lf 3162395) (lf 7969885233938512265236) (lf 3162395) (lf 3162395))) (node (node (lf 10625756967207516225552) (lf 1008892085552283676) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13758931139) (lf 1035927976699183158) (lf 13758931139) (lf 13758931139)) (node (lf 135805726941351) (lf 1130507971080994852) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342663) (lf 828753601639006240) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155653) (lf 3490125) (lf 8781442900588476366880) (lf 155653)) (node (lf 15100813471) (lf 9150611967044938924060) (lf 15100813471) (lf 15100813471)) (node (lf 15369576645) (lf 123157516910646) (lf 15369576645) (lf 15369576645)) (node (lf 8781695141208057757862) (lf 1130534359360454692) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 614411) (lf 3539325) (lf 891813893100847152) (lf 614411)) (node (lf 57727112241161) (lf 13690830888) (lf 57727112241161) (lf 57727112241161)) (node (lf 99740291233317385788735498) (lf 8412724209487914467392) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040902862) (lf 6493920521460625080328) (lf 16040902862) (lf 16040902862))) (node (node (lf 10403111059) (lf 12886007872) (lf 10403111059) (lf 10403111059)) (node (lf 12550824083) (lf 918828887755554860) (lf 12550824083) (lf 12550824083)) (node (lf 52232775720983) (lf 123152416637014) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056379) (lf 8560289124092278980616) (lf 2056379) (lf 2056379))) (node (node (lf 102814874558611) (lf 8412490002516081475612) (lf 102814874558611) (lf 102814874558611)) (node (lf 96111964126363120197550110) (lf 1008918473160097844) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 141302345441441) (lf 1130494775330652172) (lf 141302345441441) (lf 141302345441441)) (node (lf 3375389) (lf 5903651740395191353366) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597575) (lf 3473755) (lf 828753601907441700) (lf 1597575)) (node (lf 15235063971) (lf 11543085096) (lf 15235063971) (lf 15235063971)) (node (lf 127007486189767) (lf 109963645616186) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500738601) (lf 1130507971886301232) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 918828891648401540) (lf 100064618266664) (lf 8560262124484747264048) (lf 918828891648401540)) (node (lf 1351139265060642852) (lf 15033172008) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 130305886822541) (lf 9150503904843137646664) (lf 130305886822541) (lf 130305886822541)) (node (lf 811091) (lf 6493947543058389352456) (lf 811091) (lf 811091))) (node (node (lf 10537312389) (lf 126452897726550) (lf 10537312389) (lf 10537312389)) (node (lf 101717107957927) (lf 1116987273641672748) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711950553) (lf 868442) (lf 16711950553) (lf 16711950553)) (node (lf 3187075) (lf 828747003226963980) (lf 3187075) (lf 3187075))) (node (node (lf 10477894764999764770828) (lf 819740900128636956) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1441187619047604256) (lf 1026943867054456884) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504007363) (lf 1130522263658627092) (lf 15504007363) (lf 15504007363)) (node (lf 3457321) (lf 7305703369191469744150) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9463472261) (lf 3359083) (lf 999900283352629284) (lf 9463472261)) (node (lf 55528894341157) (lf 1008906378532012072) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286981) (lf 123157785346106) (lf 5973286981) (lf 5973286981)) (node (lf 59930565173323) (lf 122058139721822) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 1302663) (lf 819749693805658123) (lf 1071965575314260038) (lf 1302663)) (node (lf 3288719399) (lf 1008900880973856812) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 125357748158536) (lf 7449862223) (lf 7449862223)) (node (lf 958565) (lf 7305658325498614562824) (lf 958565) (lf 958565))) (node (node (lf 10805764233) (lf 15301640199) (lf 10805764233) (lf 10805764233)) (node (lf 9076626847213796245654) (lf 864791188308672564) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321755) (lf 136354877866086) (lf 6510321755) (lf 6510321755)) (node (lf 3227913) (lf 909828289194442764) (lf 3227913) (lf 3227913))) (node (node (lf 2214846491) (lf 864776897476165660) (lf 2214846491) (lf 2214846491)) (node (lf 9445602264933595545760) (lf 837769593363054646) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1062977070778040484) (lf 1130491477735243802) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3408183) (lf 8560262110191096102934) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1237127) (lf 3252619) (lf 891813892429758502) (lf 1237127)) (node (lf 88858040197222780681601030) (lf 1116998268757737512) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 119310502109321) (lf 918839883140268096) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315497005) (lf 999917872384557144) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805715085) (lf 864791188308672523) (lf 8781695118660283990078) (lf 10805715085)) (node (lf 91880723694654925561987088) (lf 102266124582956) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1728595) (lf 1008918473831350348) (lf 1728595) (lf 1728595)) (node (lf 1693419988130267224) (lf 1044936277747367944) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 972865490509791368) (lf 918820090991149084) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12819325083) (lf 105558888153140) (lf 12819325083) (lf 12819325083)) (node (lf 15034212558) (lf 1130500272620437512) (lf 15034212558) (lf 15034212558)) (node (lf 3178773) (lf 828753600833699860) (lf 3178773) (lf 3178773))) (node (node (lf 14966579355) (lf 1026906483659030556) (lf 14966579355) (lf 14966579355)) (node (lf 14161633475) (lf 8412634131997808754742) (lf 14161633475) (lf 14161633475)) (node (lf 128108608643239) (lf 138001058627616) (lf 128108608643239) (lf 128108608643239)) (node (lf 3522881) (lf 1044936278955327514) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 286731) (lf 3260753) (lf 999900283084193824) (lf 286731)) (node (lf 123705863938193) (lf 10469851164) (lf 123705863938193) (lf 123705863938193)) (node (lf 13758931077) (lf 125356540198966) (lf 13758931077) (lf 13758931077)) (node (lf 1908841) (lf 101166210834470) (lf 1908841) (lf 1908841))) (node (node (lf 81000833945388945089052676) (lf 105562176487435) (lf 1044936280431722544) (lf 81000833945388945089052676)) (node (lf 57727649128457) (lf 126450683002920) (lf 57727649128457) (lf 57727649128457)) (node (lf 13691871426) (lf 9150611986836148224064) (lf 13691871426) (lf 13691871426)) (node (lf 909417) (lf 7969660047360073564168) (lf 909417) (lf 909417))) (node (node (lf 14161240211) (lf 1008916276754251848) (lf 14161240211) (lf 14161240211)) (node (lf 11363716796102272647188) (lf 918828889097732140) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 65427317907479) (lf 15435874390) (lf 65427317907479) (lf 65427317907479)) (node (lf 2105595) (lf 6051198665889813790732) (lf 2105595) (lf 2105595))) (node (node (lf 102265051635858) (lf 837755296490618908) (lf 102265051635858) (lf 102265051635858)) (node (lf 106115691372703) (lf 1117004865827602484) (lf 106115691372703) (lf 106115691372703)) (node (lf 140752589668512) (lf 1130512367516958732) (lf 140752589668512) (lf 140752589668512)) (node (lf 3178785) (lf 7305631311597431685142) (lf 3178785) (lf 3178785)))) (node (node (node (lf 873787397950718084) (lf 3277151) (lf 8560036937906308562980) (lf 873787397950718084)) (node (lf 1466531) (lf 109955995041832) (lf 1466531) (lf 1466531)) (node (lf 1035941177416278150) (lf 8412634134196832010298) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7047028777) (lf 1130514568956166192) (lf 7047028777) (lf 7047028777))) (node (node (lf 385041) (lf 112159246352424) (lf 972881985465417790) (lf 385041)) (node (lf 11879686309) (lf 15301640232) (lf 11879686309) (lf 11879686309)) (node (lf 1062962225558880396) (lf 109958277021768) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056439) (lf 7305631303900850290696) (lf 2056439) (lf 2056439))) (node (node (lf 10256777031044682629126) (lf 7114276875) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135802505339063) (lf 1008900881645305900) (lf 135802505339063) (lf 135802505339063)) (node (lf 2040025) (lf 9150612004428334268512) (lf 2040025) (lf 2040025)) (node (lf 3260675) (lf 6493992581253686394892) (lf 3260675) (lf 3260675))) (node (node (lf 88521223397525) (lf 100066027552796) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691389105) (lf 1035953265466703924) (lf 106115691389105) (lf 106115691389105)) (node (lf 59930162520101) (lf 1130491477466808342) (lf 59930162520101) (lf 59930162520101)) (node (lf 3457325) (lf 855785094336987158) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10000375941) (lf 3506539) (lf 7969885242734605287460) (lf 10000375941)) (node (lf 125905692565637) (lf 1116992771199516712) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259970569) (lf 126456320278586) (lf 57729259970569) (lf 57729259970569)) (node (lf 13355992209000642732106) (lf 1130512370872401982) (lf 13355992209000642732106) (lf 13355992209000642732106))) (node (node (lf 1187857) (lf 11543085067) (lf 1044953873154637912) (lf 1187857)) (node (lf 7449468967) (lf 11543150636) (lf 7449468967) (lf 7449468967)) (node (lf 14966972615) (lf 136352864600136) (lf 14966972615) (lf 14966972615)) (node (lf 8121147447) (lf 7010555456314998652936) (lf 8121147447) (lf 8121147447))) (node (node (lf 14563860617) (lf 15435874315) (lf 14563860617) (lf 14563860617)) (node (lf 136902151184567) (lf 100061598367796) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321693) (lf 138000521404464) (lf 6510321693) (lf 6510321693)) (node (lf 3178765) (lf 7969885229540465754124) (lf 3178765) (lf 3178765))) (node (node (lf 2080595991) (lf 8265042150715703230492) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 8265006136212335362102) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 138001058578458) (lf 1892455) (lf 1892455)) (node (lf 3473723) (lf 7305631313796454940698) (lf 3473723) (lf 3473723)))) (node (node (node (lf 40134926016521) (lf 3449251) (lf 1044936279760633894) (lf 40134926016521)) (node (lf 88859811120685952352403462) (lf 1008916274136809512) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 972888033719779464) (lf 9150503900445091135552) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 130307430383788) (lf 5460866824533992112136) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 11879587985) (lf 100064618528822) (lf 8560289157077627813956) (lf 11879587985)) (node (lf 11879678096) (lf 8412580083304722071596) (lf 11879678096) (lf 11879678096)) (node (lf 12470404365078690807826) (lf 9150611993433217990732) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 141303956185273) (lf 8191210127429340741640) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 972878685320413320) (lf 1026906483658653724) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12685107373) (lf 1035933474257109044) (lf 12685107373) (lf 12685107373)) (node (lf 123160269275294) (lf 1130514566271811592) (lf 123160269275294) (lf 123160269275294)) (node (lf 3326229) (lf 8560081965106489327636) (lf 3326229) (lf 3326229))) (node (node (lf 8191210140627843104918) (lf 1026906483659063324) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55530505183301) (lf 112162400469046) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805324288199) (lf 1130534359092019232) (lf 135805324288199) (lf 135805324288199)) (node (lf 3227973) (lf 7453376403172240179226) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548899) (lf 3490135) (lf 8191210140623480274976) (lf 548899)) (node (lf 8265006124671624773776) (lf 837764092583575592) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1630279) (lf 136351656640566) (lf 1630279) (lf 1630279)) (node (lf 8121032807) (lf 1130512369261789222) (lf 8121032807) (lf 8121032807))) (node (node (lf 112710479126669) (lf 85765396856839) (lf 8191210149419573297200) (lf 112710479126669)) (node (lf 12550774947) (lf 125351037190184) (lf 12550774947) (lf 12550774947)) (node (lf 6241755211) (lf 12885770304) (lf 6241755211) (lf 6241755211)) (node (lf 892977) (lf 6124994647185017716744) (lf 892977) (lf 892977))) (node (node (lf 29139004465157) (lf 13422878792) (lf 29139004465157) (lf 29139004465157)) (node (lf 34638307680279) (lf 1008900880974135340) (lf 34638307680279) (lf 34638307680279)) (node (lf 53332287348809) (lf 1035951066443415642) (lf 53332287348809) (lf 53332287348809)) (node (lf 2105533) (lf 7010429357724455305228) (lf 2105533) (lf 2105533))) (node (node (lf 18143888236557) (lf 85767678754844) (lf 18143888236557) (lf 18143888236557)) (node (lf 105565935583390) (lf 125351037157428) (lf 105565935583390) (lf 105565935583390)) (node (lf 7181475939) (lf 1130534357749841932) (lf 7181475939) (lf 7181475939)) (node (lf 3178789) (lf 7305649325995941199894) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 7305703376888051138596) (lf 2483101701)) (node (lf 55528894275619) (lf 123151745187880) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933166964805) (lf 102260621885498) (lf 48933166964805) (lf 48933166964805)) (node (lf 136904835915977) (lf 1130525564072607792) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 385031) (lf 125353386082344) (lf 909834889216999492) (lf 385031)) (node (lf 11611185293) (lf 868392) (lf 11611185293) (lf 11611185293)) (node (lf 647239) (lf 13422510152) (lf 647239) (lf 647239)) (node (lf 2056419) (lf 828752500516749320) (lf 2056419) (lf 2056419))) (node (node (lf 12282159251) (lf 1026943869403299936) (lf 12282159251) (lf 12282159251)) (node (lf 105015642841239) (lf 1026915280154820652) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711885001) (lf 15033253984) (lf 16711885001) (lf 16711885001)) (node (lf 3350935) (lf 828753600296828940) (lf 3350935) (lf 3350935))) (node (node (lf 88521223348365) (lf 8264979100320919928860) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197744801) (lf 15435874356) (lf 141300197744801) (lf 141300197744801)) (node (lf 107598678076773038304280612) (lf 138001058545686) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260721) (lf 1044936278686892054) (lf 3260721) (lf 3260721)))) (node (node (node (lf 13221666949) (lf 3441009) (lf 7010555472807673069606) (lf 13221666949)) (node (lf 125355399856260) (lf 1116994970222805032) (lf 125355399856260) (lf 125355399856260)) (node (lf 57730333745161) (lf 900825484362317888) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315742821) (lf 1130534361105285182) (lf 7315742821) (lf 7315742821))) (node (node (lf 139277) (lf 125351036878855) (lf 1071984267011932264) (lf 139277)) (node (lf 35737416622121) (lf 8264961094718503436332) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510207049) (lf 112157300277324) (lf 6510207049) (lf 6510207049)) (node (lf 16712130791) (lf 8191147077034557440008) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416360585) (lf 16643981319) (lf 12416360585) (lf 12416360585)) (node (lf 1531963) (lf 864793387331960884) (lf 1531963) (lf 1531963)) (node (lf 53332690034775) (lf 1130480481410842632) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293453) (lf 8781623033578455236620) (lf 3293453) (lf 3293453))) (node (node (lf 6375596055) (lf 918820091662532636) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 900819986804178998) (lf 5033746499) (lf 5033746499)) (node (lf 61029808365639) (lf 1130514567479771162) (lf 61029808365639) (lf 61029808365639)) (node (lf 3244351) (lf 7969732114849716273178) (lf 3244351) (lf 3244351)))) (node (node (node (lf 9740205152082650513412) (lf 3187075) (lf 8781505954281794551846) (lf 9740205152082650513412)) (node (lf 1035927981061849222) (lf 13422362664) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663051) (lf 1026926274868330560) (lf 1663051) (lf 1663051)) (node (lf 7449960495) (lf 828739306377019400) (lf 7449960495) (lf 7449960495))) (node (node (lf 1812111379) (lf 12214919222) (lf 8560289158177139441734) (lf 1812111379)) (node (lf 3691421747) (lf 7527172396562072010796) (lf 3691421747) (lf 3691421747)) (node (lf 14161584277) (lf 1117004865827848268) (lf 14161584277) (lf 14161584277)) (node (lf 1153058410315186360) (lf 8560172030501967134728) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 50029859659795) (lf 10469310492) (lf 50029859659795) (lf 50029859659795)) (node (lf 12684992669) (lf 109956934729780) (lf 12684992669) (lf 12684992669)) (node (lf 53332690018337) (lf 1130534357481406472) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277079) (lf 8191210134026410508308) (lf 3277079) (lf 3277079))) (node (node (lf 10625756950164884652048) (lf 10469720092) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 11953940561512800755716) (lf 12214517814) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 131407143526567) (lf 1130500274499485732) (lf 131407143526567) (lf 131407143526567)) (node (lf 3227975) (lf 7305649331493499338784) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335429) (lf 3342681) (lf 8560262115688654241824) (lf 1335429)) (node (lf 6644097059) (lf 1026915279751708712) (lf 6644097059) (lf 6644097059)) (node (lf 98531217785703672605851654) (lf 7527172404258653405242) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121032805) (lf 1130531060959739942) (lf 8121032805) (lf 8121032805))) (node (node (lf 112711552835717) (lf 10470088732) (lf 7969885249331675054128) (lf 112711552835717)) (node (lf 1523874) (lf 1026943867054456872) (lf 1523874) (lf 1523874)) (node (lf 5167947789) (lf 8265060189303468556360) (lf 5167947789) (lf 5167947789)) (node (lf 974947) (lf 7969669054559328321544) (lf 974947) (lf 974947))) (node (node (lf 10537312403) (lf 13690830859) (lf 10537312403) (lf 10537312403)) (node (lf 11437512784544503578662) (lf 1116987273641639980) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1549291054346977352) (lf 125351439925338) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 17249018049) (lf 7969660049559096819724) (lf 17249018049) (lf 17249018049))) (node (node (lf 18143888187405) (lf 1116978477548339228) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356162593) (lf 123151745499188) (lf 35738356162593) (lf 35738356162593)) (node (lf 6913024067) (lf 1130493676355878932) (lf 6913024067) (lf 6913024067)) (node (lf 3227943) (lf 7969741119849947774998) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630618117) (lf 3457381) (lf 8560081973902582349860) (lf 4630618117)) (node (lf 29139809902597) (lf 837769590141796392) (lf 29139809902597) (lf 29139809902597)) (node (lf 4899528713) (lf 102261695660090) (lf 4899528713) (lf 4899528713)) (node (lf 128108541542600) (lf 138001998348358) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 81605370723245044590002182) (lf 136348502523944) (lf 1071964475802632260) (lf 81605370723245044590002182)) (node (lf 97318390243469) (lf 864785690750517292) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 9150593976835685220424) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 8560027915313891016712) (lf 1859763) (lf 1859763))) (node (node (lf 10805764245) (lf 15033171979) (lf 10805764245) (lf 10805764245)) (node (lf 135801968320663) (lf 1116987273641803820) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608357357961290) (lf 1117018059967381604) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3547567) (lf 8191147079233580695564) (lf 3547567) (lf 3547567))) (node (node (lf 846764701413228684) (lf 864776896133988380) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 141300197695665) (lf 7527109351664846848054) (lf 141300197695665) (lf 141300197695665)) (node (lf 125909316706469) (lf 1130522263792844822) (lf 125909316706469) (lf 125909316706469)) (node (lf 3424565) (lf 7969885235038023893014) (lf 3424565) (lf 3424565)))) (node (node (node (lf 188423) (lf 3359091) (lf 8560081975002093977638) (lf 188423)) (node (lf 30239724216359) (lf 105559156588584) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107668906183) (lf 8486403099391829803072) (lf 128107668906183) (lf 128107668906183)) (node (lf 893005) (lf 1130534361642156102) (lf 893005) (lf 893005))) (node (node (lf 3288604689) (lf 136348502523956) (lf 8191246185913173721150) (lf 3288604689)) (node (lf 3288703017) (lf 9150404810258172526636) (lf 3288703017) (lf 3288703017)) (node (lf 794701) (lf 112157300310092) (lf 794701) (lf 794701)) (node (lf 2039929) (lf 882806691161735176) (lf 2039929) (lf 2039929))) (node (node (lf 14563942537) (lf 85765396955164) (lf 14563942537) (lf 14563942537)) (node (lf 1414197357163462682) (lf 1116994970222805044) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 12913153249393756520526) (lf 1130491476527284232) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3244303) (lf 6493992585651732906004) (lf 3244303) (lf 3244303))) (node (node (lf 12819112095) (lf 8486421093999130017820) (lf 12819112095) (lf 12819112095)) (node (lf 15235326147) (lf 109963377180726) (lf 15235326147) (lf 15235326147)) (node (lf 108203214782563847118798918) (lf 1130534358689366042) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375425) (lf 7305703371390492999706) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13490069641) (lf 3416479) (lf 8560289140584953397286) (lf 13490069641)) (node (lf 22542605918217) (lf 1026932871938015272) (lf 22542605918217) (lf 22542605918217)) (node (lf 58829979623499) (lf 1026926274868363328) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040902862) (lf 5534689829625983565832) (lf 16040902862) (lf 16040902862))) (node (node (lf 10134659219) (lf 900825487650652224) (lf 8560289168072744091736) (lf 10134659219)) (node (lf 12550856883) (lf 8412616112101741101100) (lf 12550856883) (lf 12550856883)) (node (lf 118761350267028) (lf 7114276950) (lf 118761350267028) (lf 118761350267028)) (node (lf 2056315) (lf 8560181037701221892104) (lf 2056315) (lf 2056315))) (node (node (lf 85232590831888008332066826) (lf 7527046286976412385308) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356244511) (lf 1117002666804314164) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510288929) (lf 1130485979237498892) (lf 6510288929) (lf 6510288929)) (node (lf 3195163) (lf 8191246162823429537812) (lf 3195163) (lf 3195163))) (node (node (lf 10625756967207516209168) (lf 9150593952646429409308) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 125907840311491) (lf 100062672404534) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143297191) (lf 1130512369127571492) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162443) (lf 7305658338692754096160) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 286725) (lf 3178833) (lf 855785095008075808) (lf 286725)) (node (lf 10805813393) (lf 125354795368476) (lf 10805813393) (lf 10805813393)) (node (lf 13490495621) (lf 8486529194683838267446) (lf 13490495621) (lf 13490495621)) (node (lf 9076843046387410583718) (lf 792724802137096230) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1155085) (lf 3383707) (lf 909828291610361904) (lf 1155085)) (node (lf 26940786647049) (lf 6040502312) (lf 26940786647049) (lf 26940786647049)) (node (lf 113263389532354) (lf 1008911876761583680) (lf 113263389532354) (lf 113263389532354)) (node (lf 16040902862) (lf 828743704423596040) (lf 16040902862) (lf 16040902862))) (node (node (lf 12013723795) (lf 12885426187) (lf 12013723795) (lf 12013723795)) (node (lf 837769598262853778) (lf 918828888023990316) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48934106488855) (lf 15033172054) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007725) (lf 5534689831825006821388) (lf 1007725) (lf 1007725))) (node (node (lf 837756402579759250) (lf 774704904928591900) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11732417495893667069982) (lf 1026932871938015284) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 140752589668568) (lf 1130500272888872972) (lf 140752589668568) (lf 140752589668568)) (node (lf 3391773) (lf 7010456384819777716246) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335443) (lf 3490139) (lf 7231871364596804927524) (lf 1335443)) (node (lf 1368227) (lf 100059182432296) (lf 1368227) (lf 1368227)) (node (lf 927851487757353094) (lf 918836584336949306) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 57731139051561) (lf 882802292242808880) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 918828892453732493) (lf 100059182333963) (lf 8781623053369664536624) (lf 918828892453732493)) (node (lf 1351139265060642828) (lf 1035953265466703912) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 129756131049668) (lf 112163608428616) (lf 129756131049668) (lf 129756131049668)) (node (lf 811059) (lf 7305604282303086018568) (lf 811059) (lf 811059))) (node (node (lf 1237015) (lf 1106006) (lf 1237015) (lf 1237015)) (node (lf 101717107957911) (lf 11543461932) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843417) (lf 16643981402) (lf 1843417) (lf 1843417)) (node (lf 3195139) (lf 7305604284502109274124) (lf 3195139) (lf 3195139))) (node (node (lf 10478164982626875817996) (lf 8264961085922410414108) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 175926222913568) (lf 123152416636980) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007331) (lf 1130525562193559572) (lf 15504007331) (lf 15504007331)) (node (lf 3522857) (lf 7453277321781414592534) (lf 3522857) (lf 3522857)))) (node (node (node (lf 10000343173) (lf 3391851) (lf 1044936279626416164) (lf 10000343173)) (node (lf 88253503491431971867082756) (lf 1026920777309929512) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047028805) (lf 1026922976736215098) (lf 7047028805) (lf 7047028805)) (node (lf 61030076801099) (lf 138003608961118) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1695879) (lf 1026915279751708679) (lf 972888582535184458) (lf 1695879)) (node (lf 4228259887) (lf 1026915279751774252) (lf 4228259887) (lf 4228259887)) (node (lf 13893198023) (lf 126457259802696) (lf 13893198023) (lf 13893198023)) (node (lf 958517) (lf 7969741112153366380552) (lf 958517) (lf 958517))) (node (node (lf 12416458903) (lf 15301927012) (lf 12416458903) (lf 12416458903)) (node (lf 9076653869361651826838) (lf 900819985864507444) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241869901) (lf 16643981418) (lf 6241869901) (lf 6241869901)) (node (lf 3260681) (lf 972878683977744396) (lf 3260681) (lf 3260681))) (node (node (lf 2214846487) (lf 105563585773596) (lf 2214846487) (lf 2214846487)) (node (lf 9445602264933595480224) (lf 102266795671606) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1044961022799544484) (lf 1130493676758532122) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3522871) (lf 8781623039076013375510) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1368199) (lf 3375481) (lf 909828290939273254) (lf 1368199)) (node (lf 88859811084653856798556166) (lf 12885426216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128106595131529) (lf 8265060184905422045248) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676941) (lf 1130525566756962392) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879456909) (lf 900819990092513334) (lf 7969885260326791331908) (lf 11879456909)) (node (lf 106114751766673) (lf 864785692227010604) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107619411) (lf 9150593979034708475980) (lf 6107619411) (lf 6107619411)) (node (lf 141303956299961) (lf 1071957875511640072) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 972878685320429716) (lf 85767678656540) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12550824091) (lf 105559156588596) (lf 12550824091) (lf 12550824091)) (node (lf 123160269275294) (lf 138001058430984) (lf 123160269275294) (lf 123160269275294)) (node (lf 3195157) (lf 7305658332095684329492) (lf 3195157) (lf 3195157))) (node (node (lf 12819095703) (lf 85769021210652) (lf 12819095703) (lf 12819095703)) (node (lf 15235375299) (lf 8486421108292781178934) (lf 15235375299) (lf 15235375299)) (node (lf 135805726957799) (lf 1130507970812559392) (lf 135805726957799) (lf 135805726957799)) (node (lf 3547567) (lf 7969849208440028119066) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548875) (lf 3342673) (lf 1044936279357980704) (lf 548875)) (node (lf 123708011454621) (lf 136349911810076) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907840311429) (lf 1035927976967716918) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047274597) (lf 138001058676774) (lf 7047274597) (lf 7047274597))) (node (node (lf 81000834017446539126980612) (lf 9060401163) (lf 1071957878195994672) (lf 81000834017446539126980612)) (node (lf 10920940892388331929636) (lf 7114244136) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 13826089154) (lf 125357211287616) (lf 13826089154) (lf 13826089154)) (node (lf 7449944113) (lf 8191020976244990836744) (lf 7449944113) (lf 7449944113))) (node (node (lf 7748434236364146507923) (lf 1026930675263766600) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387172460461588500) (lf 9150503889449974857772) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 103367511432038939215151174) (lf 868438) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056429) (lf 6124985642184786214924) (lf 2056429) (lf 2056429))) (node (node (lf 102265185853586) (lf 864776894657495068) (lf 102265185853586) (lf 102265185853586)) (node (lf 105015911309471) (lf 13690830900) (lf 105015911309471) (lf 105015911309471)) (node (lf 140752589619360) (lf 1130514566540247052) (lf 140752589619360) (lf 140752589619360)) (node (lf 3211553) (lf 8560009908611962896406) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1089541) (lf 3318163) (lf 828759099465662500) (lf 1089541)) (node (lf 1859747) (lf 112155286732840) (lf 1859747) (lf 1859747)) (node (lf 1035941177349128326) (lf 918836585679126586) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66527500509225) (lf 972874284790382640) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 647185) (lf 9060401192) (lf 999903583229689918) (lf 647185)) (node (lf 12685025453) (lf 126450951569448) (lf 12685025453) (lf 12685025453)) (node (lf 129756131000460) (lf 13422477384) (lf 129756131000460) (lf 129756131000460)) (node (lf 2023651) (lf 7969714090555602108424) (lf 2023651) (lf 2023651))) (node (node (lf 10256777044238822162438) (lf 737287) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 101717107859607) (lf 9150593961442522431532) (lf 101717107859607) (lf 101717107859607)) (node (lf 136904298930377) (lf 125359358771296) (lf 136904298930377) (lf 136904298930377)) (node (lf 3285391) (lf 828752500785184780) (lf 3285391) (lf 3285391))) (node (node (lf 88521223397517) (lf 7379535384781250838556) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691389089) (lf 125351439925300) (lf 106115691389089) (lf 106115691389089)) (node (lf 55531981545509) (lf 1130493676490096662) (lf 55531981545509) (lf 55531981545509)) (node (lf 3522861) (lf 891813891356016662) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11074117765) (lf 3285391) (lf 8191246171619522560036) (lf 11074117765)) (node (lf 94569074278532) (lf 12214255656) (lf 94569074278532) (lf 94569074278532)) (node (lf 7047159881) (lf 12483117114) (lf 7047159881) (lf 7047159881)) (node (lf 13355992207901063921738) (lf 1130514569895690302) (lf 13355992207901063921738) (lf 13355992207901063921738))) (node (node (lf 1140957193) (lf 100064618266676) (lf 1071975470918910040) (lf 1140957193)) (node (lf 7449600047) (lf 6863008545114027376684) (lf 7449600047) (lf 7449600047)) (node (lf 16040714439) (lf 112156226535500) (lf 16040714439) (lf 16040714439)) (node (lf 7986798679) (lf 7231916385199915925512) (lf 7986798679) (lf 7986798679))) (node (node (lf 14564139159) (lf 868359) (lf 14564139159) (lf 14564139159)) (node (lf 16711622839) (lf 1008906378532012084) (lf 16711622839) (lf 16711622839)) (node (lf 6241755165) (lf 138001997799494) (lf 6241755165) (lf 6241755165)) (node (lf 3195149) (lf 8191264172823892541452) (lf 3195149) (lf 3195149))) (node (node (lf 4228112411) (lf 8486403079600620503068) (lf 4228112411) (lf 4228112411)) (node (lf 4765294659) (lf 8412580088802280210486) (lf 4765294659) (lf 4765294659)) (node (lf 61029942616135) (lf 1130507970409906202) (lf 61029942616135) (lf 61029942616135)) (node (lf 3506491) (lf 6125057707475405668378) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9740061023700435124228) (lf 3473785) (lf 1071957877524906022) (lf 9740061023700435124228)) (node (lf 127005875298467) (lf 1026930672914726952) (lf 127005875298467) (lf 127005875298467)) (node (lf 8560262138234951729288) (lf 112163071557696) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1957999) (lf 6051162634893771505672) (lf 1957999) (lf 1957999))) (node (node (lf 792721505079361672) (lf 1008906381149601846) (lf 8191327255104513048646) (lf 792721505079361672)) (node (lf 105564995944592) (lf 864785693569187884) (lf 105564995944592) (lf 105564995944592)) (node (lf 1728707) (lf 125358016593996) (lf 1728707) (lf 1728707)) (node (lf 141303956054201) (lf 8560145008904202862600) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1269787) (lf 1035913683047612444) (lf 1269787) (lf 1269787)) (node (lf 12685107357) (lf 1116998268757737524) (lf 12685107357) (lf 12685107357)) (node (lf 14966964382) (lf 1130522262853320712) (lf 14966964382) (lf 14966964382)) (node (lf 3162391) (lf 891813891221798932) (lf 3162391) (lf 3162391))) (node (node (lf 1318945) (lf 1035913683048022044) (lf 1318945) (lf 1318945)) (node (lf 11953832472922519257092) (lf 1008906378532274230) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 135805324288167) (lf 1130494776941264932) (lf 135805324288167) (lf 135805324288167)) (node (lf 3342661) (lf 8191327230915257237530) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178841) (lf 7969885240535582031904) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 864785690750451752) (lf 1335331) (lf 1335331)) (node (lf 56630687899719) (lf 7379562422871689527354) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047274569) (lf 1130514568285077542) (lf 7047274569) (lf 7047274569))) (node (node (lf 112711552868493) (lf 85770967367708) (lf 8560145030894435418160) (lf 112711552868493)) (node (lf 1409186) (lf 7114276904) (lf 1409186) (lf 1409186)) (node (lf 5167996941) (lf 136352327729216) (lf 5167996941) (lf 5167996941)) (node (lf 860209) (lf 6493929528659879837704) (lf 860209) (lf 860209))) (node (node (lf 10182836931262867980292) (lf 1026932874287022156) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 34638307581975) (lf 1026915279752052780) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769431) (lf 123152416637018) (lf 66526963769431) (lf 66526963769431)) (node (lf 1941693) (lf 7231790286609372577804) (lf 1941693) (lf 1941693))) (node (node (lf 51129505521691) (lf 85767947190300) (lf 51129505521691) (lf 51129505521691)) (node (lf 105565935550622) (lf 7114244148) (lf 105565935550622) (lf 105565935550622)) (node (lf 6778806339) (lf 1130485979774369812) (lf 6778806339) (lf 6778806339)) (node (lf 3195173) (lf 6494001593950499291158) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630585349) (lf 3375461) (lf 7453277329477995986980) (lf 4630585349)) (node (lf 29140078370853) (lf 125351036878888) (lf 29140078370853) (lf 29140078370853)) (node (lf 40136939708425) (lf 1008908577555529786) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835899593) (lf 1044931878828441648) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 385055) (lf 126452897726504) (lf 972885284000301124) (lf 385055)) (node (lf 12684992653) (lf 16643981352) (lf 12684992653) (lf 12684992653)) (node (lf 778319) (lf 8412724213885960978504) (lf 778319) (lf 778319)) (node (lf 2056403) (lf 7305649318299359805448) (lf 2056403) (lf 2056403))) (node (node (lf 12282224791) (lf 1035951068658057312) (lf 12282224791) (lf 12282224791)) (node (lf 100617327796375) (lf 9150611975841031946284) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398212635) (lf 136354475212896) (lf 51133398212635) (lf 51133398212635)) (node (lf 3416479) (lf 7969741114352389636108) (lf 3416479) (lf 3416479))) (node (node (lf 103914654638221) (lf 102265050841116) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115557171377) (lf 136347495776308) (lf 106115557171377) (lf 106115557171377)) (node (lf 107598678058756990325784612) (lf 1130507970141470742) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3309873) (lf 7305766419586253045782) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221798021) (lf 3457393) (lf 7231916401692590342182) (lf 13221798021)) (node (lf 125355869642884) (lf 12482723880) (lf 125355869642884) (lf 125355869642884)) (node (lf 119310502125765) (lf 900825484630753344) (lf 119310502125765) (lf 119310502125765)) (node (lf 7315742797) (lf 1130534361507938372) (lf 7315742797) (lf 7315742797))) (node (node (lf 2214731785) (lf 125353386082356) (lf 7305793463174249873470) (lf 2214731785)) (node (lf 3288719401) (lf 8412535047308448284716) (lf 3288719401) (lf 3288719401)) (node (lf 647241) (lf 13690912844) (lf 647241) (lf 647241)) (node (lf 16712130743) (lf 8560081958509419560968) (lf 16712130743) (lf 16712130743))) (node (node (lf 14563844233) (lf 16644104312) (lf 14563844233) (lf 14563844233)) (node (lf 34638576115739) (lf 102260621656116) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332690001999) (lf 1130484879457419272) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326221) (lf 7305586274501646270484) (lf 3326221) (lf 3326221))) (node (node (lf 6375858207) (lf 918820091930968092) (lf 6375858207) (lf 6375858207)) (node (lf 13356277955) (lf 8265042165009354391606) (lf 13356277955) (lf 13356277955)) (node (lf 61029808365607) (lf 1130522264061280282) (lf 61029808365607) (lf 61029808365607)) (node (lf 3277119) (lf 8191093043734633545754) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9740205152083120300038) (lf 3219847) (lf 7969885243834116915238) (lf 9740205152083120300038)) (node (lf 126456052375686) (lf 112155958018088) (lf 126456052375686) (lf 126456052375686)) (node (lf 50033081294923) (lf 105560230510656) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449927759) (lf 7305541231908302716936) (lf 7449927759) (lf 7449927759))) (node (node (lf 3422724115) (lf 12214255627) (lf 8781650087062056714310) (lf 3422724115)) (node (lf 3959857203) (lf 900814489246040108) (lf 3959857203) (lf 3959857203)) (node (lf 14564237461) (lf 13691076684) (lf 14564237461) (lf 14564237461)) (node (lf 1153058410315055288) (lf 7453376393276635529224) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 50031738740763) (lf 774704901304713244) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564735) (lf 109957203165236) (lf 1564735) (lf 1564735)) (node (lf 6510338081) (lf 666609718516678668) (lf 6510338081) (lf 6510338081)) (node (lf 3293463) (lf 7305793440084505690132) (lf 3293463) (lf 3293463))) (node (node (lf 10625756967207516225564) (lf 8412724189696705167388) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 13490495683) (lf 1008906378532306998) (lf 13490495683) (lf 13490495683)) (node (lf 127008828350631) (lf 101166076616740) (lf 127008828350631) (lf 127008828350631)) (node (lf 3260743) (lf 7453223284083444187168) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 8560289137286418513952) (lf 1597573)) (node (lf 11208532131) (lf 1035922479140667432) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821732469624815622) (lf 900822186095870010) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258185) (lf 1130534359494672422) (lf 7047258185) (lf 7047258185))) (node (node (lf 112711552966797) (lf 10469212171) (lf 8560181059691454447664) (lf 112711552966797)) (node (lf 1417261) (lf 1035951066443415592) (lf 1417261) (lf 1417261)) (node (lf 6241755149) (lf 8412634141893413404744) (lf 6241755149) (lf 6241755149)) (node (lf 974899) (lf 8781325793804024987656) (lf 974899) (lf 974899))) (node (node (lf 10537312389) (lf 9060434006) (lf 10537312389) (lf 10537312389)) (node (lf 11437512784544503578646) (lf 11543429164) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1549304248486510664) (lf 1117018059967332442) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 17248821441) (lf 8191020978444014092300) (lf 17248821441) (lf 17248821441))) (node (node (lf 51129505521685) (lf 10469408796) (lf 51129505521685) (lf 51129505521685)) (node (lf 175926223028272) (lf 125351037190196) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504023779) (lf 1130494775867523092) (lf 15504023779) (lf 15504023779)) (node (lf 3260711) (lf 8191102048734865047574) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483200005) (lf 3539301) (lf 8781442902787499622436) (lf 2483200005)) (node (lf 55528894308389) (lf 900819985864507432) (lf 55528894308389) (lf 55528894308389)) (node (lf 57730333745223) (lf 12482986042) (lf 57730333745223) (lf 57730333745223)) (node (lf 136355080093896) (lf 138002266783818) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1187975) (lf 1105960) (lf 972886383511928902) (lf 1187975)) (node (lf 130304007577741) (lf 918828887084269612) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731147) (lf 123158724870216) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 6494001586253917896712) (lf 1728691) (lf 1728691))) (node (node (lf 10134659209) (lf 1035953267681312868) (lf 10134659209) (lf 10134659209)) (node (lf 7010591510958326464662) (lf 11543593004) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357961242) (lf 15301689444) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3383707) (lf 8560081960708442816524) (lf 3383707) (lf 3383707))) (node (node (lf 846763051944411276) (lf 864776896402423836) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 141300197630113) (lf 837769592289312822) (lf 141300197630113) (lf 141300197630113)) (node (lf 130307766132933) (lf 1130525562327777302) (lf 130307766132933) (lf 130307766132933)) (node (lf 3473717) (lf 8560181045397803286550) (lf 3473717) (lf 3473717)))) (node (node (node (lf 319495) (lf 3391859) (lf 8781442903887011250214) (lf 319495)) (node (lf 56628003282983) (lf 1008911876090232872) (lf 56628003282983) (lf 56628003282983)) (node (lf 119310502125705) (lf 900825485704495168) (lf 119310502125705) (lf 119310502125705)) (node (lf 892973) (lf 1130525565817438282) (lf 892973) (lf 892973))) (node (node (lf 270353) (lf 1105972) (lf 8560181067388035842110) (lf 270353)) (node (lf 4362477613) (lf 100067101294636) (lf 4362477613) (lf 4362477613)) (node (lf 6510190609) (lf 1117004865827717196) (lf 6510190609) (lf 6510190609)) (node (lf 13872496543863466164312) (lf 891813890416492552) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14564139169) (lf 819740897712603164) (lf 14564139169) (lf 14564139169)) (node (lf 105016045559963) (lf 12482723892) (lf 105016045559963) (lf 105016045559963)) (node (lf 12913153249393756454942) (lf 1130493675550572552) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260687) (lf 7305649324896429572116) (lf 3260687) (lf 3260687))) (node (node (lf 14966595743) (lf 918820093004709916) (lf 14966595743) (lf 14966595743)) (node (lf 13624729795) (lf 918834385313693750) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798886) (lf 1130493677161185312) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408193) (lf 855785094605422618) (lf 3408193) (lf 3408193)))) (node (node (node (lf 900799099506311300) (lf 3441021) (lf 8781650069469870669862) (lf 900799099506311300)) (node (lf 57727112241189) (lf 1035940071326973992) (lf 57727112241189) (lf 57727112241189)) (node (lf 58829979639883) (lf 105560230543424) (lf 58829979639883) (lf 58829979639883)) (node (lf 1958118) (lf 5903624711100845686792) (lf 1958118) (lf 1958118))) (node (node (lf 10403094675) (lf 105562176667712) (lf 8781695132953935151192) (lf 10403094675)) (node (lf 12282388643) (lf 8486403088396713525292) (lf 12282388643) (lf 12282388643)) (node (lf 14094467220) (lf 737366) (lf 14094467220) (lf 14094467220)) (node (lf 1007723) (lf 7969903241739952013320) (lf 1007723) (lf 1007723))) (node (node (lf 85232590957989897410068490) (lf 774704903586414620) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356211759) (lf 13422362676) (lf 35738356211759) (lf 35738356211759)) (node (lf 12986944728738600517664) (lf 1130488178260787212) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3244315) (lf 8560181044298291658772) (lf 3244315) (lf 3244315))) (node (node (lf 10805829789) (lf 123155772080156) (lf 10805829789) (lf 10805829789)) (node (lf 15369543875) (lf 12214550582) (lf 15369543875) (lf 15369543875)) (node (lf 135805189808295) (lf 1130514568150859812) (lf 135805189808295) (lf 135805189808295)) (node (lf 3195211) (lf 828759099197227040) (lf 3195211) (lf 3195211)))))))
set_option maxRecDepth 524288 in
private def p41382 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x349292dc04f01414896912879ca4b307140ca80bd011a495e3ac88750e99495602280a0a4a71c14626472580621cc403982670e82005439287f10839488625f84c31cb11cd63fd80bd0e6a1d8a398c7990f421c9439887410ff24882928c75d0179493e05e87590eba1c9439587410fea48869108072a49b21943fa524b856a0a62924c05f00c23852923c3d50a16108a922d1a52487009c14e524180be48fe3828265247b085c14e523ba416378a91cc4bf098648de716916f1c5548d68b78e5aa4671dcc09552319ba645bc6ea522f81f61cba916c06f000a04aa901d203239d48ae91380bc8e5f1cbc05e522990ca1dca913c773244b21943ae472f8e5e1d7a911c7310f6d4886004841ca43f06d48de521d90ea1dba120c0df1bc508f611f8acc847308e4120823d158d486e02e803501ae486603791c1817a47043a052178d22483a90ac067065209c23c0c84f0f01484e38291fca41f1c1473591fd844e0a728e8c39b03e5471e19483929cd7483c70291d123fa1adc70f91c704fa09fc6ba8e6b00c6011403f846708d213e28e3d20f1c0a387c10c805f239e0a7c3829213015602dc0e191c71bda47cc71c8399072a0c441cd9166a42747448e79213056238e2397c72f0eea04aa909d20f1c0a387c10c91cf053e1c1414e802723c637740419213242203746f691e51c91484e382829d004647f425891bb019607ac7345211858a017c38280bd23861d741cd872b07261e741888264a41f474415a91cea3b347643cc520d839a04aa905c1af23d148263198254a2cf0b948b38264a40f21d43cc520590ee1df28e8cd95239e480c8f98ded01a2471c040829f0e0a0ab414e8e05004e00ac01d91e31bba0654045874d0e4a1dec8e88395019207ac0f3848f1cd2370c73180fb0a7205f28e8d1cf23a2480e388870f24031c1490051fda39e1c44387870501820e5417391fd24030b0c8ffc221053947f68e7870501820e541738e39073646d4061829f0e221c3404b80e501c6122c6f683cb1aea398c8e3832900b6021470f82c5050246fa8fbc49122de128c72e8e57079e10cc8fb8e6923f713242b751f990ea1fc28fbc4b500c2074405e87590eba1c9439588070fea138c2aa841aa3eb21dc3ad51f383ba1c141d88394a3e31c948f7c78d03e947b605e91eba3821e328f4c7050315479e392874100dd479638281dd075e0e528f1c1e32349478614080dd238e017c0f9878d0f221c9439587590e8a02f426b8076a3bf1dd4427879ea3bb04ac03791db8ede476643a8740a3af1e3c8eac8770ecd474e443885ca3a30eb472451cf8e0a0a628e6c7310f41472e0ad8d74908f21f442351c98f4202f4398876084af1c148e2425184a2007412b51c783861c140e281c71bba370c8e2c105031d470e17280bd0f62470643a8758a37f038417287b10e4a1d6405e84b3096a46e28dec04d014146ee26084bd237339748b78e62a36f1c140628398a36b1c148d9c0c1073146c603391af843e09c242bc6990e771cec42b51ad80d20f5c21551ab803e00ac127487990f21c2a8d4c6b7234f101427c51a58e0a063a8d1c4cd0add1f1e28c8b1e8f8b0d3c37b473f81920e5239ec73d0f8d1cde1ad87c90f961cfc39b87b910ce1f1418486e104fe0c728a8d1510f9108ae114822b0d814686294919f8c6a1bca8c0d1810f91467643487bb90fa1eea8cdc40109f11ce643587390fc20e7a8ccc6cf082e143a8cbc6d70e3a0d3437b5195844a00b23eec73f0fb9464e110804f04a546461d0831f231f1f743e1c8870f8546362a282e3226d462e0f883a0a313081c8c2518783de461609081baa2a3221c3dc486186161ef638591510f791b8e36186e2903f21843554785903e221c3c247cf904e20d43e75183910e207a8c0c88710cd45fe107858e9027221c409517d8e0a0da418182968f131e248bdc86d0f7945e6333840b094d45de292871b0de545d61f780170fd221d4391517384420a5a8b8c4cd2291121e1ef8486a2df131c8b6c3df091d45ae8b0843b1df145a638d86faa2cf1e6443a87b0a2cb030406185668fa721d43e9516386e21c628b0c44f08723bf28afc069084d45763fb915b909e1dd28acc4290bc7178c2f686c0a2af031c01651558d8a16ec8a9c70b10764546436887e844b088c11286c0a29f01a42638426a29b35c48a5c4c9091d3e0603486f30daa10ba7bec4d101953d667c08f590a0e3df28a4c1df0acd451e36a86f8905721d44155145817e031410a51438e0a313a8a0c06301d601fa89fc06308ce01fa89ec0ed22770eec178513989c61fc443a8806890f131c24345699ada14e46b845658ad203242b251378e160e7c43d887d0fbd44d61ba8718a2670dcc38c51318a8e1c0423e8657225f14f4896c70b103e44ae44388788c9b1c0432b847d0c9944a636186e10b6a449e434883990fa20e2892c7010a8e1994891c2a522431c2c3d688591101447e35b911d8cd61c6288dc7010a8e11f42a151198bfa09e288bc5450a7d445638d834f222714cc37b5111821a0622887c6c30d9a1b8a886c4ef09e200b2885c6730cea02f2884c70305f60de41ac4279844e09e2883c5450e021554273853c98e731cc28b851918b131ce62a851b18e52f568838bd50a362fba883c5170a322f5a882c2df0cbe0a9236fc6c30dbd440e26d84e119cd) (q (ReplayFast.packedGroup 6 0x313c1a58c9517720d3c6a3915104ae1ae435692910692096417b86c70d6a1c3c1ce92e506121efc42c87a5051e18343178625199634fc20285c2a5cb1bf455a81810e6e01ac94d8705189e2ee41a78d4704ae0bdc14592e50f93221c3e4835ca5cb1b1c3dc886706161b9496fc1110a2605928a8c2f722a20d6c14392b0a523078c948529b84ae1ae4356816325360d0a96cc6831bd91f2e43e87caa5ab016c06b81c703e604ac95ad2290f2131de06082f08e6f1cdc6cc8c7702a6373263bc7371b3231dc96a8d5a98ef2ad40c087371b324ad46e28dcb050237346e4834b02b205041948dab1b9e4b7c1ce8c76a5ab05546e652c18e1a4b6295ad2e5256a4b940c086b90d5a4b04972873725aa3662976c0e725954bae40792e98fb61d5a972d2e50e6e36640ac8dcca5cf0f5c21352e585e2375c38680ed1b8a163c2be8d34a5c7371c07382bd05d14b7e6eb870d0a0a376496cc58f0ac91cde0c08311156a04446e6834b25b2051c0ad815f1b56356c6eb805d00661cdc6e781d325161dbc43a874125be372c970c0ed05e14b7e06c845100e11cde19491f30e6d4b6696c8dcb0e2204440dd8dcd03020d2c506929701ce0ac417452d982221adc27d8dc5030237341a58ab502c2356c1408dc90652373c1ce8c94a4b7039c15e925aa57747cc6e552898426163a6a4c86b0fc11cde6e482811b9506066a481811a4a1adc27d85271a6a159468785551bb107e62b8856483032ad439b91431a924aec609825703f206046e0d2131b61060612b81f9251203043868711256630641bb81ef078e254438282611a8606040c681c125b236bc6e0827d008a356296cc70d0e224acc60c837703de0f1c965c2bd05d9060606082571b2e006c0c08dc1141a06746be82bd01414a2612b81f90e1a1c449598c1906ee07bc1e389510e0a062c8d281c1004e006c07382711b6209846a192cb1b8336bc5dc827d047e09fc6ac8d3f1b8218cc03f41f98e1a1c449598c1906ee07bc1e383c512a20c5c18d81f9234a009c13881ef0e221c140c581c11a4a1ad437e870f1a960d445dc92cb1a8e37bc11b823f167e34fc04f85c519ee18342a3865d235f1b844a7c70b10d221f443d41f9862e07bc4a887110e0a07e40e08a0d031a009c1388d9f033a36120fcc1e501820c5c12b870d0e224acc60c837703de0f1c4a886b50e1e1c140fc818d004e006c13880a101460af46f78bb9047e34fc13bc40b0b9107e618b894f12a61c449598c190e1a0ddc0f783c50392064413b8d9f2512386c07981611ac2035c0f981f90f2248a40964277862e0bec3868711256630641bb81ef078e0b441e289510d6a1c3c13b91af17721b1c96c8b3f046e0c243df83511a8e21643d2828f0c1a18942e28d3ea5b31b1c4a891af062e0bec168809f25b234fc11f862106120a3c96ec7bf25b721643d252d999ee1ad438785c50c664b0e26d8ccaa5771cdc60992bb1b8a095c6d683172426378295dc7372566306438292c31a924aec6e651ed803601140e0818c9a931c146a480ff024206320fcc3831a4a15542ad91ed03f14a26386858b1b62378470d8e190a0a15d46824d498e6e0ddc9598c1925ae356c96a8dab022225446e68351182635248a18737156a0bec18d83171772351c6e4830b235e1f046e387e705164a2296bc7110e1a05440aa83c4a5ab1c44386814125a704f41e252d18a4e13ea967c6831b851cde39b9142a5931c4406081d925920ba2966c705075a0e4a39bc73718254b2e382818f03161c44013801b01fe093c964c2bd0381208643e8820a58f18c42e2473785f62ad437e92c71a8e1b0c366873717714b1e17d8bb90d8e2ad437e870506b61f2444387b9258e38ec9558dcca58f1ad438786b717720c241858231047e044469f85c50de213ea962c2e3073d4b0e0ec820903154b061a5834290d721b443552bf8ec202f295ecdcf04ae36da95dc6b702be13ea95cc2571b994ade36382f706154ace1cd92b32285306638292b318314ad61d68dcca567304c1bc8c94a5630e7c3eec7dd0f9119f62e6867ca55f0bdc18452ad9c9e12fc72a52ab83c60e62954c1d924151846308912884af078412b41b38e0a06ca953c705006200cc6c58da3036703fc0d9818ca43f039490f45698ad2356a952c4d10d054a8e268856aa5430f5400b5279898212f493c529f8e0a079c1958398a53b0a1c6f7525581c6495294dc0ff23c54a6606091bca52f4a5c94c8d7b032635fa94cc19d032a366294bcd9b1b8a06646c0528d82c24a32948c705252145463639150a52b0324341529389621a0a948c39906960e528a8c2f722a14a3e0b086b7251b055427d528b825603ec0798d98a51321cc37052118e0a0a6414e829f042e4842943c8650f394a1606c80d31aa94a0e13d82811abd4a063c8927f90ca1d1293ecd6d22de35aa933c05f0502499a93ac0dd24ea3782919c19103e51cae3959232a4f712fc26192799c2e45bc70a527780ba02f49138132a4eb03640ad8d60a4df03c407d926ea4e7038405e5151861245441ad5271910e1f22937d1e31b9149b60648398a4d7037406c8d5ca4d31b1c184919d0dc1499e019806ea4cb1c1435c86ad03ba47941a28398a4c7385c2ed8e58a4c321dc3a7525f9b9237542ed916f1ba544ae355870b225621728e9c5b50d56474c41b525d8ce2) (ReplayFast.packedGroup 6 0x7bc09381ed01ae0324062805b0e1a01c43a088750e46005c1e6848f0aca393c2c783d107aa392c7268457084d4cd6382923ca6331c141888393062e035c0e18191266a07d43c888650e8a4c64973c4310192031421e84491c9a4b9c725533583de096438283110726049c0fc81eca6331c440f78259037a1c141888393024e035c02d807705024c44964527b8efa21dc3c781f903e946161cd87051b820c441c981ef04b21c4470883791c1e461412c8dc903de1c3438289b7032607c46cf8c4502b2163a6e0c39b01ae09640e180c100b637049718dc901064be43b7877510ea213c3a687410ebe49ec05e93351bde00d403782871c120ba4988829f2632361299ac0d70182016c99a806f005e00c46c282b501414cd612c8dc901060e6c06b80c105aa382492d82e91b0a0a7c999c03126314b8e12c81c301824c8c97182f11b954b8e0e1932325c6035c02d92f90ede21d43a08c771b0e37d4018827d00dd4c8e06b8281058a477298cc19501154c1697f8e049b830e6c6e0871103de09640de92e380b6070c97192f90ede21d43a0931904fa0a04982531981ae070c02d91dd00de0b1401a9305a62237d2971c0d704b2070c95491dd058a4c446e552a984b20a0413e92e31b95370638881ef04b206f40c880d7024e070c064805b1b92020c07d92f90ede1dd43b98875109e21943a0875f0efe05ec0be8dc11c2e45bc24584a31c2a384c21e803700e1370604181c30d721ab429c8e1b03d60d2470892b306f611fc05e42598386032435c86ad0e0a095c0f181e503b209646e0932324260d249548e111c36378498e91cf053a0a7c013802b031a123c0c88e17010a4c141ce8bff1c124c64988884f1b0a1d4c0455305a63a4aa40f992d50f264c144278d9f0ea606cc0458d84a6631a0c72a532384b2079499192131c354cbe2fe8686a64709640ec81e30386032402d870524264aa47088de124f24c748e7829d053e009c0158221031a123c6f781911c2e021499188770e9e022c6c293111c120e74163932d850e470a991c75b0f1e02f41bf81f2a63b00c40198d850366367a226c05b006e11340384dc184b2095c6e052cb838603041c391d187360bc223dc0c90bd61a1a12cc1d903ca078c12b81c300b611ec9658dad1b6e36fc06b82cb263e096499180bd0eba21943ce923f04fa239697f8dae84b3095c0f192cb1b6e0b2c0ec8dad01ae11ec35c86ad04b20d2402d87110e1a0f1c6d98281073a23948e852cb83b201ac965931d01ae49ac6f1531da5964c74995c28104fa37d298ec47b03864c7416591dd80b648b441787a104ca004400391dca45b016c3a4877724594ca626291baa5974b2c23d825703c61ae435682590692293a912d22504d54c7623d825703c61ae43568259069207640f2805b254e379c72880d700de1d1c4278bff26331e4c3ba81c300b61c14095813101e215540c6819103e94b2e06082f103b209f4965847b03ca070c064805b0e0a0e6c98e82cb25fe3804988829d1b06085c0409318a64f213c3eb5325a5fe377a965c0c101ae033c6ef92cb1b014c760f1932488f7078c23d8317263a0a0413e8e25264b4bfc6fd51eb817a47ac0fd447b83b2078c12b805b0e221c346d68db701ae0b2c23d83c725920a041ce890723a3095c0ec8dad03c636dc1ce81e51b7e4c7c0e19291238511ee12b91d11afa00c40f28dbf263e078c6db82cb03b236b406b81c300b64c8c05e875b10ee1c9c3ac88750f1a1d043a6816f0f4a0304382806f04b611ec0c6819103e6022c6cbc39b053e0ba223dc25703b236b4064802901e203fc24780171b2e36ec23d819d0119474612b81e51b7e4c7c0f18db7059607646d680d70386016c99180bd0eb221d43c687410366365c019806f04fa36bc8e8925aa6470204990d3111af94c7e25e84c11b7645bc6dc531d83b2078c02d8705062e4a9c6f380d700de1d043a1887510ee1d643b7874f263a02cc1628e25239e4c4414e829f1b16009c045819103194c760f181d91bce035c0f28e510386016c98e8da301e604b42858e4d22de393c04284bd01794c760f181d91bce035c0f28e510386016c0d98d8b01024c6e25b80bca593389418b8db2a3a306440ec8257038636bc6d691d1259147fe38292aaa3eb005c05e91f50e4d37d638291ff1be94c661c387d50fb22194417879d0ec209b405e85cd098a1a148dd52ff84424bfa98bc48f1c591fb643287eca62b1f6c3fd5313875a0bc2988c70505620a6293dc4b124f64c3e3418e1ea61b495c05e530b809e0ad4984c221049d4c1e3ad80bca553035c0678de125523612982c0f501e6372412b8db0a5171c14945812b01e206328e3c705238d4c0e6a483a6a60306440ca925b1b114bfe38282ad0535485610f9214a5fb016c06792fc9b3b00c40198d9d1af6496c6d052fd811601c497dd27f0ea14be607d812aa5ef151427385550a7d4bd62aa8d2ea5e71c140f18394a5e3469407f81c0a5df0b6c1d352e58e221c1400d8053009e063494dc18f03b20702948c29f239d1e9639b87a503b246948a8c0270f931c1414e47a583021cdc035929b069e0d2c12b8ab50e0a313c64a8bb91a8e1b1c17b87a50f920c2c1848111050e0a2c0b283a70a261f9437287e710e51f2637e8705189e2ee417b87c90f711e9637e8ab503021cdc035929b0e0a))) (q (ReplayFast.packedGroup 6 0x16c12d81e903d636dc12c8dab03be36b406b80830d721ab41a481c301921c4438687a1105e1d841c383c71832442c967438784b61e84417875504bb09640f48dab0106077c6d680d70e0a0a64988829f266635f212dc25b04ba156c3ba8317024e1ae435683770692370416581c324821e7443287d5070d370613e82811b8209f414083171bea23dc1dd8bd091ef4bfc6fc477584ba096c47b8de70eea0a0471d8e25077648fa3bac25911ee373c12d8de704ba049c90b87750ab6461471d91e124f24a5472a527984b2373c0419335024e070c02d82cd098a4994964927904ce1e844178761017a033c93dd3111b1549e62ed8e4d22de393c29c8a5ca4cb0b3402d80d9017a1d74432879d04ce19c464a51e184b2373c04181c300b61c141dd92c901b20b1494a8e55098a4ce48e148f7824e096c90b877504ba09649328dc511ee478412c8dc50106070c0648de5075a378c06c92d91bc6131490848f781820a046f293131bc5156e12d812704b2156c90b88f71b9e49946e2521783be07ac6f348f78ab60e6c12e825b024e030490b8281247e499447b523f81820bc47125217824e096c2ad87750736097406491e1242e4cd407d808303860324062805b01b612dc05e87590eb61d7443a887710ca1d04393877d0ffe1e7413385cd0d0e39542ed8e4d22de393c29c817d032248fc1e6800924df10a42188072a47f030402d8017090200bc01884910146362a42fc87d10be1aaa8c2d3350386016c91f918504c948fe0649217859a4cc28f0c25d04b6049c064870524ca0e4c18891e1059a4b628f0c05b038648fc8c2c7a1105e1ddc97c47759ca249946f5455b8736097412d812704b21ae43568377062e0d242ad87b70eea293c060828105e238d23bac3170596070c02d81df25f21dd4427879f247e0a0413e8dc1a64a378a47bc2f11bc51ede6ec81df1b89156e959831717fe0b2c1cd87b704b2070c02d870f11ee2fd4285855b1ba645bc06d8dd5017a11f43ae8bed10ca12ac3ce92a924811ede1bb812704b2154c0f68bff0f6e05cc4d68201180a15545fa47b78e0a2f1a12ec25b024e096406486b90d5a1c146e48de124ca077c1a48e111c3609743b785391c2e1ece247802b05391dbe3828bff06f230fa12ec0c904ba4c3a3a2c3bb1c1d097612d8de103be386c09392651c220b3c93c82591b92020c0e180c900b61c1414e82990056088414f848f1bde385c29c8c831c1e0eec70480d92659096e6e0918504b609743a28311259a383a3a2c25d1b82461412d926f04b2372496a819509ab4c446c2425da30a370412d80c91c121a0c90b425b83d6035c12c81c30192016c93d9319267613543c8879310ca213c39487450f3a1d7c3da876f00de0a0412e825b1b9638d404180fb017a005c25e83cd262d1dbe06b81c300b6000c3b7828104ba4c6c71a476f9bea00c40038003005e035c0e180c900b60b1499180bd04ce064433b868323c1135698c81eb01ae070c02d81fb03e6064426a876f0eea21d442787410f621d7c3cf87b700de00bc001800700621ecc991c1c30192030416282e5017a099c14f867701421a0c6ca47b783d60a043d9c5771c6913560e180d703e607ec386870524f60c441c9871103de4c641e581eb04b213541408dcb1c6a064c2ba8da102b238c226ac1c301ae07cc0fd870d0e0a49ec18883930e2207bc98c83cb03d6096402d933d010603ec99b812d0f661edc9918865105e38d43a28761058a01dc26a80bca67b37642ba93231bae04b407981591b314cee382931901ae09640e1805b04fa4b9c3a0874510ea21943b787910f6607ec0f993371b960b141729339853e0a6299bc19103d6070c07d8193032a04b49918e351b26369c16282e5053e4a62991c55515354c6693d831103d6035c0e192cd1c8e4bfc6fc92e70e8a21943c892e38aee07ea93dc25903864c8c93d8dcb1b9a0eb4971527b83864c8c06b805b01f64be496a876f0322065443a92e30e824b9c6fa83ad24f54b9e02d827d006a01ba93dcd8924b637e28c2cdc101ae09640e1805b230a49ec99193191b9e389407d92f925aa1dbc0c8819510ea4b9c6c5874100e2496c01a8dfaa63349ec0e1918501ae0b2c8ee827d2646049c35c86ad0692370412c93191b964bfc6e353198386035c16591dd04fa07bc064805b0e221c3404180fb25f24b543ba8773109e2194971875f0faa0f1c05e83850d0605cc982867317f949ee8c282591b82035c6e48e1101f64c6496a93371b0946160f7812704b207b46e080d7230a372470893191b0a49ec99bc1910326367c94c829f00b64c4415a8e091bde0b1c143803505ca01bc93f87b2a4f74c646c282591b92370406b81c30e0a07cc93d87930706213c3da829d05324c44110829f1c1237bc14382e4a63309646e480831b82035c0e18705032a07cc3c9884f0ea60a6414f8031011549ee07d808324f605ea8c2c1ef04b21c443869185037a4c6498883c6a30b096418b8dcf01064cd406b81270386030402d92e7266e00bc0188035006e362c6fd8e4b0142028c92d829f09464b247278281058a12cc8e14dc181ae049c12c81c30182016c382839b1b820c441c99185062e373c041931925ce4cd499b802f006200d401b8d8b1bf6392c051925b09464b247278281058a12cc8e08076a66f09646e780fb0106) (q (ReplayFast.packedGroup 6 0x884188839b1c0209f413287a10f3220bc43a87610f6202f417281c51c6a47cc6f5421da426479c70d81751cd212fc04181cf00b60b3c05e875f109e1f5c29b853b1aa61bf498c8e3505021a2c10e838922860c641898647225508763458083039e0b3c1ab821d0baf17642eb912aa6331d6c43b87270eb221d43a691e70106016c382931105320a746c9829f042e00c423cd31b011611e40b8c171002d4c5e3488e24a627036c05e51f79c9a0e541d68e3ca3cf484c0ba91f71caa479c12c870501b64c4c12e82c9059a0e5470483ad1c1d4c4e382829d00561234248822105320a7c356916f0d6a182c99481d10106016c05e875910ea1d3498d931309464c5a72ad20f1ca94c5e3878705095e027c98f93169caf016c70f8e5d1c72395c1408037086e01ca8fbc0db242605d41bb825d0d5a479c8b786b50c164ca40e8808300b61c1405e875910ea1d348fb8299053a00ac110848d26324c7e0b98c4f0ce2313298dc031011d4c66248829f00b602f43ac88750e9a1ab435a860b01224c4c04f9317941a19c450553139b0a36346c192d9887a176c13e831aa3ef020c12c870505320a7414f802b04421234702849123ee00d40478d94843b02f43ae88650f3a0e1c135821d06321a2c89552d581860bc2967c6911c591dd602d870524260a7470b80230056085c11082cd1bfe02f413e80350eb20e1c43a85cd0eea498a8f3c0db02ea14e4731932903a2020c02d870524260a7470b8221059a37fc05e827d006a479c3ac4175a62e05d434151bb8966016c1ea91baa53f016c8ddc43d083905d68dd8e5f099e396c1ea843d253e05d472852a1875a391a0bac70501b6020c02d9213053a386c10b82211c0209f401a80730e8221d4391801702ea05c498d529fa376133c72d843d0966036c04181cf24dd49e62e6867ea4df016c3829213053a386c11082cb24f238026c3c0d9019e361a8f2d26f017946ee34191e5253e14e426784cb1cb24c4c8dd529f8a720744041855b0e0a12dc909829d2552085c11092d8a3cb05dc0b98179253e4b3c6df82590e0a4a847288399072a0c441cd92d51bd6479472352cfa62e4b3c29c929f02f205cc12c8705247e393c1cc839506220e6c96a8de923ca38fa94fc17902ee4c649508e51253e391a98dc4b308ea020c0b787110e1e484471a931123e6364c25581bd092e2592950c0830e0a484c2ad829d1c36397c10b82210596380413e803500b6036c2598387017a17343ad868710ee133c39392a11cb54c66967853926264c5e2658682a627393c94f8e3ea59f14e40bb80830e0a4b3c909829d042e08842ad92d8a61f0a7401592f98996123a96cc05b1cb2385c6ff84cf01b612dc165827d0d0e17341c352cf82ee130429c80830ab64aa602d87052426036c954455b8996156a954c29d087a385c11082cb1bfe49e605e827d006a49be3ae927f00e54996734850b1b85493e00480708ec71d8c05e523f9b7e14e46dd52359cd214e48dc52318862109a910c8650e51485e02d812ca3c3030417651bb8e0a30fc61c85390a1636ea12cd21304b146161bc81f28ac7485c72881dd1bd5143693f880a8637016c927431586360c54895450981f614e4323864302fe05f42af856306ae153428685092255442e16e82df14cd37069108e5d0976398a3aace5103d236da33dc75901790966064868304b1096e25e84c12461096612d81e704b2097612e82cd059e384212ece1f0596395212cc0db04ba09640e1805b0e0a19ec70f8ddd1cd246ec04180bd0eb221d43a0829d04424b9c702467b81b6097433d87551c35239691a8e5e8eab09646ec808303860324062805b0e0a0a7401582170442123c7008e5f04fa00d425f8387017a17342ed87591cb621d43ba467b81b6096c0ed81e70e221c343aa83c711ca19ec6e08de11c22385c8858e089b834cd49958dc0a2170e7429c8c829b8313140e1805b010602f43ae88650f3a1c3438881e703b60f1c1c382650bb60c448c28dc1221637a429c876ea30b173406480c50e0a393414e802b085d3706885839d1b821dba885c083098a320c9328dc18a7238b2472c70d0e22096c0f381db078e131412c81c30e0a37246e78dc51b960a041ce829d120e085c9324755898a036c12c87551b9209640e180c9018a016c382829d26224bfc01582171afe371c040803104fa02f41c387590b9a176c43a8dd30eeb1d049374755898a036c12d81db0386016c04180bd0eb221d43a087551bc24b9c9924755898a036c0e1805b010602f433d875f109e20b43ac88750e9a1c143aa853905324c4414f93331b1d1d560e185770abd19ee064855b8e0a1eca12dc25d04b609640e1805b0e0a36ac6d88dbf01064cd498f829d005608846d7827d252a370c166855b070e036406793211b65156e06480c50b9a176c2178db8870f4724133425d84b607a46d8825d050209f44728db284bb096c0f48db103d636dc0ef8dad01920974967933504b236ac04182cb01ae070c02d83870f4220bc3b084b901790e1e165870504ca0de452b425d84b607a46d8933504b236ac04181eb1b6e0b2c0ef8dad01ae1ae435683490386032402d838704ce17342ad86871b66370c2ed8db922de36ec25f80bd0eb221d43a6825c8ab74cd412c8dab010636dc0e187110e1a0b441e38c19252a370c33d9264870f) (ReplayFast.packedGroup 6 0x39447088e4d03a201a48b78e4f0d06097405e87590eb621d443b87410efa1ffc6ce83cd246237f22afc4b709662392213c509090a05c4341825d259e45bc04181cf00b602f42af84270ebe213c416875b10ee1ffc0e7817101064c7a213c43100d20f34213455fa49e45bc3af884f105a1d6c43b87ff039e05c404187a111ee157c3ba84dd09014b3e35a86ad1cba182c92e8d229c97016c05e875910ea1d040398007070d142624281710106016c25885091ca239340e8916f099e393c12e80bd0eb21d6c43a88770e9a1ffc6ce80090e0a4c4414c8d8b053e125c0474dfda2de393c0b8808300b61c3c1e6800900260f44039817d1c960a1413e81911ca637ec22c85c100ae496c25584128a1312c424281710106016c0e792cf04ba02f43ad875f10ee213c3ff882d1bfa45bc98c8509263f1c3c47b855f09b2338498884aa91ef397c2409311092e364a284c48500b605c496784b10106073c12e80bd1bfa1d6c43b877d0ebe213c416916f0a124c64218875d10ca1e74063870d079a004c00a817f08561734133826d04fa0de447b8c8307761384954c58d1a3514260e784b101061bf46a58e1b1c2e387c692855f0aee15cc28492a91bc14c660b887a11a4a32d421292e98ce2348a927c75910ea1d049274dfd82e2385497f8dfd04fa2a6a967c1cf0962020c38284cb099e396470a82cb017a1d643ad887510ee1d343ff92a1a4de120400493110532363414f808ea4df125c9888d8c8ff7016c004807304fa4bfc6fe448582e21ad435684150ff61a0c30584851c22499472a44858ff61a0c12e84b50106016c0e784850179494e24b84d4890b12d4341875d10ca1fd43ad88770ffe1d6443a874102e21e84242848f079a497494f4485887a12d420a81710106493c94f92630ce21212927c05b249d1fee20a81710d6a1ab43fd8e1124a6395430592658bb6348a929c4b502e2020c2658e4f07aa36a48a8d279237536a63f988770ffe3676240849724f51fee21e84b505a2020c02d81cf0ff6097405e87590eba21d443287410fea494c9328d9d027a01c40048033253e36a42ed8d9e9b3b031c0b7825900b61c4435c86ad22a204ec1a0814100e206ec01a8d9ca4cb020c0e7870524ca49bc97f829d0a1636bc10b92a11b61494e3ae88650fea1d6443a8741087a12d42ebc05b0bad1fee0e784b50106016c96787fb24a602f41658e1b0a16140c954cdb1029238623fdc4cb039e10f425a808300b61c1498c80bd05964aa41ea93110532106c6c2829f0ff6125c974931aa633016c3ae88650fea492c20d52cf8996073c25a81710106016c386870f0b1a494c05e82cb2552386c6f093110aee12ac6c2849719b1494e26584b50eba21943fa924b24f24a7a925c1cf01060f54954417181b605c2913c6831ca905d605e9227025905c60ba825902e215ba6c0c0bd0eb21d7443a88650e821fd42ebc0710012106a0b8c5d702ea13342688e5502e236048fbc6911c55360612c87050bae05d4266817123ed05de1408ab282e3484c0ba84d102e2175c72a84c9099a12c435a86ad0c1611e40bb92530bb61a4470444799aa611e49674d5385920b347044171a426175c0ba84d11caa132426686b50d5a182c9258d5326324c442eb8d8b02e247cc0e28d80a6331c3c043849709561c14619524b82ea12c4041817702e64c64925931102e3175c0ba84d11caa132425881711b094c662eb817509a2395426484b11c2e05c61668170a49700c424b808d0e9e21dc4048d4e8baf036c2eb4d95a62236528f3c44909c508760e780830439360e06182ec9aa7498c9294d4f887a07e427145d782ea175c12c91fa8baf05d412c835723ce484c2eb479584b215ba2ebcd53059e073c0ba825902e2360c2eb91a31cb1175e0ba81cf01061e5429d85370bad1e5612c91a31c29175e167805b017a09643828299053a0a7c10b822123461d74432879d0eb221d43ca82cf00b61bf46a78e2b1bfa0a0401a8249048e099c132865b05ea175a6c1c2cf0106073c02d80bd0eba21943ce875910ea1d0420a84791c2e498c716828104ce001c03744798106016c05e83d508f238243ad88770e4e1d6443a87410106016c382829d042e08846f78035050e005c03980f5088210dc6cf8e1909ee384a23cc05b017a1d7443287f5249505c6041805b017a05d412c870525fe4c4414c829d053e085c0b891a31cb21d6c43b87270eb221d43a6808300b637f46c6803508f105c6041805b017a1d6c43b87270eb221d43a68d83006a4a8470b8d8507aa05c2950c05b0bb609f41c34d838eb621dc393875910ea1d34041805b1bfe360c1ea803102e305c4045524b8bb646ea6a9c17506ae09646a991e7a34637026a9d2131c3e0ddc12e81cf0106096402d80bd0eb221d43a087a11c720a043eb91a31cb91f5e21e805b0e0a01cc01880351b2a492c70247a18eb221d43a092131c3e4b9c9824799862e47723b0c4b509663962345c2c7059638222ecc05b0e0a3854715829d0502085c133435784b20c4e268856e843b03ec18b927682eb05d48f38e69043a45bc72d84c30106036c1898e51039e45bc72d843d24dd08768f3821d01b2033c71a93111b2508760ba91e71cd2397c25f821d0626394218cc2590e0a4a841ca43138106096402d87052426473c70d829d07320e5414f82cd042e)))) (q (q (ReplayFast.packedGroup 6 0x96406b80d92476361a39ac6830e4a096438288f7028613443fd80db099e12c46e58dd51ba60b1c3eb47259b12484c392814304b21c1439a8d5322de123c6e98029031d354e39a8d5304ba1c9412c8dfd02861e9412c805b1ba637746e48dd5010a12fc97f93112346371c6bf87fb043209f40678671070d1cd639282590ade1ab46a986b5082a182c12e87250286096402d87fb0e6a11d42478029079a0f648d28dd11bba497c21b84c3083a25343fa88650eba4c4a39acd5302861fec12e872504b237f406d84151b82050c6ee8dc91baa176c39a4dfd8e221c146fe4725a4261c92395c2710eba0c443954d9d8d1a3982392c1430e4a36743fd8d5304ba395a6cec2592346367272bc2590e0a23dc72b4e6b80b6370c7188e1e9caf036c258814300b61c146e9916f1baa4bfc9888299010a371c6bf829f017a00d424b9257011d1c966a982590e0a23dc3924e3d8e0a096447b4e31862e04aa6facdbb1bcb0c5c6084725a426050c6ee82cf087a036c2588dc90bb6050c02d92ff2622371c6bf827d0e49354e0a182590e221c1406d8d531b9e47a40c7802101fe37d40a192bd1b9e4a9c02d84b1099613442678e4f1ca239341ea8de49bfb47a40c7802101fe37d66fa80ca9aa7484c6a94df581ce03b40e04de5887a142c038841b1b5347e43a04d898286096438288f71b9d354e34180db0286132c26884cf1b1236746a987fb059612c43eb4d9d8286096438288f71ba536260a182590e0a23dc6e44d53828609643828dd511ef490c0c747fb83a6075c6df82571bb11f5e93c873580b6021439a91ba8287036c0a147b1a40a1fca3d0c5310b0d17662b78e508abf1dbc6414357a47238e218cd16f0c1505c605e875910ea1ec43828775070e0c4410b876f05360a7c1724143828612d425c84b30abe0d5c8dc41438bb205c49098e6b0d22050c18c85d902e2484c73591f70fae020c12c805b1c121e8405e81d1234638d23d0c25900b61c143ae88650f3a0a741cc8df5042e0c4413e826482e3484c3d082590ff605c23d0d2130f4217640a188f7099a1df40b8c5d90f42097423c85d90e0a0a7414c8217053e05c46a7c6911c3d05c6041805b017a1d74432879d02e20a048e1826506221dba47bc6911cb91e8618c85d91c4a38e418c92131c120b3c0e781710106016c382829d1bea085c13e925d070d17660a182590e0a17641cc88f70d060ca43d048f7863223dc341808309a2133c70a8e5b0502074490845d9a426050c34183190106016c26884cf0efa385472682cb017a1d74432879d24f2176247bce2b0fe3133c3414143863205c435a86ad082a050c3f892131cd6182c34892651c111fc69098319028605c4041805b04ba1fc405e81cf11cb4c5c72a47f1887a1d6443a874111ca1a4402d87f11c3d239620a86ad0d6a182c70492651c71050e0a186828fe30a0403b4143a426050a23cc6911ca9050e21e831902861f5c23c81cf1caa1a44712805b1c1237d447285db04fa1cc223cc319028611e43ebc25d1aa639aa23cc70f0e220c64382814305320a7411082c30056020c02d80bd0eb221d43a087f111ee11e470f82810fad23de20a848d09461a4472b47f19c1237d496c8e3882870c6412c805b0e0a13440a180b703a21df470d8e35084f0e541cc828107360c44382829d0532085c14f91668287134418c8083084e050c70d8e35058a23da0a1c705084e132c21e83190106016c14e8217044223dc0a182c51c2e37bc01a828700e61d0443a87f122a1050e18c808300b638247168df507aa00d413e80730e8221d43f887230836005c285850301ea36cc71881431b4123de3828259072a0e6c14c829f0996016c05e875d10ca1fd43ce88e50cfe470c2e682812376385a472c2590e0a0e641888e091bea09f49204427899610f418c808300b61c1414e8221084e38447128dfb058a0a0401a91e4884f0c64041805b0d16109c05e47ff817a14243ad47fb8ade1df218cd21306311e862678e3c8f2b4ad40fd477d839e074472844858aee4aa2213d2790eba21943fa91bb253e492c727431984b20c6425884b50ade157a18cc485084e09642b78318890b1214213870504b20e541d68319234638f218cc79523e61c342c6877d06311e5612c8705072a0eb48f98de48efb05c43ca4485884e09643828395075a47cc24281c51bc912162428427241e1c1412c8395075a1df470747958aee346a3bec259084e1c141cc8311072a0eb41cd91f30106016c16685db017a1dd43ac827d10ea37946fc878d260207ca3bad2250179121621384cf0e0a09641ca83ad1c7a109c265870504b20e541d692791c7e0f548dd870504b20e541d6817101061fcc43b87ff0902125c9888d88884f109c24284b10f2912162428e11084e09642b781710106133426884c91c9a395472785db07aa36a48dd450990ee1ffa242c485096212d425c84b30d0646e2242c42704b215bc0e784270106016c26684d10992097405e875910ea201c2428e151c2e494c6a744858106073c02d80bd0eb621dc3ff875910ea1d3426484cd02e21c14242843d25423962242c083039e016c05e875b10ee1ffc3ac88750e82134426684c902e2121472c926f0ff61202242c083039e016c05e875d10ca1fd43d085db25fe0c6c8dd827d1bfd109e0b8808300b61214284855f084e) (q (ReplayFast.packedGroup 6 0x182c35c81ed1c2e398c93185d9069237d22ecc70d03b607a46f4858d1cbe15dc69841ed89a60324341825d0d5a1ae42ec834903da077c98886ad0d6a182c6e092490e221c3c25581bd0efa1d146c28de1092e06544f047458e1e12ac6be8d8d1b1107b635c86ad0bb20d2426980c90d061ad4305924901061c3c38281ed25fe4c4414c829d095622e414f821701f6354c6c38d8b0a7235f43a2855e8bb3134c064868304ba370492480830e221ae4356870d03b607a43b092ff02960d041e2855f0a7238046f593110bb2364a3bec0831b2a4c146f685d9892e035401d925889a7050c387870526220a7400e80230bb2134c6ea8d5b1b9237746bf80eb01961df45fd87fb0956376c24b85d119e51df626985d91bba37246e786b90d6a1ab43058dd30bb61df41a48de51b551df626981431ab6052c6e644d38bb21c1414e814309a635a472a877d17f61a34729477d89a649ec97f8dfb0076384402f85d9255a393c041825d0e0a0a7410b8e4d07aa1df46db80fb039a005c39388770eb6035405e477d82861df46b444d381061764382829d0046007414c829f26224bfc35c86ad039e134c20a91a30f4a03ac3be80cb06921fec5fd87d71cc21a3473147d78e1e12ac45c87d7181e0c5c3468e1c981f36243388c128faf387c18b87d697f703ac011801d17cf118403f47fb81d6109403f47d79b2a48d424b8be08f4b050c26a8d6c8efb1c143eb829c89ab050c6ba84bf1ac2017c3be44d3839e020c2ec825d26221ae435a86ad0e1e370430587a50692134c2a984ab09aa354470b8dbb1cc6498c6c7831717f6303c5f380d5043a139c89844d58e1e4c4425592ff0e0a0a6414f829d0106073c3fd86ad0d6a182c6e09249042e354c6c58d7d09aa37bc24b80d50076383c92c815b1bc135f638784ab062e35f46dc84970bb633ca6c5d3111b1236346c584d49b1336245fd4d8d8bb636346c5c49717d93626607847d17cd354e0418dc31b2a4c1472e80fb1aa5134e382829d00464bfc9888299053e176404181cf0ff603ac26980ca8ff7370492487fa8f4b1ab42ec8dc124921c1414e802700460a6414f931125fe1ae43d287fa8ec31ab435a860b028635846ba8d6b0ad249922ecc705053a4c440a186b90d5a1c3c255868309a2133c2ec8dd91ba6373c6ea8d5b1b9235fc3eb8497069236ac18b850b17bd176634184cf09a21c3c98884ab0e0a0a740a185d91ad2393c93d8e511c9a1f5c24b85391b6e142c66745d9810617643828299053e0a7498892ff24924a943b087fb0fae362470b8dbb1cb2363c72f82cb062e03ec28580d524ed362695286ad0d720d2434180c32492020c387931109561c1414e82170046007414c829f25fe1c4435a88b901f6361c29c855f0cfe01fc3038bff25ae119c18b81bf1b3e384c26a8199093a275a6c3ce5b1c02364c6a9c3d50076125c06a808f002e48843a848b98e1e12ac91f8d7d092e33823fdc1430efa35b23ebc02700461ae435687a582960d0409d477d828635846af8d55059600ec24b80d50ed74c3404745d98bb2373c95287fa8bb34a943be44798a7248fc18b8e1a884f050c06f8d5c84b314e47234143a426096438288f7028505de427876a828711e42ec80ab016e05dc0a1825900b61c146e484271b95176606d92131c7a176423c916f02ee050c35a86ad1b92374c6e582810ab6483c30584c30bb622e490845d9a4261762392c209079517660bb86b90d5a176439282570fae1dbe97991ff075a0d12392c0d901ae05dc0a192bb1b89176671e847902ee0ddc0a18dcb1baa37242ec84b1097e489a2ecc28102863754042921102ed11e60bb814304b21ae43568705072a0e641d692b9068905de0a182590e0a1c940bb8dcf1c4a063c01485d91c9e123c26584788bb305dc2ec92131c211cae02d872b01791766042814302ee4af46e7870504b2063c07f8da323d2064439287d7254e3894933874310ee1d3c2ec81c71bce482c6c584970119176639281771c4a050c6e7870504b2063c07f8da30fae499c3a088750eb20b14042805b017a12c425e85d882ef484c0bb47359bba1a446e5417782ee050c12c873523f61fea39ac7250d1605dc8b7847502861cd491b8dd31c2a036412b82811b0d1cd639281771c7a1a2c2ad81431b96372406c828102863774261847524be36246e44177a42605da395c05b0e5505de0bb87350e4a050c12c825d1b32095c3b781d30ff6468c6dc476f8e4a1cd40bb825d1b321f5c12b876f1aa648da3b7c73504ba1c940bb8d9904ae1ae435683490966473c14f80850e0a09640c780f123d206443eb825700b602f43ac875d10ea21943a687410ee639ac6e8876f263a022c6c2806f056a4a723b7c08500b602f43ae88650f3a1d6443a874d053e050c3d28281238619c43b7838704d611f40038219062e023c6d782b51af9374602d8db31c6238226ccc14304b237746e58dd51ba6372404284bf1b32468c3fd4d99850203640a187a500b602f43ac88750e8236646d583170ce21dd26ccc28101b2050c6e880fd24ce36626e8c0690286016c973806f1b8e00bc01b8221005a0f5c6e84177a42605da6fec39d03e505de39a87251c7a105435686b50c16050c6ee8dc90bb6050c0bb8dca9b13016c382829d042e099c21e87309b0f1e646dc4d539c2e36ec14087988faf) (ReplayFast.packedGroup 6 0x1fc2afc465094d109e04080d3054200ec04540bd86ae05c40a180bd02b635b46b4808503b247a40d681912416095c0a18d651ab24a146aa8d57058e01740e980392522022c3a788770eb61d5205ed213028602f49478d688483037404287550afa47c43ac40bd82861adc05e928d1ad902f60b882570d721ab41a4870d0e220d5c1e3855f0d1605bc0c08427010a11fc3be81610f4a074c12080c1019a1f5c05e424182e20d5c12b86b90d5a0d243868711078e157c0b7818108fe1df40aa81610bb2018c23e807f0862095c213868b010a1e940e982410eb21d7443a8865100e1dcc3eb81e50fea06443db80f31b4236946d3857309c603746cd47f583a6095c2138705031a4a2c0788317025a38642828e1a8faf095c213870523d2063c0c880f10f6d090604282408f6f074c3ac875d10ea21943c6877302560c5c7048de124ea37f23d2c2571b5a36cc0e480dd073a02f43ac88750f1a07ec0f98dbd0aea06446df81e523d11df62af816f030211fc042868b04ae109c0a187051ac235949358d591aba0c5c0e9839d017a1d643ae887510ca1e343b987611aae03fc919818c8ec303cc0954357a4260d5a3a2c0eb0e6b0d2c178435782e21c141ab81d9248914ee29d855e89ab13546da46478286359a1abc17106ae050c6b487110e0a4c4414e8027031a07040aa8e3a89a7134c2af464381d60bc22ecc0470e221c148f644d388fa36d426a8bec86af05c412b86b90d5a0d241ab80eb0e221c3426987448a7711f45f644d5862e383a269d28f06ad121611f9128884f017402f8db086af05bc0c08257028635846b68d5d1ab2017c165808503920c5c1ab8d75097e473c97f9311053e357c6aa80d100761dac23e8bfe86af021402f8705084e12cc05e875d10ca1e7493c923d04d909760ed80ca84b70304061856e82e3484c0b841ed899e4cba0b8c1ed02e237340a1815b1ab507b60b881ed04b64a9439a425b83da05c46e78dc90d16372c6e280dd1baa02140e4805f1bb2096c05e875910ea1e341ce8dd91b8a0374971417182e2097471d814302b635a212ec17103da393c47292a504b90c56031804900fd09766f38e510a721c34242417182e207b412e83150d220d5c7114315862a392223cc4cd0c150d5e0a1815b1ac90c560a191ca84bb05c40f6868b0e221ae4356870d078e0d5c12e8e171c5a37a402f839d01ba11e472f81e90692134c6dd425d86ae1c3438881ed078e05c435c86ad0e0a09742a981e906920a6490182b5062a37846f18dad1bbe0c5c13d8a4e862b0a7c35c86ad0692157c29b853b0d16073c04186fd09aa0e7406e8c1908fe176432386430ec2352c6d8831517a11d8602f91c304f62f4418b8dae8bb3387c702805f04f6470a26ac6b90d5a0d242af853b0e0a38246a692c917a24acc8988bc70abe05cc4d6809f17d9134e18b8bd084bb1c3438881ed078e050c12e877d1ac90d5e0f6817106ae38b43488e6288f337a40e780830e0a4ca405e8c8318361d640b988750f1a07ca1abc1ed02e20d5c90184790d16353c348839d039e020c02f870505320a7c15a91bf04f6381212ec1ed02e21c3438883c70b1a097423cc6911bd909761ce869104ba39a21abc70d0e220f1c34581cf0106050c6b28e0906ae38e423c8e3524060114071856f00be050c6b28063099a38ac12083d50bb61d7443287f500fe10c420e44798d721ab43b04171828611e494a81710f4a35b20b8c70f0e2207b43828299053a0884161847901ca008c34581cf01064a4c06584d1099e49242ec817102b6096426a41718e0a0a7411081431ac215a4070928324f205c223cc705053a088414c829f03da1a2c0e7808308f2385c7168dff1bd2017c13d839d01ba4a4c8e1447983da4a5438787110e0a0a6414e82210586085c011829f0d16073c0418143252611e426880cb01c61f5c6b244798e1a1c441e3868b039e020c3db87d701c6032c267858d249211e46f084d31c3511e604181cf0d1609043ae88650f3a1c3438883c70d721ab43fd83490abe14e423c8e0104f609923fdc083039e1a2c120875d10ca1e7493c826704f6052c6fc47d7828635846ae926b2506017c1ce91c28f6f1c346f18e350a7212123d2c15b1c7d17660a18d650bb238d23afc75f01791df635c86ad1c6a1d8629c84d50abe052c1a44755896649ca2ecc53902b6135638886b90d5a1c341a083c30abd090625980bd01c20902269c39d04bb14e42bb8c7a83db050c35c86ad0e0a134c0e181ed1b9e37546ad8dc9010a017c16592951bba4bfc9888299097e371c6bf829f0076125c3b580d10f6e37140ed815d069236ac6eb83170a0a2fd20f6c4d30386050c382808303da13546b48e1100be4cd42ec825d1caa4ab493d92ff053a37ec5fd8e530ba209fc06a838689ab07b40a187050bb213546b68e63053a2fec6ce44d58e0a134c14e802b05320a7c98892ff0d5a17640f680830386032406286b50d6e13545fd86030852117c22d84f88e8b0f1417845d9a52a134a2b1c5310b1d07b604184d30386032492486831b8209740f68e4f1c223954726933507aa176c2ec8db701f649ec97f8dfb0076005c39388770eb61fcc05e924701a2158a2ecce1101921a0c72a8e4d0bb61ab435a860b0e22049c0ed87551bce14e493d9311032a06f44f741ed8d5a134c06486830d6a))) (q (ReplayFast.packedGroup 6 0x37a60f08105030d12b633584ac9bcf030c3414de58a6216226f1c08b0f1e07d26f0c0eb1bbf012c89f4ddb83a60c5c0954dd981aa00f424e808e8bf30124234807e8be717cc2fc86c087c70f8c1f086c0877f476413343b9877e0ee438c4dd78aaa07d26e8c311072d373e10c92e723b209926e6c237022d372e0768db69b8f11642144dc5896e19ea6e1c06503ce032a6e0c3b70e3136fe0188449093a01c46ded2fb011936ee90e91ee9b731514408425d80ca09726dbc3b105e136d60f58f7c9b6715f42714db1879e106a6d7c0fd027536b60fa808d0f1f49843c74dab89a21a126d3c4cd085d3696266842c9b4714342714da187ae367e266915e9b3b05c40be435985ee0d626cdc49d011936660cc81189b2b0c243dd87df073d364e2be81f49b1f11648af4d8d8bd210ba6c5c12d23be09b26c4c5c10de219026c3c3d722bd361601584129aff114403b4d7d8fd612441f84d75825a48743b241338a1604ca6b9c67b23dd205640a81f49ae307ac2b3417782ee1cb26b7c3d7085d35b6011824e9ad70d540bd4d69a4fe01ca6b3c191023135963aa80330ecd358639987b89abf174c6aec3cf0839356e3f2870a9ab3133c0654d578cb620626aad1530b71354e0f9881597ce1e42355c8150d55353601c8d4c868f022c1a387509aa349fc03b4d4f8b8209426a6c08b1a971d445f3c7690231221e38587e507410f761ee83db0d810b0602782c1094a0292442c1d10cf5220e03791db18350d1e93f806e867f0cfc35983468e57019c395476b81021daa1c3c05f070d1dd602f87749103034492c487f80d24562398c0610e6121f60e3921a90f7036c8f3421d8596087243bc4bd248d21d604092fc90db18348b54761838e1d82432c06917cd21760e3921690b312d494f484f81024c6a2b4c1430ad1212e228916080e7016c039406f80b601ba03ac05b00e901c602d807080ef016c03b464f8dfe193a325c6ff0c95192637f86488a831c042a0453d8e0214f22dbc6c50b6d16e636285b882f7020c0bd426580be0992047c081011d05f6041817c82ff020c0bf441f80c2107a20ec0610839022e040808a89070214241441b80c2106a211c06108451086030842084d3017c134426d80be09b2133c05f04cd09ae02f826a82670174099412d80ba04b2097c05d025d04c602e8130825701740954481810a1202046c081011902460408090861b1b1c186430b8d8e0c2a187c6c7061d0c2636383088dc31b0c37043598e060d622a1c7010a8514fe380853e90771c0488b435d8e060d721adc70306b51b9636186e48b771b142dd45b38d8a16ca2dac6c50b69207e436881e906b21b441d481990fa21723d4c87d0f511e1e43e87868e53219439447fd90ca20623b4c8650ed119ee43a867a8e4721d439147e790ea1ff23f2c7e70fc91f463f387d08f831f9c3e047af8fce1eba3d3c7e70f4d1e2e3f3878a906720d44194827906a209a40ac8351029201641a8804908b2164425484390b2210a401c859100520f642c883c8e67221c3994841910e2112418c88710811f6e3ed8830903b1f6c40e480f8fb6203a3f7c7db0fdd13b642784ec905b213c416481b909e206a3c9c84f0f251c9e43b87268fd721dc3f5479790ee1e5a385c8850e15218e441870a90bb21ec385482991021c2a408c87f0e151aae43186aa8e672174355455190521542276c81109d9005e39980168e5b1cb400b47298e52005a393c727002d1c8e3918016983703ec02e920c8ebb07143ae4c198d8e4aba607c70125ed2fee36a91a093df015c89f48e580ce4462138c06704e109d6033827484e7019c13943698e0a0da2214c069085104ee032813a80ff018c03f442b80d210aa216c0690859096623a82589173050c93e482f87be453a400c049228109e603382788ff7050c6ba47f5828635c23ecc1431add1f5e0a18d6c8fab050c6b547b7828635923d6c1431ac11e960a18d5e8f3b050c6ae477d828635623bdc1431aa91dce0a18d5a8edf050c6b947678e8621dc3b381188ebb020c07a819302f51d6e3df875990b21eb23aac0d924cd1d3e1b8911c8e6f19ac253442f80d210ba345c1df0add157e91487d48a7716048a444d3905e1f621e4c79d10ca1f521e0c3c90e2a0f0212cc0bd0d721ab412c82570edd096605e91f30e224c440de82590d161cda12cc0bd0a7646d48db8705073203248e786830f92007404291f30386079c0f592ff26220a7c269855f241e096497444d38286134c6ac4259817a1c1429d839903d64b3412c455f8d6a1ab43018be70c1514ee05e91f30e221ae4356853b068a157c98881bd027e4a5c0a692c113ea096612c8dcc8d1734948a18173141917663ed88008abf191c29dc0bd0e0a0eb463b839489a7050c6ad8d5d0ad2357c6aa80fb00760654068808b02fa0d5e3a6817190ea1dea05ec0bd1c7e05c405e8e3a82e305c412b80bd09a6076435c86ad06860d5c382818f09ab00842ec435782e205bc35c86ad04ae02f41a181810e1a0d5c38883c309a60764905870f09aa12ac29d44d3817a38ec0b88357017a191c2af816f0d721ab412b834303021c3438883c32426134a2ecc02704e1157e0b885d900c602f412b870f0d16030403f874f0366157c0b3474f8e1e12aa345c1710bb2018c05e82570e221c3c38291e9031e03fc0e0816701c6) (q (ReplayFast.packedGroup 6 0x43f41a7890304a922b60348063115a22c2457c06900c6233c45888af0a2a22b6455846d0802137445648cf80d2019c03288cf0e3a465c1a8907f20d61bdc8608fb30daa243a467c8cf0dae03140338065069e0cfc1a283610729233e03480630032008c47f88fd08e218dc31a8255119e23c4471823f017e0bc40348065206a3e4c487c5071249243617a8d9491fb23fc05f806900c60064011891104aa23f421c84511d6e09ec1788ed091fb244447e88d1121a239c487857d05ea08fc18487bb0fbe24de17183a6922301a403189031096239c13089110daa4cba481c6311206138449b4f918a0e3e426f7c3cf1bdd23fe36e80bf00d2019c03280630032008c7cf84710c6e0954178907926863a5475f850711fd4d0e83c84b52682019c03280db26863e44283851f1036175a9a1c06700ca0a1c01a8f9700e2141c3a3881b0a3d41e6034806700c63b14814d029050e41627cfd341018e031403480671f3e159c83c4f9f818e031403380651216141c2b38f9ea68301a403380630872114476253319ac20c22481c6310c6e4cc2471c8e304c20b8c48148e385c6238a478c8f104c224fa467c8cf04c2236a99fc27b04fa3b4a99ed11922034a0c18450f7879e0fba49bc8ef04c224da87ac7430fd60fba47fc2e311fd249649288ed04c222ba83fc0c7018a15b283ed0f520fa41e42e7907ea1eb440487a85d121ed44062e985db22014cee063806900ce1b5434186089c771c1471d533987364cd299bc27b1dad450e1ba9142a66b02fc1785333850209f4817533191ce0984488532f80d2019c996c59f0c0d4cae03480631dbe4ca61409084a64b006401182548baf1d1c3fb843d0bad37d60e48df4a6470b141c347318e62099a8c8c1cd039e46428c7d18f07414c86085810103754c7e14e8297263b0bf497ec36d06d10d5e06a81d1033214e46cd835725f94c6e1e7843508354c664f2851713ed4c5e16682669ad3138c6b4880aa627133c21453118be248ea986c2b305d94c160618684a603128c97fc3d909114bf607a819902f94bde1158270a5e70dbc38c417f8a7205fa974c1d7059e0e22971c05d03aa4afa1f3c3e70d814b66084813aa5af038c03f52cf908a2092966c06500c6084c0b2478590d220e42d941a78f0a069a716c7051c594ad633092b4a2c71c7c8b152c98a0213bc20952c18dae18f437952bd8a52466a95dc6a706194ae62ca85b2a56b0fb431185b2a5671874959883d0b6a1a7435386e1233a0c32959c7bf10de0c3434f86e0a53f167c94f52af8e2612ba204c6710b3619221fcc3f9081200b2956c051015149e6363927890ab20d442a52ab8daa1bd638e86f4a553044418652a7902245ec18452a18e3a420629686f688df101423743bf877e01ca7d0cfa120a60c5c840529f8c66170a94ec23b0b754a5e2c986c52255479e8f3857ea52711f4883529186161f0443986e2a51f19a438c528d8ca649aa945c52309f14a162da9283907a1efa93ec2f5061549ee09081be835306a438552798f7a306293ac8690f763062939c6cd24d71b0c935526f8b2a16d2935c94f24cf18ac37052658c4216d2931c47d0a79497e23e864e8bc31784360485790ae20a292ec829107a16ca71cce390c95496638188188e7b1b3439e524f8f82493a39ec31f0dc61cf4439525785ee2182929c03100e24bec427524f90e61b82925c22704e549262269247a3b604aa922c0510149490634e86a50a1d48fe116923d845e1b0291dc21f04e5371e1eb8dc6a473176c210523781f605d291ac28d20d9406e16581d724a1406680d90f90aee406280dc5730afa406a919c0e705620292918c1e306ca061a915c0ed244f077c0655225889242da910c4cf0859486e156921784420a6a908d009210a42ac0ee83b10721483e7a480391ee1446632d9118a41b18742dd920ba24e1b828ffc5950b7147ee24b84931e2d47de16f91369c3f387c32551f38d321cec4374ded9bda106a8f8c81d0e953f067df8fc10ba23e6a8f7c031092e02328f6c539090147a60e680fb02f5479e4198862a3bf010408c51d381e603ec78451cb8216063a8dfc7270e8505d602e8174a373015c8dbc5c104a946d602b802ca34b16948d0c6d90d8145ae0618273003a01fa8b3c1e1020a04ea3c5c4c70f1545860e3922b026145660f18365072145461b2829aa29f45ec3f05143813e07028a0d13f147218845d8513f8c56187451b51198b2616d288bc59323a539ae07f81869cd310042804e638cb621e2730c6bb0b851e2e1ef842883531e2c0d44e5f8d8e20a272ec2f50f820c2272dc5450afd388e32a8e229cb31c240408e3c9caf10142804e559052394e422864e9ca31fac4044e4f90d21b8a726c5a30b4200b2724cd49074108361068201019538fe09084fa9c7b0b7c1534e3b86da1c6271cc845105138d6385869b0dc538c643c82f724e20d72716c36b0e3138ae4a786de9c4b0bdc1ae4e23810a386270fc86b109138764a786e29c3707c40d34e198b2a193a70bc3652555385602f87f9249a4734928800d04cd384e07280ca9c23006c1274e0987ae115c8af4e0583e61e3c0454e0180a2028a6ffc05304a937f620e8da900e537ee01c805d01a237e43b0921d0e9937e60ce808a9beb0b1c1ce83849bdf00dc21b841d1bdb36a40384dcd807e37326f5c0450145) (ReplayFast.packedGroup 6 0x18c03480651d36071c079812d22b6019c76280bf00b2006405082b109c2135c7688891058a1d7a2c1c19d01a20232160c06900c60b040af8ef88583018c03480650a26044406280211aea39dc1608ea7031206bc0b242c180c601a40328e9b022235d473b851301e61f5406380bf003207340968771240a0b0405180a10cd6366444b891f0a0205cc98088f91dee0db40bf87191df6160c8a44d9980c6019496f42c180c601a40328e9b01e60734096877123aa48146ba8e770a2604440638191023205f4020803f1de23adc9808ef70a723bec0b280bf0582018c03487d5018e03140db87190b06159a6bac06300d2019474d80f31b323a9c0e68d7506bd366601c806300d2019474d80f300ce3b1406280210312063c0c881190eca48746ed83651dd113a6031806900ca3a6c2748ef90a0a3d7c77d435f807236620d8c0c5004206c41af81869ebf031c062856e89d3149c274435780820d5a6d6c19d1b593d5e35884fa9d5f00e40688fcc9cff170c471c6bb09fd13a603180691dbe019474d84e91df2057c75688e30aee24ea471c06900c6031c06285671df513a628285150a3222b449c43b79cfe13a40348063076e4d5476f43b789d20edc4714e7f889239fa1dbc159076d3a1e150808e9cff01a4274843d21660edc0ac8f769cfb167c2e1488f90de1b92274c3b709ee3a1c44784e900ca018c293815f087a39f49ad8e7e9d233a0c2ed8e909d1b4d2c6e0d335077b0ef46e04e87911e0edc2748e8700d2018c74584531efe3abc37880651eae075425b80db00ce3d9c21880591d1a494493f86410b824b9c7af4eaf80ce01a47b382c505963da47b983ad26693a3606380690102021478c93011ef13a1e27b83b692431f04187488f876e01a403184f71d0e10f47b747db8ef21f6c2b0488d8d961b8a1dbc4e90aa6019c032806300460edc9ab8e8d202e2484260888d26be3b4c74e8ec701c20b14219850b1de6223c9a292e31d72473410c827b04ca0c4418b8eeb1d5e46fc2c34eaf82a63aba9afc439124301a4031855300ca3be474d85730a0a4d7c4905017a6ae10f422880690a1e3a3c2a98065004642747de8449096e0a0416290e7268a24d49af8153202e15dc448887ca6bf054c2c4535d8dc2467418551bf818a1c7c1cb4f7b81b20a04162867b02ea1d04002806e876f0edc746c0691d1a10f42288f7a9d1b01a40318e8d1d150ede8df9357076e4cd28dfd1bf26af01a49ae843d08a242fa446c43d087222328dfc4e9237e0ef499a51bfa6ae154c38c81530b164cd48df843d08723abe03280631d5e3a749adc5770a1624828dfc43100d246fc2878351269546fe034806500c63ab477c857d1d361414490488d80d2018c4368f0289d3223421e84e8a0ff198c122830f11274a0c2dd44e989d241fc8df888d11261144034935f217d472613e8dce91271c7c449843d00d24cd477ec4512139224e21e8e8f050222fa446d1bf20fe13a40348063004621b49ae888d1df23a3c77e84451de24d1475b935f0e3e4cd49b08ed0911b4d74034806310da4d6c01184391e0610cc25a8ef3268a3ae49af806700c63b1c10c80651d3a031402c871f0b064cd47578ed3038e037c162827b111a3bac1cb831104ca4a1c4499250911b0b140e38059062e0e74132888d23914d8613d88bea6bf054c2c7535d80d2018c76f84391dc14c8e13d9322a6b701a40318f0108723bea9acc0bf05d94d5e063806700c60094247935384b21f5a8dfc52720ff46fc27484f720fe10f4031935326ab10cc76e5353a37e056427451bfa0fe10f406380c500c646fc2b68f00a0ff4d54274935320fe01a40ac88cea6ab13a49a9806900c6056476f5353818e031403491bf0ace43ba83fc4e1115a24e483f84e8a6831a7c18551bf89c222b48df8938a48321a43dd927ca0ff41fc8dfc519124141fe27b8e8f00d2018c0118ef90a1e4d1483f89349d1f01a4033934120ed24d6228904c8a1f114422990f089d31384218806900ce018c01280191d1e3d9c74588e308a63dfc28784e9082617048df44e989c23a3c03480631d16114c7bf8f6f08a23dec378850f1272224422480db11c6019c7b38059081624842748934a37f41fc7af450f9d1e4d4a274c6cb0dbe21a443388391026490428785b709d213ac01a8219237e4b9a9a9c06900c63a2c22885271ef53a3e21e8e8e91630a04458507f84fa22c2747c0631d0e3a3c73f815f1d1b10e47464e8f80c601940f781650a4e018c83f8e8ea6a31fdc926915b24a2002c096534f8b2a19542da53378b3e1712764d3371d914d36320863f0b3e17229a5c0bf0c8219a41764881810622029a4c5930b654d1e1658798a68b17046ff46098f760c3a302c6090d5e1812992c5c126494d0e2e082bd04a53f360ce8d949e4f3c9c7e681991e553c9e0ce81931e4d4a7690e812a9113222433d52378cd6027c2575079839a48da7cfc8691d131eec1844dfd848a198c2dd4d959a960232492c88f02e924464678ede921f01a40318edf08763b92481c015000e37f2456c52d115923fe01b807107e21fac3a148fd8cc64a72471c06911c610f42248f7691c701a40318e8b08663a22467c43d089242ca37ac6d7069a1bd2457c06900c63c0421e90ee915b41fc457806900ce018c00c80231e0241ec877843d115a09f414290cb20a2))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc26e8c6530cba196c6754dcf81da16226dbc61f1b6d37066638671199529c636c859f0c0121b630a862b14e1143e287886c99870ab48b9484b8a1e212c781450f887a143a537cdb7198618ac5374db78c5a18a4555434780620d1a42ac65b0b76215434c4dad821a063a6ccc0e31bd535b615685c104a708841294d6783ca39aa6a9c0d509721daa5f3c6c107ba26162d3802c89030f44249848092bb17a49894939844e0a5a1a3c0cf068d13a6814828109d124d602184470b620fc22b5c4c90ad52496492893512ee08fc4c24935846e08ec4cd492592b625b4122895c921f1abc35a86bb120308ac13948f98562014405048ef87de394427144d785ea44aa1d2c5db262d06c626b83a5036210f4032806308723a72458c19d1ad922be0d780a2912300e46d6488b84324c8a1d2c3a509af149c26b48898e721b923edc31122b11d560ce80d11c090e960d8843d0749161628587db05810e961d281b1076f141c49343a5876e0444032806302ca0e940d883b700c610cc25a8ef3111216143aa888b01e6018c02c812b0e5e1dc404080850006475473c8eff0946359a3aac06301c21d52445c0c7018a07542b788ae8b0b018c0d883a5076e03cc25a858500ce3b1c0628311062e0e5c775488980ce018c76382c50eab44f4769458580ce018c763805907760ebc7698eeb058a038418b81d30e5e0d2c44543a583620edc03280630032008c1d28e9901e610cc25a890f1dba16140ea850b11123b2c3aa8039007e39d49a18eb48eab018c1d283b700ca3a640799357036212d42c281d50a16222476587550ee24754448806300ca3a6407980671d82031405f81190322149c10a83b1067e3b6c18b88ec9113018c0328e9900ce3b0416280e11249161644883a500c616149ab475591220e9403181b126ae0edc0328e9901e60b042c2cee30b02135e270893a874b10f40d8438580ca05a2160c1d5057f142c09641b180d20b041c288cf058201a41c281b108a6430a0d8c069070a0b0403390650032008c06d81b10e824b9c8db904083630e1416083b700ca01a47d780f308620afc26b80db074a160486081d5096e22c41bb858503de018c3ea80bf003248740b8812b06221d54842921107620d5447c871903620dbc1b68fe1014247a40cc8f428eab01a4033906500b20a041628888874b0b041c28069076e01947d780db00ce419402c83a52182075425b88ef210a354c162875511121d02477c38505820edc03280691f5e03cc15f80db074a43040ea84b7116202fc6db48b180ca01a47d7806720ca016419f90ab05960c5c445872e874b0e1403482bf00ca3ebc26b860d0a26019c8328553115a138449c88b1074a0ddc18b833f11dd0e96034908503de42ac1d88901074a352437248b1858201a41c284e100ce22c483244d7876e01941c28063022205a21c2c2bf058201a41c28d991dfa366421884d7076e0b0401980691b8203cc5f38dcf1d1e0a0416287550e821d0c90391d5264a24d410c82670b9a359c205863c9acf02fc00c8d670145373e034850e97cf01a428780d9006610c40348e8f05021d543a08743243a49843cb9325126a2f9c2288f4c97cf0864012801917ce0a8424882490b52104a5f3c0690046023404781991d0e0a7c5f391511fa53706034806508a23ef26ccc15f057d35b6150808a9acb07540954be780d201947ca904901e6376a26bc2bf058201a40af84d6923f0b7c1d348f9817e009400c82ef0cd619a420944d788a21124873438587764cd2174c1d3268d06de0db8718857f0b041db806911f2402448f900105d24d6415f8d6c85d301a40328f8d01e6019c7fe80331e56033c17483850ea2022c14f84d71fea1d9c973438585d201a40328f8d01e600cc5f342e980d23cac06780651f1a03cc0338ffd018a02fc01081911e4e061c1aa8d652022074c16583171bb61e643bb827d09a63fd41c2839b055a0ba26b2c0212461247e1db806900ca23e47c680f300ce3ff416080210eaa1d0490e8ddb2022247c0c88d6524623c9a6b2c3b7058223e4034891f032201947c680f300ce3ff43aa8741243a376c808874924460b1414080d9017e0064050829f05ca0e6c03380691ffa359415a8ff49acb03146e88dce923f01a40328f8d01e6019c6b28ffc91f30edc160803300d2019c03288f9123e366405b81c703923ebc7cd8fa508a2114c270875505023ef47df87410e861bc490391d50232004407b82650e7a149c49c4d9985820edc06b803300d2019c03284e103ea1e4493f87691b321d546ba8f9a9b3301a40328fa51aeb03cc08c4d5380d2019c9959064923f224421883b7058223e42298451123e03cc99c8d52923f01a403187d500ca3ef448f8fbe9aa7035c01981c71aa5247e3788e8c91f30edc0c882c10892247c47c4d6d80d2018c3ea8dc0923f0314010818891f3064c0c880d700d2018c3ea80bf00ce019402c80191e4e3f6c7f08f891fd6028c0e384a3094a3fb46e0808509663f743aa82c52381225e293858e91230edc088806500c6058a274c27d2069135e00c8d6c858301a403183b71dbe13a41608ead09ae15c4031806900ca3a6c0e380f3025a48a43c880c50042037c0fa81910326062475344d780c601a40328e9b076e3b7c27482c11d5a071c079812d24521e4406f84e103ea06440ce8e7701be) (q (ReplayFast.packedGroup 6 0x502aa1ec7ab220950ee11f8a20a8731c04692543783de06eaa1ac535228d50ce11b9390a8631b349c3542f90321f7c1d3542d8c1a171aa15c65f1679501649c9404a8531c7471651ff880a47faa13c54d0a96277aa12c65f167d508e1ec848ca843197432f8b0ca83f1b34609541d8a2e343aa0dc6cb270d506663f8b231a3a2ff416f82451219446688c869b0d464a42a0ad12910d21a9c7444fe1965a34ac122861d0cbe3f84088941907d25052a0cc2450c3a197c9068dfd282f1a7c88054158a02144c68293410d961a9c894541390961b92a08c54b0a8a3372a07c3770e7150362a6854513e1502e0908500a8132cfc3318d3e995b145c28d8caca80f139c29e5405869e3d0a68cc245047e286a66fccdf0a8e15146734cdf9a32152c66f52bba2f64aeaa01c12109fd50062518500a7ff1b642d386c093fb091411f8a2293e727cc68c854913f927ce2a2854d13e54ff65c2854717394fb635d86b127d94fee5d1854517554fe69fc89990a922e729fcc5450a9a265a88cc6c322314fd69fa85450a9633825fccc010a8a2fe29fbc6c31c394fd667485471a354fce3658cfea7e315144b44cab8a3632aa9f7c6c90d9634324e0c9bf0a8a27029f6c26f0c1538ae3618e2a9a9307c46a453eba24e1b7a9f4c11124f94f9e2a589f8a2334e1c408869f22314f963648cf2a7c7146468053e1846e2a729efd39d1bb94f7628c8b92a7b708ec51a53a98caa4ea27b9c3e91ee54f6629584fa9117037444553d3a7a6152c2a689daa7af152c2a689baa7ab153c4b553d399c6153c4fb4be78db22f9a9e8c65719a54f369e68ce9279f153c4ff53cd8a9615344f053cb9a5e4f262a58ceea78f4f1c5c2854f13314f1e2a5854d13254f1602b805309fd39763638e5ca7871c1417e86d70d8149969328296a7830d2c7a147398e721b82905c65524164ae29cbc2d1272d4efe3318818a77b08fc4864a17848a08fc50b5107a20e1b7a9ddd15325714ee610481c0a4cb168c93253b18f824ec29dbc8350fc14ed632c88629c9f0bd442f8e4ea76708ec89453b18d3e0c229d7c02b052d4eb60cc84a0a75709149c153a98cb22bb29d3c6c7254d4e9617e838b0dae0d3449c8340a74708fc51253a19062219a308c5930d9218429cfc2f50da21cca9ced283061d4e6e17e93998db20d127cfcf9f221d4bce38292f2a72f07bc1d35395809e02a29c9c24527230bd418443e787ca0f9a490c9210e152c2e32a8b0aa71f196432b8abe9cbb3974385538d86d60bf41c5836899d733ac3318661161933ae59a866519d52c2e32c865716154e2e0f88886861b4a0c18653898cae19546714ced8cae1954676519da33a1b7a9c3c6c71c394e1638282fd23494e0e37f85950caa4e068a985b49f3f0bd47cf510790d22084883537f8daa182a9bec0c3091d4dee95b830b05ea2f0a9bcc51719f94dde3668bf4a6eb03241cb4cc98c3a187c6645373909220d495c53718d861b145d8536f8a361464682536d83622452489c1b112254dae9a685caa6d314ac8cd4ff58d963fd23d9c0c90f654d9e08892b6a6cb05bc712532b8cb64caa9b1c11106154d8638d8718a607196c68446e3a6061b8a9afc6cb1a15386632a8e18a6b707fc06552578e061b1c92b5359a59e150a9abc22f044217129a5c403253d4d161a1934383c204140c453419f3e1b92971c2e325c54cf630e8698a67321a4370533586ee462a995c61d20214c9640c881110d245ec9a086e09cab1a9472a53238b26183c32d925c9cfb18c473e5317a2f60c3a989c7b90611212e30488688a1f143c42552e3a4fa453e8a783a6890b18942424d49874e35243705225a44a3b8296fc65519094b5e187917b10454ace00f82549c0b38140b54d5b8c3a44a21d1cd5b07454a8620b85dca4cb08842e452418dbe48e63658b9aa423182c301863522bd47fe2708ccaa37f14bc2c351b7880617228b0c057095d4536920910e9c9339248875121849a172288cd17b0615412602e91609cab1bfc72a50298cb61c2a468c1b111a1406e43486de8f131e241874e318e0638c280bc65b1a7940464a786e4a0031b345a94ffd8dfe2ee27fac5171c393fb632d8653175d3fae307933c9ad3036c6b44de381a2378a458c0dd1161224606888908baf036c2eb4fe18cb64aca7eec05f20353f6e06b81f49e57196c795435f81ea0d7a743c03b1d0d05fe0e8817e9d5b130c91c4d9b81aa366a6fcc0391bf136fe06a8dbe90ef018443b4875806221d2114c2291d5935b602b8d6c890312cc240456b83ca15aa7bcc1e5031123e607388f88b0700e42c14ddd8caa47fa6eac3512541102632984089ba7183c88c4dc983d60e5a3b0c05d0ec121960758864909f033c4274143828645322adc083010a37548b78dd3242637242ad8ddd0d6a1ab47bc4fd38e0a0634014818b0192123c0f180bc9f9b07946d6490f8bca243a7dfc04525ad3ef60f291109f2b176c3984f89810638927bfc7130f413de62ed860b12993dde2668e089ee7044427f4f6f8d8e1c0c4144f69848a0aa27b3c111061d0a9e89082a69e870bf41a04f2b847e4992793c7131dff13e435886f69dfb1ac43794d819b02000c0078dec9d5b0c9413a4e99843e09d2481c90304d13a3e05d84209d1b03643984e758d7e0d12728d1db00e138166d7816c9bd7132c34347319206) (ReplayFast.packedGroup 6 0x251469a4d61848a4f6a675c9391e852cfe17a9330928b2cfc9d285950dfe0a9c3628d1b128a2cc259fc2a7167e50141bb8c8916622eac16f8595073e1f7c41c8f2b15492cfe5988d1b0b2a1bfc3628945980a341c5d5824505ea139c3698d612721220653d8547152516e641a8dd288ff091423f42a78b720a9a41dc2f50da6207a2dccdd50d62506223fd3a315990a9e8c382a708fe34846778d3f1a162ecc27385550d8e44c223fd187054e2c2c71a847f0b721b1441d8b11167e33ac58f483b8a8a1b1438587af09ba2e3c12291048b73461c1538b0b06de4fd4593883b02de51dca1f447f8d8a31bc63c8c8319d63252153d18728120a9a1b4c8190fbe247a153c369230e38d4153816f1a1634846078545104e218c3638bb286d31b14153816f1c6a11fc2dc8b1f06d22c9a2dcc83b0a8a4fec6928245287e16541f494af0b7120ee3628e35102221e48bd918310762e8c6078b9a90771b1412293911076303c6878bf527561b5c1a7860d0c3e1be429a8cae90771b146928bff27561b5c1a7860d0c3e1be429a8cb488ff320c63c83698a8a52b2153d18728120da48c3836f092238d46478bb31a7e2ce44a28d0b1a421b1c16f855509ce151443c9183107614f423f82a7181a50141bb8121286e0e8a153c6c710321f7c408917b05be4e448fb83a704860dfc44082a686d3461ca5e86c506de461ca62918d06ee0da4a5dc6bf283304849efc52d09f54636362836f1c6a4f7c36b834f024250fc29681bf07d21be4043860d297646329efce35298e530c17a94c90fbe0e840f781bb02224f7ca0c54c98d8a1eec40c83090a8a091459354c38d8a2ffc56f854505be091441483a30eb207bc155808703794f7e9ef824515be2c9c17a94c2a7bf4f7c1f4943ea98f1b1471a8bd1190631e464a82f50da6151427385952255531671a836f16e22b349fd8121037e021c1535419a832530e2a288608c971654325518d944a2c9c8c68af2a98308fca5c523d8e0a48f414b54098ca65022a5fc237154d52f632a9408a7771bfc9dd54bb848a37f415487af107d0a9e16f82a6a9734e44941926ea96f1c0437f8b22a96b187c17a94b3848a4406880926ea9631c0437f8d1ca95f20d4a1e54ada25a303a2efc59b0da219c413085dea8831004a2c43e789960f9c2474d5980d23562953c245254d33ae273944096172c2c67554aba30620daa54c3e3085d4e0e3629382a76b1bfc9da54a78e761f8aa52c62b147d528e23a84a694bb0b7c16e8a5ca9431324245549fa3aa1fcaa4ec2df10ad526e8c1853ea9331c0437f8cdca92f01440df5495846e2a6a1fcc3f90b85524e1a786f8a923054c37b548f88fa1022a46c39706d1214616f8698906320c44284a5f94be2bac1718a1a94bf0b7c16e8a5ea9171bfc6a35489899212229c7c2f510c139562cf85c6971711f42b98e550a792b269c78b8b1591521e0dd81bf01ca0292a1cc7010dfe345a8d0c59f234138d637f94389c3b38d43e083090d461a7c70e5485a90a195c32c8b08a90b33943328b2ca9071a8c1844e1f9c3e1b82207c6670136103c257548185ba0a92a3fc2f50d9a0c72a3ed01d0aee43f2a23c6cd0d9230428c3d187288e1014205947b975651e626e84e116e551de0909189a31249140df4b7d96fa146c28a8b9896fb2df45bac51716e951d608e84fea8e7166c338864aa8e31b347155447a87e511aa37c4f90e263982a36cba30aaa2e6aa23c121288d51ae5ce8b8522362e9aa23d44728b2140428991871756519c5dd8ffd28421b0c40c8869248228b6314862b145951a63619010a88f511c390866706de048410484ff03821aec9858276971719945c554678a9615145c1501586060da2809c5730afa4052182d0130aee438a181c303060a00b2a32c2070382038c0b2546385964722a30d1d5260d21863638860a8b704841b781bf052e462400e80a4a88315548984c7f8e021bfc63f4bfd8e021bfc5fe4e3590e638d2a12c54b0a8a2f825f7c6cb0d9a2fba9d7c8792306446a932c52d06a21bea8c3d18723ff194ca125187a75e47fc205840527ea461c67084d91969461e36391872882101420592650aaa139c28a9131194d51062028ccb0a2a343a8c3c6c7230e499626e840b19ad47fe8ff944127ea4994a1f8d26a4cb516c1b79264a30f1c0443c918306de461a932c6c728c2479e38088792306461e2aa8c0f23ce05bc8c351ffa3fe499420593f50d8e1bfc408886b080a517c20584dd194e18a4372545f8a2e146c6575265a3fe49949fa945b28be518626e8cd6a8bf1bfca0d51ffa3fe499426e8cf6a45f0174917542b8ca650aaa2ec6310df150863299420a8b7144ca055459824214ac28053b982424ee2a2bc5130a014d8e27286a926c54ebe9d794558816514e202942d99d2136c65f53af9a6a2cc432c86ff1a364ebc363942d1a6e45e49fa8ce9105211f442284091a62167c31891730b8d50b669a8b310cb21bfc68d86c724ca4fd4674882908fa21142048d310b3e2cc469a86ff0d8e1964408886b1a0e1b2c8b9942d0dc1514635884f30de54f061c593c0a89f08dc184544d89ca13e2a25c6070c065126267915ea2fb07ac8be534b8cce4d2aa23c66725e54d8e9b184fea88b2fdc2a38be2a887089412753afa8824ebc2465441881649963339264a80b1b5ca02543f8a5a))) (q (ReplayFast.packedGroup 6 0x1c2a02c66505554cce5278a5706f2299a664ccc91d6a4ccc81253b7846e0a3a9dac23718314ece08486c0a75f0d049bfc2ff26fd2436033890ca74707a40b5533196622c9c2aa8b1e99934cc4664537f860200b2777d0971dde0a0483948ab836222aa7bdc05f1ef54d6e834904304fa3b82998c28704f63b02967c93b12621554493526f9dca4234140906ca4834434016811d09f507fe0e081bf03fe063a7b4c09f095538c635f83409b031b1c7184d5b84161622664d05326663b2a649c0611b0131b6103935a976f07741ca420d841a414c1428eca96870bdc17a8bc0921b01940628395067d1f1e3658cd68c474fbc370422f86f22432106c283051a3b020c1c2611685025604a851318da025428982a7036a083495380950a26188c10682a7036a08bc6498cc9176e048428083e9167a09140c1943c841b025428982a7036a50241068d5b0f8d083604a85130c4608345a0822f854e0bf438d822e9ab7490430e85951ab5083696782a7012a144c0da94090c460b7c1068bbb048a333430f8f68841b502417e80950a260a9c38d820d0dae5014379824506ee18341cf93b724dd4b3e04a82a70a26325c38d8c809ab709146ad869f22014ad616f83a722ff07bc2c74623812a144c153917f036a188c3e3c7c71605188e04a851322fe502415381b50c464a9e66585191a1d188e37f82a70a2606d492082450c4618747b48bd0a4832dfc28c8b9aa2ff502404a924122fd3fd62728ff4a2ff351c28982a7036a45fc5dd5241812a144c153836f0e0a4d8459fc20b2259224e44983088c470bd436685950d8a0914a598b3f0c4632bc2738cb4812b0a9c04a852718d945fe6668b41296a3052636c2a7164b1c7c8bf47858b2a4ad204acb25012a4a9c3c29409024214041f486e510d220e495c85bb1bfa50ea592c61d01291e169539409012a2ee430e85950242140492083e90f0906d6200919b0a0213bc5928713095e129c0da8c6c9bbb0fa4a054c6da2961622592c58f0b0e06d48a584a884030a841a340958402351c04a82012916502495386c5177627f4090850107d2377441e883510522c942a38b0f287a31b2336c6b109f1060e41a8dfc812b19b41b78201254e0a9c0909441041613ec28081bb038210340c18095052e16242b791a309a24fb431c807f0a1e3332896c7130b1d19b6953820106a619b4896856f0186134417792c1a1121a44867466d854e19b42c4523d89de46fe1fd84f88cdb082c1534201a9760a9c38d92a7040208be2c782a706de1c149b0866d280a0e3c38d86d70dee0ca48df856f09a248f438d86bb045e4b048d1937ea37f161c153420d854e1c6ca02858f054e0dbc38293610cda0e3c38d86d70dee0ca491e871b0d7608bc96088d1041a161c26884cd26fd08be38d8401237e14048d1815108d90806153871b06de1c149b092a70cda08042c381830ade1344266858f035a24e414b84fb0a0208bc200945126fe18f2898d13122354a9e29382a6a3cf11d4327517d81820e5a100c2a706de52348be82010b193206105858e964b3204a1e8b24a33f1b2c39c51878ce24a82896c36f030645f27b4d4af24dd32de36a871b0a5e467a5d7c71b0a5e163a242cd010a322eba153c485230e0a9c6974bafa88232da153c485054e461c7b48d3d225a2ebc2a28d1ca25b145c6844bafa30e12147b48d09230e0a9c2428f691a7a1b2c5d794b128124e1a7b4c485230e3da42a28d209ed312148c38f690cb22ce27b4cf690dfe12148c38fe11a152e9e17a8ba728613fd608884fa9fc31b0c7fa4f69a30e12141538d409a67144c71f4ba78a262e9c27d4b7d8d8a4a9a2a0c649259e1502582c54719c912165be8b05090a0a9c69991871fc1358637f8547275d2e9e0888860962b505c2da4a1b8d7613bca254485974e2df458286550b2a358458a86cb090a286a6b0cba70b2a19545be8b05048a4cc468349858b4a26125d3cb05054e34da5cec3e928992df65828ba71ac22df458286c50dfe19545c98b9d09ce14645bc944127fa516c0b7912d28d52e063668b809ac32c145d38b7d160a2b145c986cb1ac12e2e1fd84fe96fb2c141538ba8960b2c147b4941d17152c1632a8f691716146c28b851316fa526c2a287010d8a479c380836f15ee5164090944128ee13ec582816f09ca4eba8f3c6550a261b14122881122f620d41878ddd172f044493d4b8b97162df4a4d8f69230e15143808b9716365024a0d4b978d8a198c9d14b8b96fa526c7b486550a8a1c045cb865517152e5ea0d8b1e97171b149d14b818b2a19549d94b7d9ed2479c28b8ac1172e3da48f3949b054e195428b85450d8a2df4a2093b51702209c5c551e79772526c1b786550a8a1b148f38b9a911f223c2da549b9ed2461ca048ba3286f349467f85950d96121454d53fb85be15ec1d34f69854e4fec5dd85450e024eac7b4816f054e151438093ab0d8a21e48c18c0f1a2149ee1f485009ed31b141b78b410e161ebc7b4808724f54fee1538d26a3ef19548fb53b38c4a4eca9edc60d0c054eae331865516794e9697584e2a747091470e488f907a223a9b9d3730c95449e89386e49ac3195451a8d610c4a47da727c6cd1c9d4cc630e86cb22514cae362932aa3ef1b7c893d12724dd46363698d06a26352ac6ee4945a9361ee2153c945054e461c6974945854e) (q (ReplayFast.packedGroup 6 0x86413e8268aaa31b349279390a7c328d45d2823b1589346668c93e11651483632d920caa9f1a9c184554da3f2205aaa5c65b162936a66d488acaa83198caa05549858a099aaa3d1f90fd155160e994aaaa87036c6f653bb8cb6197466953598caa4eea446c0e308e11a96020888c8c9b1b641a445418a8211f432686a526b1150632b847d0a8e150270fc59b0ce2185470f43e587ca123aaa0c2451629361600e8d84aa7f0134054553d847e2c52a9dc59f2a73199c20585c2a30f19a42e2502d881613e2764c4d124552f9e9bf8be68c2f185c8c34ebda05a3b2475e502da05a0a0413e903ca05b40b4143905c902b03cc0e38814a8cf0114a33553780aa13e2931c4e724c5165e366926681a70a84069801500121e6c930879701163a1c124854f0cb6165c1f5925caa63199c2e5426b859609aa718c6b11c613e562618f94a563033c03946d18392037c3b1431d8da2098418e4d39a2120de49584ab1aa6234e4555860f156154d65558a39048a288aa99c23704762ec2a98c62b0c3a1854553552faa5e2d4411b8ad6aa5f08fc11d8ab8a8870124a214d398c42186469c478f81a206742c1878f03f954b61468076aa5700d403847b58f261ed26ffc0fb025908961128dfeaa53096c065552786e606f2a92d23f053553ee0e394faaa47089c2f58272aa4303c40c451eb858e47aaa8fc1c91f0d54767e98772aa370b2c33d55198a0e1472a8bc3d509761072a8ac03100e12bf632f865b15f9544e38f852702da162c0b284fb069654460f492d8aa1f006ca87435b85f60d6aa87c02908251e560e38795025554361868dfcaa17419418b90aa8eaf1fbc3ab55078092095412794e18cd2170a809c71b0b1d364e06f8d92860b404c1825415934e25ac13089f8a58f167c9635335844e09c2971c4c707be10ba967ce15083a4a7e0078015070d4a4624f82aaa3cb4b54342490f921e48ec2e44db3887236ca8a2c3d929110c8602e805f06412c568a2869d16294516a0a86e09cb7155472d4e4f8d8e393a87cd10d09f1080e101838d078143061218c18a0230d2c10483c09f87152440c47cf8d86153c808452f8e3614bc379453f8f9e14fa746c2c51d1933d6329865d150133b66768d3d0cc233d20c3c1d9030d3e7602d91e49f1b17c46e34f51806603d40c980d702fa5384038493b892624d2114c229085e52a4015833104e924c60ea850529552456260931a91bf12d4283931a915b12ec1ea841a913b04147bc43b5839a04b21d5c3b507561c62099c1d5026522361e7843507dd1446a8387de89d7036403940c7880a19a494f4025804a06c42958914804b0094032806302ca07bc0638957259e22b2063c9271276145c446887110664b3c72d8930804b009446f80c7124e13ac088893b00ce0194090889d0a22255c3659291111a0bcc17a887311ea1f941a58349266a2412288c93b1baa0d3c48288f5117e07c497144eb927601a4032851712ae22b40a985050a0615d47c640c7924e009449d806500c6031c28b89571baa04848a2816a818f249c06380c50ada13ac03480651f66432c28390c089d701a403290bf0a163ec202cc0f309d61442012cf9d259e031c062856d0d6202fc034806700ca018c02c8025004200649b684310a56466c83d8fc31e0243bc71f84890146062487c8f511fde02141ea84bb0062033c0e680710e8247e490e867b083a098c60d490b8362242a7cecf9d1276145c49355078f96541a607c173181d4f6609093d8aa134fa427e550785ee0d6aa82c5cd1bdd53ee06b81f3250201c27cec06900ce01940d88957115a1b5c36a88f5122a14a44939505129622fc13094fb1f39541603480670a1614144a588bf04c241daa81c06700ca1af43578344aa031c0c17b8732a9ff1eec38182f726c61ccaa7ecec10bb63b7aa7dc5031f350c7617d83790639536e034806700ca1b64a6d86bd069153e633488e30b9153de202929ea9eb48fc98f54f38bfa09ca458c0391161175e25a85d6895b027c256464b8caa192a932c71d24c94ae632a92b884ef199c13b4e8781a63a1a6fcc0d11bf1535633494d4a6e31b1c9b851e38e0a478a88ac6d72229135e36384d6a5970b3c965472f80ba1cba8c8c1c523214a2638f9288a6a301749a854f1838e52aa6f6c449006e01c242ec5d7087a456c42e8013000a37b28a7d14f256d4efe36293bea9df151c40854ed8a46162a2bfc1f10a9a15faa75c6530cba33d2a74cd0f1a6a155469254e7826a0d12a72c6b10d66043aa33c0e301494ff6a3393fca9c716841ff85c2a9c348143a145fb8bf61b02a6fc373041e0702a6ec1eb0729536e36c8606a83b0c0ca0e54d98cae535e2a58fe0a83b4434a0e802ca9ab168c12585c4a6af4d5c14e54d383b2063aa1dd43b192d5346064848b0179533e0168185202953360ee948ca99701fc0b254c98e021c0c61f54c787fe13bc27f54c5a98a30ec2a38c2aa98b15142a58c28a9871c540e054bd86f22d4a978c71925e206f26cdc03d1b3552ee0f1818e9c23009c70854b587b200b2a57c48d0b420f642e454ad801619eaa55c0f30259478e0158027031e478c064848f0179526e1f28488a8d7149c280545b8d761722a26cee121120a04834543d8a1641e2a1dcc5106f23052a0ed241023a0dbca0dc185021e05240dd54178db24dfc360540b8066) (ReplayFast.packedGroup 6 0x2420f443f84e617ac79094f31e3209c418885cd03863c7421f81371e0e141c0988779262a12d4210482d885e3c622b0c503122a158441687f68bef4b2c788447b8a161082114c5ff015a3c8473680d71e2a03246bd8f1308f63c8c1f28f190be208a21f2c1c3059e130c1f2850b1e3e079478491d3089b020c39743e5a6a24124007842306371734925422b815a3c8473680d7043e4c4491d8f190b9a17ac79184c31bde46e478b40ad815a4a5479140adabc639b406b822b1e12079478f84c5015a3c540e180c500b635ec1f2828b1e1a3c4c10f91b1063648ec1888331064a3c642fb86c1021a46d478b844d249252b43a043e587ca17fe188933487cb3c5406b81c3245a134c965431b81ae070c06084430a16130464982c71e220ab4176422b815a070c736808304563c642e784c308860c6cafb828b043e3c32115c083015a03247368d7b2bf200ac10f8f0d085e0a2c2ff887d045612fc1f28f1aabf302b473684b92bef03ec04181c30e5502b673680ad059e0b2478a8f11044e079c0f18f071e120e3c78680350516220cafac31104e10e3e8d8838f243557ce06d8f9cabe3566473655ef8bfa55faaf6c1e7027557ae39a93349207110c14285d3120557a6283812b1e3a071c0af8f0a8e6b03ac39a8f1284bb03b412e55e7a21a1b02af2c4b307a2120aaf1c68f1e2157860e9805d062e362c9289277250e00441364d8b801600346c553b3867204ec08393b2abbf1a3479051d9a3b201caaeecdab1e45576e1d68dc8ab7b142cade55d9a3f2569447282791e3217342f5842108863c82aebcf13242a3c32aeac0eb1e221184aca55d388c217c48b58428aba3018c07580caab9b0c4403580cd02da0cbc1a5832b1e1e3c5416591c91e1a565e15682ea84d70724163867a80f701ec193826b275f051c7894333896a12cc25b84b91e323c6c78f8f2325c63b24acb8f10864f053c789407b8296019425a84b309723c6478d8f2307be4b8c41795cd0db217f403d93ae84d712c46bd8e6d02da0cbc19983271e1e09ac1428f21096a12e478c8f230bd252a2135ce6d062202bc2588f1d1af605b4199832706563c5425a84511e3201dca5487410b9a481c13555cd896212d425b84b91e323c7c79183df22be01f46da55af84fa3c4c1978f0ea36b0f748da51fbab96037c03084b3010a018c8fd8f112a46573492881c903963c5478f86911e46379c6da51fb81be0f54259806301d637848fd95af1e3e57440e481c7038a3c547838f09029a3c746da8db31e46202c926841d0bb6459c19c8f0eaba337848fd80eb2b36037c259857d1b6620343c991d1a3a207eaad7cde123f6037c259857709c6202c92695aeab9f1a1479155cdab9a071c2f38f06ab9b548c03080850966037c33d880707aa493420e85cd2b32037c2598f1d1b6647ec34884672aea4c147915523858a0b2478795231e4556b616284b500c2038426884cb1e3e3c6c04295ad1e16072c928924d2b5e572e21c959aab5f22b428585031e0e053478e55ad810a12d403095b12b5e493492881d52b59572620e85d31e41571ead88f1101c20a1c01a80730e8247e4ae18f2309a2132c78f8f1b115a142c2818f072b8b052478e55c38d223c42ae0c0e91cda56c4143803500e956fe1d68f12ab7b04ec78355bb89723c8aadcd15f018601faadbc6911e4556be45695ad0a0e56baadac6971e2156ce0ad8f12ab6310f421c8e6d2b5f057478e55ad828a3c1aad5c32f1e2556a626483e4ab4f4cd4ad2c3291e25568e60d8f08ab43116caba559f862256768ac8f08ab373c74accc1611e253e5607082cd050210f47ca43bf800600341df55978bd2565634b8f208f331e6478355939e26052c0a78e6d08823c72ac8c1471e1607148b38f088bcf052c78945e18bce17829a6c6330cd24d32ac7c45912b9024e1ba8093038139ae27d8e3f1cd55636219843d1de5562e2be85731ff156262be8ff0989b324462683791821561e6068c8f06f2312a572caf315be0de4572558581ae07caac1c49d09263c6aac0c1c70a0e04c2929c0cf24a5375e0e6915b0f021e4c0968dd702f955fe267842eaafb05d49a88eb58026106a13fc27f208e41b413e8ee484ff55f4142827f1d6955f6812828b1d8155b61028588a4df08142c55185841a49ba75ecb4f15aa09146004eb19d7a4614ab68eb11d7a4614ab68eb2aaf730e45fa837918f155e65158a1714c1461675e8289051609fc75f4eb185063ac20bdc0fb0ea21d343a9922902e21e4c60d918502f555de0759575809601fa6b0c6571ac146068879181221139862028e61251555ce2918e56aae3148c27d556f8d661af4300538b8a9a4e2aab6c285051a0a2c811556b8cd2458aab4d1b1266d559e78685b11e2d21de0ca81f48f6321dc3d8817eaacb14a47344307805600a418355638cce170a471c40b11c609daab0c6ff0cae153c40c54c18caa53029f5d3eb257154f63848c3b8c4a54f24dac9b5187615344d949b58a9215144da555f93ea153468d49c1938215342a48c7aaabb08240909142a8231c1461e4d178a96153c4da4b05a8222c1468b51218cd21044890555b8b46092c13b540da81a27ec2a48d16aab31bfc32993f6aaaf0be4089830aaaab153440c533d8cb64cf2744c149068516de74486a70b6d554e079812e8437086410d830884d3)))) (q (q (ReplayFast.packedGroup 6 0x306c142915b1e421d1cac783379bda3c5a0e1c13909663c6c10e8f1903863c74144c45f105d070e0568f0f027212dc78f81eb1e2a07a4783831703be3c2c0f291d304c615f421487948273070c1448f0b02723c540f381e303d63c1c8e98f1f0aee0cdc78e8505071e04b219bc3372be104e61318139066e39b41da82891e1602b4787805f03860b2c3af879307763c1c0f48f1f0aee07ec214c0c107360e741788f10877702b4787805f04c60ed40e182cb24a24a1c18b826d00221cba1dac263043a3c640568f0f0192021404180b31e363c241ef81e103c607947838f151e3e5784282915f08be3c7219bc263015a3c3c19b80830006002c78481e103c63c1c78a8e511bb50cde1448f0b04c604e40568f0f038635dc6bc83371e420a141f28e4b1e3e0b2c16285771e2a079c0f18f071e12474c03b87470f26375c0fd81970d2644da19bc2891e16098c10e8f19015a3c3c06483371e4617a46e38f17076a0b2c78a81eb1bd63c7c6f695830aee368a1dac0c9043a3c6419b8f230bd2371c78b8263015a3c3c02f81c324a249fc6f6433784c6087478c80ad1e1e017c0e180c9059a494493f8ded1e2e0a2e1eb8d8e8513098c0568f0f0386076c0ec81dd089a3c1a131c0db01be0a2a09cc5cd043a3c6409c8e6d2b663c2c131846108b6117c7908f171e3a15f4144821d1e324b8c0568f0f00be070c78d958307a2138c40588070fda19ec49d82c51e1a330c7884263843a3c64064842c8273173410e8f19019204e419b842907ae115478b4139815a3c3c165826304be3c542218138866f173410e8f19015a3c3c06483371e3a115478b8dc71e420a141da8003077511560568f0f00be070c01b8ded07761d04130921d0cf6020c0058f09025607847834337843a3c640568f0f0386117422b8f211e2e0a1401b8f9d0513021419b421d815a3c3c02f81c3019212d410e8f0703ce07840f481db1e2a3c2478f8f0b0596020c06f9251249a1154736843d051211ec2818f1d0bde3c8c33e8731083a0a141e78f2108c63c5a2f7c4551cda10f40568f0f00be087478381db1e16037c25a81e11e12020c0e181e71e2a0b2c928927f249a176c0388009083911ee0568f0f043a3c1c0f38f150596070c0f08f090106076c78580df00be1154736843d096a4944926847b0bee176c2f78f228bef1cc420e827d050a0f3c7868f131e42362478b45ef819219f2144c0ad1e1e087478381e71e2a0b2c0e181e11e12020c0ed8f0b01be017c22a8e6d087a12d4928924d01920a2222ac21d1e0e11540a6847a89a710cc6d8447b843a3c1c0ed8f0b03d23c7c2bb8f1d0b1210e42818ca888ab12d410e8f0703c23c2404181c3015a3c3c02f81db1e16037c0f38f150596494492681e91e3e032421884551e3a140c144c4211d5a1734ae7421d896a02b478781c3043a3c2c06f82890a163c7c0f581e5089b3c5478491d305960c5c2264455886211a42328f211abe3c5a144c21d1e1612d406f885d1cda0a24acd421d896a02b478795b303b2077c0ee8e6d1e123c7c78a80db0a160872144c4b5015a3c3c28382891e1656cc0ec81dd1cda3c2478a80db04390a2628384390afa0a241c7c779103a1472144c0ad1e1e5604144838e8887476c03b443f9c123c5a1dac0ad1e1e0a141f28f1f08aa01dc3a0927f243a3f7478a81e703c63c1c784850523a60ed21ddc0ad1e1e017c0e1921901063c240f081e30775107e91f829c87cb02b478781c303d207ac78393471e290eee3cc8f14871f0c5c78a4337a5c63c6a15fc0dd01b20a2e78595b31cd90a260e181e703c607ac78391d3057e3c7a09cc1e703c6568c78340ada66a56ac09c80ac8457569478a40ad9e0e39b411580ac8273566409c40ad9e16077478a81df1e3e076478480ad044e09c420f83111e46306c26282cf0eee57dc26980d90bed08ae056822b1e46089c20f422b9cda035c0e184b90bfe0a240018005006a1cbc78682c904560e3c7884289815a17fc06b81c3051201bc00592468513016c05681c301ae17fc44192191e120b3c0f18f1482734cd4ad980ad1af6059c19283310272089c1f1841f2ba63c8c79087352bc504e6ad981671e3a3c1c78580ad1e32141c09c8f1f0aea55b45444139a66a0ca40f28227263d02b609c8f070bce02b209cd335027202b2114c779262a108209cc1390b9a08a42f585f11e463c640608ddf1e2e0c44ad98f0b09860f3c06f843307ca107478a87f703c607ac8ad91d302663c7a114cf210e6a56d209cc0c1247609cc13c8f0d003a00ac188807f02723c841448f130e8a3c4209cd5b31e1611a46ef95d31e3a3c5c78c958122ba237a056d24b015a3c8473685cd0bd617c42f78f231e32130c1148f0703b63c2c06b8def1e2e4cd40628d7b04de56bc19b8139236a3c32114c0ad1e4217ac79185f11e32130c73683bb05163c7c0f581df04510eee73680c104e2087c78682871e220bc47368f13050e3c441dd83ad045308a4785428b9e32142c79185cd03860c440988779262a11ec211806d001e004c39782cf2b4e3c52056ce6d01820a2c1468f0d1e263c448d8832f06523c1c056913b1e15107e13985eb29e63c6421f8f2104e204dc783841f0a163c7c0f581df1e165664056441f84e204dc7838f21062209cc2e681c302621de48ad93150e8e5664736844300ea) (q (ReplayFast.packedGroup 6 0x4c541ea850b0d0e106a189c2632b8602d4783810f1e1e0c4c78983171e2a1dd4056847a8eeb08ac78c84c3016a3c1c0e68083016603c418882630e5d043e013810f04e51766ad28270866f0e6c6e4410f84c6043c79085eb1e460e64189c22b1e32130c05a8f070106073407880b30e5d043e1158f19096a02d4115816f0c1a043c1318f07039a020c78c805d016603c4056875f22b60e6409983131e3d043ea72956f0c021aec087422b866e0c4405a8f070eea3c3c18b8f151e2608ac0e381cd1e163c241d79158845702d478383370eea3c3c78983171e2a0c44056822b1e2211ee1d6839684571764736822b08f617340598029057e0a04adb84cf22be10c41df8e4a8eeb0e6419b45d98bb211ec01080ad084a575406545d98052006cadc44eb8186457a26ac2711e1d08ae1158e6d0962008405680cb2baa087425b8f1e845701ac2588337062202d47838021096e0ccc78f822b1e1e0c5c26a8f151e26576c07744d5804212fe05680ca88f700a421780b51e0e02cc07884b1099a131c78f8f1b03aa0214131817504c602d4783805d0962133478f81d50166131c78d80850cf61d04014850508563c7422b845f1e2e37b47364337866e133478f80b51e0e12c40ea826301e202cc2638f1b010a1cba19bc029066e457a226c071000e09b219bc4310bb2456c3a3844d1cda0cdc787847b1e220afc6f6952d1e2e3e34790422b897208ac791447b804e12fc26a4337889a39b42ec915b0e8e1ddc8e68431016613ac19b8f11015e1352226c5d90ef2203c21895b308b6117c7858f171e3a15f4226847b1e22135412095ba866f10c40598729050a3c8422c83368e531ca403944eb850213ac394c00704c9176605a8f070bb202e40e68f090216043426a8f11005235ec21785f32b6d176605a8f0701e204aa26ac0b51e0e02cc0788029004202b46bd80cb2ba203340768e6d1e16071c095872f22b6020c00187471e1201c4085810d0862114c43f8f20897f12e4a798f228733009cafa433d9e36173497140b5867a02d478d8029091d02d63ba8f190f023c8c25f8729004202b419e80cb019a176478a84d51e1e041478480b301e200a421785cd073202d23bac7811e46135478785db0ee91e0619e86828eeb1ca401080ad067a032c06684d51e1e041478480b309761dd40e28f0b2b6656c43988e6c8eeb564c967439980be020c0e887750ebe0c443c0839902ff0d540bf4729804202b419e80cb0bb23c543948f230d223c44789832b075a45f2394c4d51e1e0cf42fd8f210212041c6bd85e10d090cf613185d91e2a0cf4789832b2b210cf625880c30bb23c5426a8f0f00be0414784808301661d7c3c0833d1e461a4478895bf05e10cf6078802709a2132c78f8f1b067a05fa2fdc0ad05060a1478895d11cd917660828377020e009c14e92fd052d1356ad584d4867b0d5414e422b805257ba059c0b3004e09c4059833d1e460b3c115433d816603c401385d9099e13442658f191e3e3c6c2fd827506221a1c19e8f070a1604cc8ae88ac867b009c05985fb04ea35ec0828109067a0ce4a7a4687887a572c73645fb8bb2133c78c84cb1e360f542688f1f016602ec0788029003600846bd85cd0bd63c8421d841d0fe648149218355060605fc2fa810d1e111766013829d004202cc014801b004e35ec18185d904e617d62fa85fa8bb300a41aa80b301e202b4084810d1e0e123c7848f1b0d0e17342fe8f190f6202d62b78f1e81673c3c1668f230d063c3c013829d059a3c8c2658f1b099e3c641ea84d11e3e0b1478882cb1e2a02ec05a80b301e20d541b28f090a7205fc3bf8783249a17642408f1719863c3410c8729006a39b46f095cb2b911e560ea81cb1e0e4ebc785474585fe4fb49ff41ed83a60174131874123f2002c009867b05960b1c7878f112bd607b4736431b83a6017413185ff0e8a1d0493f91f9243a04ac00580130bee3c8c0f6c1ed1e320c6c42c474584c635ec6f68f1707ba01c4218843d08a63c6479085f1085517fe0e9805d04c6000c0048005006a04ac7868779245248ec98a85cd10b23c642fe8f230bef12e4167925089d70a0427545618aee072c78c84b50d1a3c8423485611e3910a605684c92ba217dc7918f191e2e39b42ff85cd0bb610a22ffc4b504c637ba2fbcf191e2e02b426495d11cda12d413195051b5511ee98a8f17086211ec78c84b5079e4c6c348841d0a063c8c2e68dab1e3d17be1ce91ea88f71a5c3488f211e4611562f492e2889b098c78d95830966138a120c4cf015a574209cc4cf2b663c2c05681390a0a017c04281cb096e098c05682c5048241e40ba81912a423c22221c0d700e110feadf92e08853492c78743e58b9a176caee43bba6a2106a10ecd9f043a3c841dac01f10ca3c44a9195b31e1603741ef8f1b010a0f5c78b83e1005202b425495830966566478e857d088a138c48488070cf609ac0e381c51e2a3c1c7848da502764e14a5d421d9b3e0f7c78d83d71e2e0f34ac184b32b32111c13195b31e163c742be84e310161fb449a8f0d100256d20e1c0ad059204e6ae88f10815b04e473680ad0862030478981611e3a55d42228f16827302b410e8f1901921144224843f1e3902b6131821d1e3202b47878139097212dc2598f231e3e3c6c0f481eb03ca0f7c7838f151e120c5c0e18e6d07ca) (ReplayFast.packedGroup 6 0xd48d88f0c801b02d47838f1503a604e4736805b00f6033490c82bf1e2a02d47838003001a0cf4786822107320e1c3a0920704ca46c47874265862e09921ccc1391cda0a0426a438780f6033409c806f1cd90cf615f80b51e0e3c5409c8e6d050e0c6c7878317114d0c6e99a82bf857e0c6c78743318b02108a193c21f23690c6e09c81751cd90afe18880b51e0e3c540e9807b019a030c09c8e6d00b64d1c8e4828505023c347908f110023043433d92510e5e1d049438005002237b4038826d1e2e10f42e68dc71e31043603d80b51e0e033409c8e6d001604ac6b6915b1e2e1d1c6f640b5864e043405a8f10821b04e473680b3015a04ec03d80ed2b9902d609c807b05a24ebc077407b816a3c6403d810d099a1e5478f410d816a3c6403484be80f701ec05a8f1906360cc478782c5027239b414082bf021a3c5c01b84491f3a0efc042833c821b01ec05a8f1900d20c6c1988f0f058a04e473682bf00b602b41eb810d24a2021478d84c70195043e218882e821b02d478c810d22be02d478c831b099e56da086c1391cda0c6c1988f0f0862043a03ac037089201d203dc4b71e3e0c6c1988f0f058a0afc09c8e6d050201ec0868f15016a3c6403484b91b6a3c8a03dc0b3015a01ec09d40b586623c3c09c8e6d06360a0416284b5057e10f439885cd1f2a3c8c20a80b50d090cc618d82d1066256d479043318636492c2f595b686373c446bd930d05e20ef47894263887a01d2120c6711569070e134803523b104e609c85cd070e0c6c0e18f10827304e4790833104823c6409c8f2124963c3c2e995b50387090478c81c31e4604e479095b31e16018c056832505e2032c78d839b04c612d421d84d107aa3c7c20e81cb0aee1fdc3c981fa870f04e4790833181d656d2120c1c31e460904788831b827256520e1d5df0273179c78383311e46070c78c84610bd225743c5802b076a3c6ca798f1f1e1e04e4acd41c383863c44a9185e71e0e56cc78582632b36003e25a81c70872141c18d800f2af90cc60e195c2863710e418d421d88c217c48b5842c8387087479181c31e250876ad98f0b015a09041928f1923f63c6a0e1c1c31bc23c5cad98f0b08c23c642b091fb1e3e10a478d41c39bc23c5c2f38f0702c23c740e185070a0a3c6410e8f1e83873c7422295b31e1615f425c82630bce3c1c0e38ca90b12087478c91fb079e0eec78d84c903850c9626595d08637071c28383ba862712d42198d5c816b3c6478780b51e1a0c4cadb40b5858a018413184b1018602cc05686911e46132c2688f1b1e3e02141ea8687016a4b3c95f867b24a2174c8e68741249a3c8420d95bd0a060c4478e87290bf239b205ac1cb03aa3c2c78395b3016a39b445693150e9601da189c2c505a2132c78d84d11e3e1a1c0428263096256b473680352b8e3e740e58f0a84571334217802b04e505d67898311065e0ca419883251e0e0c6c78a4133816602b42838f07067204ea087c281057e3542086cf0703a61e62085c3d72b1d02d628195c4816708ac78c84b5016a02cc78540b584563c640858f0f2b6200840878f2302663c7c7648f11016a56cc7368e8d0b9a36aa05ac10f1e46042c78781331e3e00840598f0b2b663b2473682811e2102ce0878f230626098c08680b51e0e02cc07881c702e9043e0998f1f04c604341158f19016a3c1c05980f1015a1a44788810f1e16071c42e8e6d2ba2132478d808502e9043e3488f11021a02d4783810b1e1e098c059822b1e32176c21f410d84c608ac78c80b51e0e141c78e810b1e1e04cc78f80f1021a071c0948f0b2b66160423d8e6d08463c8c78d85db07aa21643fb915b2bd23c4a086c10d016a3c1c0858f0f07323c4c188853b1e2a08ac78c85071e3a04cc78f810f1e120f941c3855f1e220eb48ac455f85021dd21c3c10b1e1e043c78480b51e0e01740598027070e08641b2915122b23c3490d829f0736470c788453b816a3c1c0858f0f062e0e6605a8f07016603c4397810d82663c7c01080ad010a3c6c26495288217098c0878f09021a042c05a8f07016603c40138d7b073239b4ad98f0b038e14ec79185f5062609d4188872e8a77009c13887352b850e6605a8f0704c602cc078802707321cac0e98f15004e176223dc4d10a75108e2649148873308ac78c843d02663c7c01480ad010a000c78d8071099212243a585670922203c2b884e28267098c1158f1901e202d4783813303aa142c059892924ed04ce09983991e1d04ce05a8f0708460c5c0998f14884708ac78c84231e46176c05a8f0703aa142c05980f104c6362c93b413382663c44056831108f63c4a21fd5e1087e3c52211c0b51e0e07541158f190a1602cc078826302ea0c4e014878082670c4c73695b31e16009c14e810f1e1208ac78c80b51e0e03c41aa83651e2a0c5c099855f1be90c4e15f80b51e0e07541158f190a1602cc01482810626176c79184230f03021497c8f1a884702d478380b303aa08ac78c850b01e205d2189ce15253e108a087c22b1e3202d478380b30106043c78882bf06263c7c260943c8627043c7888021015a0afc18995288eeb0584736410f821e3c3c05a8f07039a020c1158f19016603c413184b51e2650f43978f1f06220c5caed8f1486270c4c79180b51e0e0734041822b1e32017405984b1099613443b18f1b1e3e))) (q (q (ReplayFast.packedGroup 6 0x140c48a42038696080a0d6c1ad075d35ee0f091c48fe31fc430343a38d8e0e8a6bcc36f299d35de32a91009adb1b1c70e4d5f8daa48426aec5272511354632c94b29a671954a5c483b8d8e20ea654c65526e50bfe17f93fe9927039470048af81ca22ba4c2c053232921de068887692f707346ff493b8166163a1d9c05107b2128c20943a987520ecc38c49358d6239d2115c22b08725632115c22b088a1144778422b8456439a484c5250e36161a481c125023a2612480c6e510d220e443586c322323dcc1df48a78a56395a449d4a30a79220e2968efd283121fe43f82a68f8b14b43e2487f8cd64bca43ec6d52ad24cb2432c54d10212176166826c905b11cc6b784708fb70d3c21347bd84161ec629290128f37149488a8799a5b236bc27d479787ee13e23cac12102d91e0e2938e3e8f0347cc37047758b3e09da3a4c66b1c751cd632f88108e4f0de41ad81931c91109e31a9434848f197ca4041139a8a19c46a340d384f6086402f82a1007602043cd80d324c21e5c39384271d0e091c17c854f0cba044c43047318caa198c57745df8c32177a397d39d1ba51cae11f939d1e551ca62a6897a8d4324041a246878b7e18f22ffd46702c517f636685fb8d8646ba2fcc23f0acd17d638182fb10bd179e01e83ef0eae02322b3c6c710521c2c41e87c10acd1766331824510721eec2b3d54f0b6915860e081b906de36b22afc4b510b914ee0e381f48a6b0bdc44944d587c6457a25fc0e5014d02e638f8e2c815f147440b87fd23f21e4420d80b9015e07d223dc4c10aea140c20d954d0a3910fe1bc8c608853364c8eb91de87cb12f48f643c380a6013c0df43bf90221a842d943bb8cc2195c69f43b581fe06221d7c0ff073307640c44387809a028a1b5d38d071604149258348868714d436b86f8867b1a84894433386ea06ea196c23f15350c9e029804902d10c8e33582c306da4c3c255431b9272193215fc4c9244d0a2e38987170785099e32d8d2e84cb0dac1e242498d621afc1a1422bab1a112477c41ed80ce0c9a0d4c65328e505d633485c882731ac48d34133830a0ad40dc410d8f7a50ca05bc6b1280602dc5d5886910720fa4a2a8d2f0cb6187405d85ba81df102ca1640bb847e2a9205bc6d9180a1ac4699910e816b19ac15340b38e26129a058c66b1ed102b635e86af068101ee25b81d70cf500be251942280230dcc1e3400d81be3712003c0e705620bb2002c0050622004499a8f0e800b04e4003807b01de001478a80111e1e003405a8f07027239b4003807b019a02cc11380ad1e12220c01780351e1a0ab4127400580f60044787800d016a3c1c09c8e6d000a02ec05b80cd059e17fc791806f0e8207b494e40ada462024c8a840119e2602d478381391cda001c03d80cd00223c3401a800505963c541628f11075a003405982eb055e02b4058831111063c240e0923081630d4c3788164815b04e4736807b019a004478692e70e861e5c00282c51e220b2c78a83ad05d60a7c10c800d006a0924790956722fa04e4736807b019a004478692e70e82481c00282cb1e2a02ec0618d7b06220cb4191826912060f742e6882c802300141658f15058a0044788400d800a04e4736800d1e1e0b14165827d1e223c547868f1300230eb4acb400d827239b40ba9334800f001403d80ed1e220b1c78a82c91e460b1478780bb016a3c1c09c8e6d000e3c6400687412bb204cc2858f1d08f63c7a006c07b01da3c440038f19000a0b1c78a82c51e1e5704aeb4007800a0b1c78a82c91e460b1478795a511c9001603d80bf000a0ccc09c800701de01ea003c011000a12d478c80b9016a3c1c03d80cd018604e473684b91e4612dc25980071e3e3c6c78783df1e26576c78a800d268d004600284b51e3202e405a8f0700f6033406181391cda0c440038f0f097212cc7918f1b07be4774006c5fb1b1a3c82003c4b51e3212dc25c8f1f1e4617f41154005801a0014ad38f0e800b001400680b51e0e01ec06681391cda016c6bb8d7900223c44056839b000e1d043a3874901621e4c9118f0b05ca071cac281fb0cbe19ec2a680830351001e002807b019a04e4736806f021a000c00340b1875e3c4a056c005001a02d478380ad0162001c0e68f0906ca0e52086c07b016a3c1c0e38f0b03aa3c7c06681391cda37b403b8f172b62114478c8f771e39001e0088f11000a02d4783807b019a030c09c8e6d00b619ec92892191ef61d04943800700ee099c21884170b9a10b478c40b1816a3c1c03d80cd027239b404180b11e121f6c8ee4011800a003405a8f0700f6033409c8e6d01da3c2c0e391dd1e260c441d6801101065672008c0b51e0e01ec0768f0b038e033406181391cda016c33d92190e8200dc03b8d7f00223c5a002c00d016a3c1c03d80cd018604e4736805b050217ec13e8f111e423c3478980ed075a3c2c0e3810d0cf649443a0924d1bda099478b8009000a1cbc130885905163c62086c0b51e0e01ec0768f0b038e020cacf810c84cb01ec06680c3027239b46f680711e2e1144008c43d1e3a382478c400d816a3c1c03d80cd018604e4736805b1e2a074c0068f1106363c3c18b9347050a472479080111e19003615f81391cda0034143828107323c3410f8f0e801b01ec06681391cda02d47838f1503a600349a38f0e801b0afc09c8e6d001a) (ReplayFast.packedGroup 6 0x18749ae48d7a17e41a42ed90ce91a3198444c48b7917a018e45b8063122506c6329946880c722dc48588b70d96009400c80631142368c1a581110362234447382f50c564d72469d0511e0209f483d48b7916e009245fc4df23e922de00c85638e3e084c2b141fd803214c496641f79ec63a1413e8f5c815707f405581f6915314cc03248a18a4e019600c806500c6084c0b5489b84fa3e5a1dbd1770a4a3d5a18bc67110a102fe25a841a80cf185403340698cd244d2010d0e520ea174c8704019917e008448282e30c5600644a5806712a1008618b8021069e255a033c6c9113500669b680210db20064319932e80330c5c0108069069e241400c8943116a18ac17187390d96248a00cc905117e0b8c45f8317004201a41a789050032237411f839f0fbe008e41c87bb2a9e3caa00cc06700c602fc17880230032095445f8eb10c1a241445f80690cb630ec8cf88d280d322fc48282e300ce008436c806900ca0ddc32686bd0c1619bc9b694db0c66183418b834f076e237446b88d30cb622821dbc02100d201941bb802300324db4a6d863304aa02fc17880250a62251c11f90351f260edc81c48a18d961e02010c02126d9226e32986710f01226638094ee8a5f44ec7dd446f80d2018c295846e8043008418b8353175e0092062c2f51ce9008618b8f5f1f5e0c5c0a980c5017e08540af8e692ae6008444d8919127e22dc495854f0c421c043da88da80433ebc18b8153018a02fc10a92d10d7e23d40f7815f1cd255cc8ac83e90d6200840c483530a5e183405f82f100ce22843ef883911524d2444c892711ae245c45a88f10a9e1b1c70388189153196c32e89169143241448f83a707420b8c1bb837911424bf44544faf80ca018c295812102ca082c0124f5f86a618d499d4927920a0b8c45a490d86ea027c33582c2870b02ac0384317862e4db406280bf00ca018c295838502d6048410a4317924e3edc365806300ca4db4298816b03de24347af831700d201947d78fb10a063eca18bc06500ce0cfc18b88f4921b24149b6890d018a019c0328377072e0e541d0893527361f8427c886b080a2ac43704fb7921a255a7d0c52300490c5e7d0806900ce542c18b850720d13e860328fb71f5a141c856490d80ce01947d089352a064f0c4864fb780d2019c0328fb6a3bb1b5437b4fa1817e0bc448280c500ce01941cb88f5117e0b8c7d04fb7aa163eda7e3c50b1f8d3b1e1438ec69f7344ec7dc51db80aa525a8ecc6c5264537a66f493c122cd0d9e36083672a4923b636586cd11d9475e36486cd14910e160318384a3a7138426e8c1ca39340bc37890389cff199c2058e7ea38b18dc202852928de1bca3e2c6d70f8920c62ef88310d31470e074815d2aea14028d3c6b10a52469a8d7c5a3043e1712873c497109d429e023807e9a3334649f0501f8d1a1a5c8534fcb9b3236de39b925494e751b45d54a719e9206748074a6f94e218745374a719b6e29bc3108a7289d715f480f422987ae116c275421d8092087c7e5807f018648ec114821d1b0e439a114c0491f9601fc6f382288bcb127401e8433079e0c4caa383f08453012491d8063043e09c453885e524261b648fe82fd2bcd04c6283822902614656041922ea3271324a4d518f898610828bec6cb26ed45ae259849709c64bac047495b85c60b7c4ad51598a461402849d10d09fd424684985072121454663c82e3152144ee89d850b0a0a436a89dd0dd0a0e438a7e5cfcb247541e635d84fc9f973f2c10f907904e544666e384fca21f01041f95079809241e2880c20b06653f2e7e5821f21cf012412a859f2a0d41e610f9208a093071c0954a71843e29c412a5005838e364a7eeca2305be29927e5c049043e101412a4229898608a27cec04904a93e3e00983f29f1b163c0ef85869c3f1b2470f4f8b8a964f527c2c70318a13dee7bd81cd038e074c7e54f7b9ef607140e78f8a9ef7547c7c24f7389961222442c08311093da6282897a938f271c4db4f518aaa32ba791d2750dbd3c860e581d51f1d3c7e2b9947c9e3b11fc51d823d847608f278dc03301ae01ba78cd2dd05253c5e28185051f6d3c5633584ae9a7b4eac59b86591a793c4e33092969e2308c460c4f0f89964bfa786c4d50c153c2e81686bb04ed14460b785109e1314ac7344f078c4217e277ec7010e062d5a77cc1731c393bc6362865b24b10c768c7831c9d5b1b149ac4e8d85c64ef273ac6cd26b939b636193249ca303a418a4e4b8c664cda288c511074139261a981669c2b194c5dc49458caa30ea3dac65b0bf1162e0a3858a87f353541fc453f82e6251495b435b8a7e0d6a172c0dd05ca1ed40fd49c79c2a271a5afd4bd16bd38b6615854d136138761bc835a9c37187458a4e1586f226b26ffc6970d1a4012350c6bd0d4137d617b823f1aed37b65d2899b03e22daa6f5d2df190d376e3298a0c9acf1b345f6441f8d661ae435f841e968f146c5a34107820e57b20c3cd67030e16226ebc6d31829371e08d812300592f9e09a8be690ef071443b48518cbe21421b5c30106d537160e28f50801f037c0074db1838e04c2152c659054936be2a3926281b30364a964da38426544a04ac5a9012906d629181b49b1f153470d4d8d850248d26c5c4932bc90d0e1a7834289a712d42694d89856a464a6bfc0cf2a29245601892b0875f)) (q (ReplayFast.packedGroup 6 0x4b9e30e862b25ce27b454e52e7827245f430e92dfaab234fa96ec1111cd14b3e2a692cd8a92344a4f6c5450a9a27b2965c16d01fa05aa958c73d0f2f14ac27d852b0f2e252a94dcc1927222f0a944d3891a55491e35d9475125526ae8848c449347268c32b89aa94db29b4606512f9622152c59850939f3e2da27d0cc6f06f230ca59fcb3f0a9a153c5f14f8b9f1629ec2a68964996332c456b865515b532c632c866318111cc639893a91915326e32c8d3e967f268c2a589a693f7509c4fd4a7fa1262a724b7c96f0a9e29fa436c54f27cd087e10f886c94d70dd4a0d4a2d881644ba10fc629043e4a24334860d29aa167c8c394e322421cf49238231145a4a6c7cf862b14d5087e3148c21043e18a43068c212a76326c59f421f843e4ac264dcc9b1f4232c259fcb3f0d9a18a494b88a90c5629ac9fb52b18c1a18a4610953b13924ac295fc11125a14ac63148b3f160618a45bf862911521b0c94b870b0f8250cc53a4b3f8c524a6a2e5c5cb15ea195c58045cb8cb21994651421f8b3e18342938b3f0f06538c99b85cb0d62241410f944aa53f096c2c64b3f8a4e2cfa94ec1731c49276e4f6854713b5336e2a48cda985b31042a58c2ca53704e4a5252978ca6197c58052898dba29ba536cc8f2302312a2dec5bd14d949d638186ff15c549661fe9562a493013c02981c09937152c2a28629193548fe1ff9248a35f08c493b512f8c1a199c73f9531023a44ba678c6530cba33c210ec73d248d04e692c91af10da42d409c8155114d04e692c9275235e21b485a821d080a14ac91f81392352510c453813f126949de2e386bb09f10fe633483f8a4b342d48d7886d080a183492c5275a16a18348d7886d080a171c35d852b09f148fe3068669049a48fc2e152638dfe2ad28edc6c9167521b6314886ca35f42d48d784050c1a476c92cc52b08e5476e306859f0b8e1b6410e9075a65a41d430151afa16a167c36c860d235e19a4a6a91870b86538c205944b2492087424691daa35f45cc85a860d1caa0ffc85a91af0c1a3954387859f0db2512c13792498b3e10448f651afa16a183499b859f0b86015c36c824f235646ba923c94b25a1172e00d8411225e172a8d7d1af289544be30694e30b861aec35a86af225d49062029458871b0d2c1c68137067d48fe3069235026a24aa536c4f30d8129ae535851714d948d635e92348b9718342e585c5082224aa91ac6af246a0d1291dc60d29c6102c73f85c30b46252a91ad1af04e548be06180c9042948b69b38c4aa4570fdc482522786e64ee2911c16302ce13fc2959574995b32b465d4fef83323fba90dca0716720224677521992724f0218dc2fd07160a9c18d521380a2070218dd38d26860c6a908c9250a9a3462904d353240547ee0b98d60a3e7152c5d551ed8e7a24fa6e1c3411b860d128f5c09d095d476e05e83290c8d46fe1eb9448a36b467c27d84f907f6252a8cfc4ef0e7a252c20685008b4b169c2d251918d76240c27d45a58d7616944a584faa27754dc27d512f92a213fa88cc1eb01951e561058794a16b187485a510d81fe063287cc2fd07164d149c6453f8a9214fa132c38b04c90c0618094e6a1cb197444c50e18a96510453e50b58c562ab2849c517151541ee7f08a8aa0eb109434150158c56194c5544f638a9a2de24e4cf631392272a7ddc3751f6f027c0de4fb3984233326e3c527182d30866628b7f0cb630ec53a4c1d9842152c60e4bc99b8e027c7a040118e3e083c008443f9f6210fc5e44c17841607040dd8fbf1af6059221fcfb1087e305a7d8cc2506f22f727d7d34306913e862a38c9c8a8715342fd41a7834e150a41bc3e90222515a325c8371082192a7bec73d09f53d8e2a4854f193527262a389c8935f26bc2a68c209ebf3d7c2a7854d19393d7e4e6854b1391330632d86531981327e32e865b193d3d160cc88749e8313ec27881fe9e1b1a447734ec98b261caa742ce85092e124c7a04e85a16a12747a24dc789f6140427884ef0826371c028929a9ceb4e4493e823102223642726c3e91c274d8c7274dc7a3b6104a6dacb7516f136468a19397121935e62a28b7696e72de42a58b7299030dd404f81fe860f0c1c26a4c6d8d761afc7864be78a4e320257cc6cb0bf5006600c9092930b00647be4957803244624a8c0191309252e00c8dc6928f00645f343f980320fe2481c01912050afe00c82be928700648da493f8032505a495c0191c99249e00c90f8924700647644919803235e248bc01918d9244e00c941c92170064a5a49058032490247ac01926fd0c0e00c830291e3006480a48ed803248aa473c0191c251ed600c8db481970064065402d803200b239ec019221915460f8891e874307c449b41978c421ed207dc2fb1c3a0de439e9191074203ec0cb817d02e2154246ec23f0b260bd49cf931291b70de489b48bd86f24e2a45bd54115f122aea9e87b491531bfc66540a981524ab402684fe914b02246c848a38c7e1712450c91f294e214230bc701225d07f600c802d221a46fa0c5c3650315018e36c842e804b009c14a94d28033018c00c835100c622a401240658b36185a031c02500c6019430688b7114200641a588ab114623b445281fd116b0bd4237c11126b9019603188bd00ca3e8445540658032009403292cd069622ac08888a3114a1b3417a846f116a) (ReplayFast.packedGroup 6 0x16542d98b9d0e6505de10f87310d9a149c0bb81110a020fa49058c7518b63f8428c955882ef1b3437088690f761bfc361817724fa19544c78b6710311cc6366821f0dc221a43dd85270dfe1b0c4e1811116aa1cc440c8c69a4fa263c5b3c54916cd270e37088691e1214041f4920b16d6270c9898c6896ab1b3437088690f76149c088812302ee482c9c283e916aa4c9427c4c7d8dfe4cb2639c653103127061e9821f1381316694c921f24aa38124e0c9c10d9a315637f87858ca617ea1e9c78512fe0f4a573cb6515ce50cc52d497f92fe2da638a8be687a7087c3c281210dba14c457583d316d214646104b698d9a048436e853115d61b7c43488390f7632c2575c20b06ea070404c91430f06149c9644531841614c4724916703761c542c7497f8416048429388a7037614048b3841128ca532a449cd9d0ec91e16366821f0f0a31cc4bf93388f0b087c3668b690f0a04844498c5915d6238c118909295d7136c6334893843e1b3436f886910420484575840b0cce238ca01823109ca3e7c5b38b650aaa224a575c4e10dfe3154a6c8c528f0b087c36686df10d2211c3dd883916d231f462c8c851bd6165495c878507d2319c2568aea98fb087c3668b69172f13846104b69a03625fea2c83e91072208495c9441248231a46428c75252631f23f7c6ff19b51cb653f8b971cd913b637f8b1312fe15245b443d396ca2b9c6a88c7482ef49f45b540178d9a1b8443487bb24fa554401f88670f860bd419088470dfe1b0c32a85951c46482c11a81770bfa217caab93130a920f4c396801709da1fbc28c83eea717194c2fe4177807e1b8443488470dfe1b0c2ca8e23241608d442f80f907a605dc8ef4b5585ea2d529c2c6e110d21bfc36185952416217c1f4938495c7087c9d6938b28662b8a9d6d10914a52aa6554943316694eae32d8aa8a75308fc9c8539f948e284caa08a26a5f31b9443586ff0d864cbca3492f9273e29149b6895ea73f165432a823f111d4e76118811111c54e6e1cf80df0cea19cc9cbc3811ae54e2e36693910e7209eca3f4275805609d29c4c2dd15cd29664b1956114b14e16272928aa6ff15ec49b4a29a21228a29bbc125023a24aa5b6c26116d902c691b890b01614dce5bc878517094db62a69468996332c45308aed28662daa658d34f142f285cabc823b15792b5610f86c31962206497c8ad52a824cba9b3cb2d09b22c328f3d39323cd4d8e2a4854713c12da6329881093570a9c4d54b5585f62d52575cb6927262baa9acc21f27a637442fe5351933655845c34495a78e2062204c49508113b9621b8ee4a68f196432b8ad0a68b0fa4256533b8a9617f2997c98b10ca2d3a996c6592aa94c9614a873ca6372fc4aa08ad29c27067c48f49d7a636275a2d7cf9f07d216bc709532388560f8427c531f8a4e2c92989c6c72ac1496636395008f2b149c3ca4dd78d96375a135c69b04d5387e3298e1e9b67037c6d9455f81ae157a0c5c1e30315107e2d09258866b0d8420f4107866a041a5c5c4ef1715224e2a288929c731b1ca7f487d8dfe38e21dfc6c5077d079e0f393b282f7073c0bd433d8c6221f2135c7070679037606e826a801b072c0064e6b859657820e1c27d038536b66d68e6a8a83151c2a052e78d8e4e7a6d9c4b51b6549e6381927880cb1b3c0324acf90721b0caa0859525722b4c56783e90d9653fa8f3d109188d302632d8653181112b68f384ac95c70de45714d5185ea3542726c6e510d21eec41c86ff0b2a393495c4b838a922e0a96ec6b118d94b2e41784a6a477027402a84ae960b2c1495c93caa35f13d4360519197da153c4d650e1940e1524690507ba22252324dbc9b70a9230fa80ad55f0a8a15244ff4fe19386152463e4cf18a9217f2620d18109c2310256ac9790a9a2b5266dd17d0bf52f162a4854f19b92a1ea1389fb0a9e339253fc6c3102217ec41a869d0d961b342d98bf08c0f38fca2c91910d62116c3034a7d8a462c9253bc1210665276ea208b8725262e7a10fc21f216924ee38186ff178920162a78a068b8f438454e421f8b8e490410f461582d64b2caf645c7900a171c10f86dd0c1a18548a04805900a18342e3821f127618ac30e861525cd24ee29184011cd211cc235916f02a224ea4b7c9db0a9e336a402c5c70c56087c931861d02721b0c3068615148e4054554896d271e2e9c96e887910c604442728a7d230620148ac8a9507d211f49d6911a8c2b148c7309573080a1c4c23981510b1d171e2e38bb90ca61bfc53f923b278e18ac51a8fe11461171e3158615043e04e430685c720f648ec4b78cf12625171e83d860d043e10142cf85c704624d2c06394210c564c7c10f84050c5604e43068a77148a46bc5504a77843e18ac45381110d8635b4187851722f629dc8728a86a0f704e410f861d259e18ac83d932329624b7452353238c3a194c69f507b8272087c30e92cf0c5637445548a9d0dfe41ea91dc66724754c7e9a58968a59f4b3c9e95313880a292455791af8dfe46ba4b4d31312d2259298dc54513b125a62a38968a627153c2a48a78a62336bc5d151af8d861c2ca1882f50f82144c8d78308a61b1b34aac52cfa59e266c2a68ba4a59f4be42958e69022245349679318a5f330042a689a8a5bb50c428992dd271d4b9e4b6854f14f929fe30e862b14fe4b9a975c5171a15)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21ac8848cf70cba1b743618899282214c24dfc01719ee005c366821f0dc221ac36183bb113234924cdc0171336321c4bf80171336321c4dec6dd0be9266e00b84dd133631aa4dcc8e30816556c4d5c24d0031266e00b944109c2317a428cfbf1d8119663708869108e1912049c207012519162ca9345241513b632c946882ef153c2a389be81f711f470c40178d9a1b7400b80fb0a2605dc32284ed0ce7199c63a897f08160d4c4cd850089db1bfc10f84ed1b6a51049fc87848c8b05dc07d80170d9a087c339897f0c8919ce10f86ff09da36d492093c7271513b628d93dc82ef03ec2898017043e55441188f0b043e05dc00b80fb10a226ac2b886cd0dc221a43dd927d022221cc3f2886b0dfe1b0cab986530bfa27244dc851909da247c0cf86729373144c28084112ae613ec3e589c90a3244249928c3893571b3437088690f7649f408889ab114e265a4d5c6cd0dc221ac43486ff0d86195cab088990bfa152c4f54997932e146c28c8cd0932f326428b8c9c90a3087caa8823101f6144c00b8f0b02ee03ec00b897f043e1bfc4289421054e17f436686e110d21f2c88494c490a3087c28986cd0dc221a43e591090f7649f408886ff1c7e14042089325298a1e1233ac6dd0c7d19ce36686e110ce1f0c17a832110e61f94437873b10d21ea472c891f10a20b7c06f86750ce64e5c39c43819f7e378416140fb802e087c36e80fb0702149c4bf89970cce102c2808c7506a6266e62c84ae932f1b34322c6e10c8a21a244ac9930a8e265a322c6c3133e55845c7438181f6005c366817707024fe4aac43818702102c33386cd043e1b8443987e510d21f2c3d4812111c608c42579237010e0a9c51482e30ca60e7c155837915750e0632986cd043e1bfc9fe85fa85f718fca6a40fb802e1b340bb821f0dc221cc3f288690f961eec37f86dd0d86554493e82310222238c17d85710a4e25fc968957314b21404a63848d08220e049c389c90b5e55842a4819f01f630a448f9325160d16be26d89e0870319141a990c685f7005c17d930d0d9a087c37088690f7649f408895510462238c9e642fb8d9a05dc10f86e110d21eec93e8111002e554411888e30dba4604986838105f61c1415385318cd21c8489a438182ee1b3410f86e110d21eec93e81112aa208c44719181261a1c2492087cb0dfe0e04153853129ae26aa298d1d318550e06366821f0dc221a43dd927d0222554411888e323024c3436e8669298a1c8497942fb984e152c61b40178d9a087c370886b0dfe1b0c1c085af0a62005c17d8fed133620442a48b9e85f71b3410f86e110d21eec37f927d02221e144b78f09184214644f2854919f5005e10f8177070216bc29885710a261b343708869108e20e443386ff0d8619549058e23002e1cc41f482fb09f2140427789b907a617f444a854915862e0451948958d9a1b8443987e510de1cec4bb8895123e214416f939a937326346788b568a63144c36686dd024214c42808c2107d214649058d0a8b5f144c366821f0dc221a43dd886b0dfe1b0c2d789bd137239a4088927d1fda4fe440845af8a261b3410f86e110d220e437f81210a020fa490589c10802194c58285fa8703087c37f85af13b650242fe90e10b5e276ca0483810d9a05dc10f86e110d21ea4536820b02420dbc0e08b39010e38f24edc5af07021b742fa86cd10cb4384aac45f5824214c457545af8702149c3668177043e1b8443487bb0dfe1b7432a859527d647dc52c83e909f21404277812115ce0f4c2fe835305d62494844854905be2b0a1e9c29512950e063668177043e1b8443987e50dfe0e04a0485fd07a616bc2fa8ac71bda247a2fad2cf18421b3437088730fca21a43dd927d09c227dc7098b288b5f0f4c37f81770702502410f85fd054e17d4a208c4118410f4e1c0821f15d2087c15383d287031b3410f86e110d61bfc36185af07023fb45d28b9513b621944cd49db8d9a1b84434882113b62e5a1c0c6cd02ee087c37088690f7649f408885af0dfe2d649ac8f091842194c366938709c20c7e96689f682530e04094831e96b31b3437088690f7621cc3f286ff1cea194c9e593868b5f1b3437088690f761bfc9f585af16b24fe49954b598d9a195437f86e110d21eec9f585af07d216544238839095a516461084e126e52ba637f86cd0caa47dc90885fc87a71bfc32a83d30bf92b9e37f85fd0d9a1b84434883910ce1b0c3988e4d05f626342a48b5694b349f47fa8e4e93233d8c4c849b99382005c9fc89b8938327046558d009383146466249bd8d9a1b8443489bd002e4f1c4dc49bd8d864c649a8931319c6145c66949b98dfe19542fe45f5a30230b21e9c6cd0dc221a4361859527d639341f4940309ca17d45ac854516ad05de0bb89c107a61b741a9821f173a149c37f86cd0d861b84434886b0f7626e44de86530bf6296428c8ae694b30bac8448a590cce102c2579255244929663298a5918d20b742a48ae8937b2e7429386cd0dc221a44dc8c7518b614645b289bd2626318a63ad55b233e40b262dc6cd0dc221ac43486c30ca6316c63495610a923192634c9bb113226fa62dc6530dfe51c25cec8a702221bfc36686e110d21eec3298c690bf52d9e2a785fc96ab11f425049b98f762d844dc9391262608c47858c5293874b8c236417793820f4c0bb47318dfe) (q (ReplayFast.packedGroup 6 0x45632e8be8802f005c6098129002e04544bf86dd0a4e19cc8c8821f22fa3152094c129002e3032094c017043e04a40cd886910720a8c9a74551a43e163a094d17d043e005c09481150a4e1b742fa87090d861b84905886910ce0fa441c850109f21cc427783d3136e0bdc5a94129802e087c08a85270dfe30242fd86cb0e5a2d2a08ac129022a005c2bf85510252045437f821f002e1b9443487bb0e121b0c2d686950b97172c2a6854513491c9e47182770236048c495469582420a9c47182310d2a15145a78c1917811a565a6865998322efa2d6c40b10d21eec435955b077e14c44a581110b4209dc118830f265d15460948115002e15fc2a88129002e1bfc10f86e510d2219c4358ad5054e1a540c886590b591a56384854517f23af489346598f961eec32c8b5115ae2f0c9bd8e25218203d41ac811906fa224a32ccacf169916b65e78acf168915460948115002e087c2a8857f8afe16b42e5c9a70a922fda2d6c5450a9a26942bfd44117a9154638492f90aa21b9443987e50e1215fc32c8bf88aff1b2c0908d9120022fc41188b148aa31b94434884710721c245e68bcf0a9a165495c9345134106c616e82a48253005c08a81290dfe087c0d88bd52696511c3c24531935653e21dfc40b246d04a600b86ff043e04a41df8c010caa2fbc2fd43bf8a2e1fbc32a8bf08253005c37f821f181251a208ac0170252045459f9241077e2f8c1f5c4db17ad0efe2a582e189c22f4a0d8c21f03571bfc0d84115843e005c37f8115268e336a08ac21f002e04540d58be30a2e2f7a0d5c6ff0cae336a08ac29f043e005c09483bf0dfe51a43728657134621a4438887317962f8c47588e916921e1c41987e503e215fc8c583a7096e29040eb82c705c21d7c03d93270e9a06ac08a876b1b1e2f840b9838883571b94434878728263a1c0d543bf8dfe49045ea81b08253005c0948321a84a5112151d52f273d04a600b81290dfe087c361881110d61b84a3490010a261cb20cdc6e10d964c6c80041298caa195c5f240178252005c366821f17721b8417a935d10d204443dd93910462238c00b821f03361b34370886b054604a4361897f178a24b20cdc19b054604a436e85270ce5066e0cd9421043e38d42fe42a38546005c0cd8bb90d9a087c37088690f76219c3e187cb15c62bbca198a628547005c0cd8bb90d9a087c37088690f764e4411882f526ba044409482a70546238c54342a3802e066c0948bb90d9a087c37082f526ba044443487bb272208c41538321077e0fac33282a311c6087ca428d4913bd0fae32888e30aae4d9c2e543bf8d9a005c10f86e110d21eec5dc819b02520bd49ae8111272208c42fe83bf28661c0454b43bf965a238c58688a707d50c8664388e318d6229c26c8c5e82531b34190821f0336005c5dc82f52aa24d740888129077e14c450185270a0252c468e83e90a92502453f453185ea087c366935d02221b8443486c32a82261c29392d10a022c8ca5b84e507d2152442f85ad14fd0efe1df821f0d9a1b8443487bb10d62aa410f86c32a8202545868b2316162262094c01703360c845dc83bf05ea087c366935d02221b8443987e502520a9c2988a03166a15446954531843e55045968f0909c22c021dfc6cd043e1b8443487bb0f96219c3e18ae28253005c0cd8bb906422c2c1df82a702510efe585821f0d9a1b8443487cb0f76479c10f8b2d161a49d499d4321802e0c84645437f8dc221a44358839077d0c8600b819b15de087caa08bb883370c8400b8bb903360bd4366821f18ea144c9ae939d1f3d066e00b8531064222fc366821f0dc221a43e5883917720bd49ae811110d6554436e86c31e12266c34a852725a2140427283e9081a26f442f93251f66066c1bf85ad1a12311c28c8726833715240cd8e1d18791a565dc82f50d9a087c37088690f964d7436e86951f664dbc39384e118851a56366821f17725034480865b0d2a34aa480c21f0bfa22a49b7890109c234aa480c21f0d9a1b84434883910d619ac1df890107d247ac992499b843e1b3437088690f76280c9d48970917f2ee464586cd043e1b8443487bb2752298a190c3210d9a266c10f86e110d21eec00b8bb924fa044429887cb10d61b0c29392d10a020fa445f8411125a2f144de85fd0cba4c9466e8ef9185d26f699294c8925b277c87289f0917f1b3410f86e110d220e443586c3117e2f146e8837f843e0dfc53f48bf93be280c46889f086430c844cd80170a621b3410f865d13be339434ac6951a910c8610f80171772554411886cd0dc221a43dd927d02220c843348557117e33942708ca2917f087c00b8bb92aa208c436686e110d21eec93e8111064219a42ab8531141a153c2fe83eb1a69155e295840520f217221f5c4d911510dfe1df94b0864314c400b899b1ba204a6366821f0dc221c4419812913be339466a81f10a2e396c66e41298252153c4fd41298d9a087c370886b0d8622645dc89f10d9a087c37088690f76555c2fe886b0d86226493e9551007e219c3e182f5064221cc3f28871106620e467e94391a3a24b428b8129231615fc1df823506fe155c1f588be933714c400b89c518d6153c32e86cd043e31fc2fd4531802e1b3410f899b0dc221a443987bb0fca14c473a8bb88a6314c44bf89bd0a63266c00b89bf0d9a087c37088690f96) (ReplayFast.packedGroup 6 0xa2e1c58ceb05161abc45149d98c7e535414e4999a3b638aa4bcd2350b89255e14a838b05fa09cc578493b90662d423c2c5191a0d0ef61d483bd068116be1a5832087d716bc4e9432187d624ec3c2897f17fa045410f86c3064220642fd8869288e031c4bc493b8f0a0fac08a821f12ae0a9c49d832128d2144c4cc8e6d0222395c5ea4999969e49045a3497997aa1b92482ca3f07fe104414a83028f0b1e144ab86cd043e1b0c3708869110225e2181c303120a1cf401684f714d525e667a9263103122d632989788f0b0fac10f878512ae276445a8a3f080a2d5c3668e35149522d628986cd2842266445a8e5693331b34361926710d221ac3dd94331332145c28d8af693b3255c3668e35146a13744ec8a4ba7ea49aa51ac3eb0f0a255c10f8a3528a628fe0ba937729f128d636686df10d62e5c3619421054e49d44cc8a35160e15149354a358a9649aa4ecc65319ed26665908899161125e632e8c2e92d710144c14785843e1b344ab8b8f23e61e124abc97f07d50456329811487d70fac202895717020fac202897913062ff459f896b2842511c93549798d9a25ac1f5840512f2144c5c0821f0dc221a43dd8999147e1b3437088690f7650cca10872d296e17ea4ccc6cd043e4f1c3c2cbb91ffa1e124b5c9790a260fac20289831702087c8eb86e110d225ac4cc8a350f76101410f89d9147f05d435d950892f30fac202897912af05d42d0c6bb0b42168c4ab41ab83562ee251aca4112be4c4c525499989ba28ba4bcc21f170225e436686df10d227643dd942115922e0c39694b728d1260e3198e5492f3508436186e510d21eec4cc8983146a2e0c56d897926262b4251acab9131631f45dc4999942629144af8c7d1495255e295895693071eec361899917062cb44c19313161126664cc8b852ac22ee24ecc6cd28423e2c93185fa92d728d44b58b9d14f50fae5c082e117aa0b845c0821f0d861b34370886907d62d5c4ec851b11523d7c40c49d9843e1b3437088690d8621b44ec43eb947e2e0432e88330d9a136c454926a85c32e041f58a6905c22f8a534c3eb170229a45918b9f09c22e4a5cfc4e10ca6328a591c6cd07d62e0467293cd2ab10fae10f8b81173e2c8c1f54b9f8cba29a45c084db172722a47af943094d351e45344b238cba13645914a6997022e4c5c24a3f9702087c4d58f8b115229a432e8a3e973b4c4c5504b978d9a4674a194b9389b651e45bc4b83846e50cc59f8d6c95932b249e38ffd28d128fea3485fd148a146c51f4b819aba005a5bac2dd14752d665bf84db171d2d5e329865d1946146c6724b51912614644e449cb939614644f149c590d621a436188992ac232cc28c8cfc90db52644e28818881310244364b4d8d86526440c4af589c250b24fcc65d0cbe27e457a4b299652146c5ba42e5858e0e741724b4baaf610fc20b8c4c966b0b346a94b29972614645bc4b2391523d7ca3444a18a9e1282586c2372aa12c160b6816903b604ea580d57501d2059a578cfaf25f92bbe13793991c6204dc1ca4aeb9a2e38b2570c65f0cba2b82567cacf1fb92ba632993aa95cf12fc2c74ae382b6163a159c2b300212b5e24e84931e612b562748ec504f63b42567c2e3159d192e325934e94f3188459b43c38786521a412c5951ca62092440ca7911012b3e16e8af094ab29543108c4890af1b0c42b4abb8cbe196c50e4aa982221f0a2efc5972742177a549d2e308d529e62a2854b14f1285616f8a1494ff1cf49684a6da5a255cc35d88a293db0b743c0431f93da0c7a4fdc1ff13f646224ddc65f293924064dd890094c7194c80b45b98b72204252cc01d014128ce5db94dd0b1928a63628d548c931a343244a1b9eaa3cec73c8f4d1f2a3cda131c03504c5280e34e89c09387270c25349fb80a202924fcc51b161127de27d86b11435265e4cb8e7893e3076c3cc49eba74638121f1c3e322ae52a2052c1ff014a03040c749e18ba2173c83849df988a32241bc8c04936326c469849db9dda10f486e49a7a206269a4eac71b0ded27162a4854d19b127063629380937f044c86949bda5ea34824d8cd230aaa34323becd371a4e15546884773838a071c3b982570ef902260449404930326c422789809377112421e909893673a0413d8e829363260422284511de926ae27084db14f526064c0844708923c0a4d3cca509ba32f24d2c1ad0b1d268e2a793be932f114421e8f4c91d323a44cb4987930e3b024d0c71d23b9174e4d085d10ba643124d0d0650b9e41ba4cdc01f0855265e85f843d1dc1261e21e9064930343ac2298ef292fb25f499f8eb9050240e24bed05b1d8e40aa496ceb9087a41321e2c615078917b62f684d4922332d47a88cbe800b00cc018800492033b3c2198ed091d7035c0fd48bf917e2442474c45108723b7a467d01f21fe1a4485248bf919e4d5244ac40b248d224e667854913a91f0e3e188e290e3491442fc25b0b111fbe3f788338a964f3a3f7c709132e275c9b6854919b11f0e2058667298e12bc02780192ab60284061848f22f11e1e44a854f17051cb6396854f0a8e2602396c97d0a922c1a34ac6950a9e151c4d94695985215244d846738d964fcc2a4854713a905de0bb8c650a9226ea2fac99f0a922e8a2d6c12115d515fe2a4854713b10a8e4fc85491a29066e4b58549152504a636585171c55))) (q (ReplayFast.packedGroup 6 0x18743158a1c864302b419080ad081216bc585823d0ce61c94aa0877389ba2e3a392d541175519ce135912f0ace2b322d7c5af0641102620480ad0641162e9418dfc881319cc11e80ad0a4e2c94392858b04d610242ec89a3133d102643484088e4b149c592823d04d62c2c4c48adf16ce2c42339c0ad0b5f2ecc6068b0d1671162eaa08b8e88131b84aa0900086432894556954114750abe0aa850084b328945569393147502b636e8321015a0bec204859f02ea19a472585af295e461c2e682af02420dd41c083490e4201a435b80bd0c8e1f5c27d91c704b2057c3b943498242371a157c321015a0bec204859f224205d41ff86691c9616bc1a4836b015a0c8417d84090b5e087c2cf912102ea0ffc71a8669295e392c8c386d90fde51a432e858b0e2248fc49f826f09e60abc350957512fa194c540458b8db217341c091fd0ce6324c47c8e010ee6162a339d1fd0db20b0c17893530b17030c6f38c6d127d0d2647a86d90a4e087413786730e4a480c161893f0e2a2bbc7c68a330692162c6d0825b130a4fb2392cc9310be3802339c2f104b6373a2d7c59f02ea0ffc8908a3488130bec4b5821f28421c942d787850ce60dac289840902422f9c38a8c168ce7144c3ce8409024219cc280479d854e24ea339c51308120dbc38c440996a219cc20486e08f0b1b0c40885fb22f61a7c3658a91163e513c5cd47258532087c19080ad05f6167ca1086e510e61f9436c870505fa46842778e3528d21c942e487130e2e1e1415387ee8f0b149c2808121024626940bb872d0ce623c416f940e8e4b1c148d784f30e4a0dbc153871984161c62392c2eb139205dc396878705be247c26d8f6b2072067c11b89648e3321c40e046a18186379c636456185c628521f5c65d16210bee17d924107d50bee36e80ad07d6158439082fb0cd20dd431f871885f71b742b0821f07d64fbc370886905f6532436194210c9b4fd440c42fb85f60a9a2b0c3eb0dba158217dca3f08220ffc17d83028ac3082c09087830a4e14042b088710cd229b22b0c56129863e322ffc0d522d5047e08f92128b5f1bfc95345a18e021bfc9bc943888131b0c43589c51132272a1f5c21f0d860fac20493ef0dc221a42d08e350bf620cc2ff45a18ca216bc20285a088130fac28980ad043e4fbc37088730fca1a84204840525161aec71a81750b9217ec39687130c9910261f586a1043e4fbc39284090dfe2d442fd4725a7de1b84437884310d21b0c95386ff2ac217ec4e489e900ca282a350c6510b5e1014a2d928a8b5f1974329840999aa146465143eb843e1b9443485af07d6102435093cd16991a8620286510b4316842e444098b5e087c3728869108e4fbc32e86a10dfe1024a3446a1950e38d49fb45af815a087c37288730fca0fac202852325161aec9f78e3502ea1724a1087131c5616bc326d2b502ed0fae10f86e510de210c1f58cf719ae33cc0328ca687d7087c37288690d864b0cab083ea8c174dbc65645ff90da275a2d7c72d296e26622abc6ff1a1d0f8e329865d19a90ef62739258867f13a456a8eb686030dcc1a58724840709bc1a440ad815a490410142e78d764ddc27f4203815a25ac056832105ce0e2c6ae821f06960c0433493ef04064ce2180c52b235210142ab85c90246046c35e86af0b460c041f1813f08d90c0635d86b50d410b9e056832105ce144c202927713060d2c1808713114e13e4124871725a50c062d785c88407532436193cd04050b9e056840513063574190821f069614ac93b828b05ce4f343ce42e78cd216bc0ba428ba71a492c19f4203a8422062056c20306421b74145866905ce4dacaba83bd0c9a492c31f838b230e0d2c056428b86020dac101871f0602144c6c1858711da163a101c3010a260c8414585ff120a080c09082091b5a0cca2ffc3010a260c841d6c34b02420824913946702d90a2e19086dd051619a41b882c312ae4cdc2cf860b26990daea2f8785197d0a2e19086dd0532080c1a5870505fa4e34145911123410c061b5830106421b741d6866905ce24149b595750bfd1936334936b05ce55d41de863f26ad17fe1a58121041229dc6bd8162875b0dac6ae8321054e0dcc1a58121041206ec0e08d7b0bfd0e3605e83ad0c8d0dae180832106d6167c1c682e702ea55d41dec6690b3e05d436c912107fe28d447a91fd295e4d4c1de438d864219341b5c3210dba0e34334936b0c7e10448c394d50d5e0a741b5892a871b0c846ae821f28424f34451938d052e24e4013838d03110cfe9a1833e8f3b5324a108e2b0d924f9426e8d308b5f243c0564301864216bc36c897914d224148fe83008ee71edc3d287d70f3a1eb404287730966222a180c34b040604841048301031e0cca534c32112f229a4153829892f30c842d7859f12f219a41b882c302ea182e700805107fe28d48fe86d90186379c8af860a946b1c1414a91ec93b31c7c94f4979864216bc326c21f0c9a53246ae9421279a51a2326c6d905fa0e2c9c689391bd219322d7c6dd146a16bc48289d88b5f16bc51a86dd064229a4153863f14d61c4c9b5897906e635eca3b4a6b946a0dcc2d7872494d300441c58298946b0c8436e8a3512af255c4ec4a4b89b633ca51acd5d0dba50842d78321043e0a2c9e688a28e33171435a871892af255c357863f230d228ea6493ef1c55) (q (ReplayFast.packedGroup 6 0x2c1e5bf8c1918492c06126824b00592bde0798d6495e300140384aefa0ee14147cd428581ae01da141ceef05060a34142905485073b341418ec295bf018404284bb24a1034e10c80d304f65522307c3130c1e0fc2493c9272af22dac11b8aec95b731dc0654ad58c62461a4fdc4fb0a0213c44fd4903920613fa18cc3e7063126f64de8d0a95a3145c88345b98cb616e2564d2bf10c12ae633391b6949b08ec5264a93872602f2183c30722bd24863638920950f04845b4820b038129f6090946a94db148c7344a6b9b0a46e2534c49d22720c4a52dc5e9244128fe1188a3384ee02b250cc2310eea02b224dc49b07e9226e259849310f50d8e1b191ca898348748fc850b09823ad416044e9913613a450c827b15aa141c74a4a199d6e141c74944e989d20a1c1408f90913728cc2838f9311363a5a297cf170a5d16362c684d48b4f169c50c82df14b5169e1719388805700ac2d386831abd28f6a6692fc89fb1cf427e4a3395aa40d24eac6d713a928866c390be85f70bec50bc40b2a612856927830e937f19fc2b2877d137d11e6268847894170b8c16f8a1c8b1b13342c64a039bfe408434890029117168c4eb928a84e7168c0908530826b4b8416140938c7e5354139866929c6275c016811b026a082404992228d5f14a48cb45c589f20ffc4a542738c7e5354334824d0b8a09cc357888b05391046334824d08224daa2d1c6690b46092c2e449d78d76448439e421d8a4e087439e83ff09f1272e090840b28d524069658900938b4b8c8d684a6936f1b5c48249ad8a92347a4d2c9a50b4654e24d2c41f129639fa4d1c727015926663658b94931315943638a731cc9260e558863b207925e617589788e3351045b4871892f329bc320903c92cb49544e1428b87160a2c36c90f89287510466f49058e36444a1a0c23f270504de3e2852d0dae1be431e85a50e2a1c343898dd527be140435f84ef120a04dc4a1801d04de0d0451a8394928713c435f873d1286014402582c325c205b24abcbb9047e2ee41228a20928b1c4c38b83ca84cb0bf41c58e8904c924fe362911692770914402c6c51009249e2d48a16921f3efc2574905960205a2478c1e50add237654987369147330c80840938242024a445c38b1e8521b691589268e33148ca2c81210e31026e04d9160908351042d64837802e19ce30e8672900b204495d89c08ce702e4339955d017219cc04a82988ce7029c1188673100a20dc32d8d67225120de330917d2251201634e86a724d119ce3398513014e08c405c865b20021b8443488391bba16ea339c0a70462552c33947a180564aca339c0a70462210437245f584a2029a2c7d0df0bb641ca23fc52b233e1e5a05cc0170c3a02e20c0c4010f42148c94591590b1e56a490f84a88173060405c85f50caa1bfc80a88368303189405c86550dfe1c7c23f87490302195437f8837136e19cc36693f30a9226b20c0d001030111fe23f85f58172400432a86ff030317d42fd40b98c4a20143358a0d030202e469a865b0a9a21b20c0d41f189e060469a86e10a9a222a0c0d163030205cc69248058b522ee4a0495411876288223fc80508fe5542402d54115bd066e0cd854d27e118962d4861d0c4a03ec118954a8c4b2014312880516921b3407d82310dc221064348839269e2ee2312c625145d201607d82310cc2386c89f866101f608c442084be81f702b440280fb19dd201607d80ad100a02b407d88a30272197468586cb296217ea1f6c4070a0103ee07d865b07da2e3a07dc0fb0a8e153c4fa48418a9e267a07dc8a3027219843618e350bf621e436588411a1e03ec67f46738dc2482c2ca867291570dfc1f4945728d120de1bf8833106e51a2451c0a7002d0dfe361837f0d3a1a6c92e4205840a149c4f5926e91173bc4434486da2fa38d42fd48339cda1a6c351935c8fdf102c493457f8a8a15fa3ced1a72389181e295860683fb0dd45e441a78a92069a026c04d03f90d9e8e783668f0b1b1c46e4725839a46522d7c1512385061e07f81868777154c78f43ad838203fca5d426b84d622aa11ec517158104a617a82f71479029e10f823d015a029c09483ad150a251467b43ad87760eb426e8aa4875b08fc1d6859522521b2c26e8d06875b137469a412999de52c469793cb077604a2053c0a7015a0eb42d7467390d2219c1f48e388b5f19cc11e80ad0cb630ec542926312ea2ad42a78ead1cda51a41f4811122b216ba339c0a7015a2ab41d680ad19de0eeca58896f26be49aa1f6cc3b150904a60948d0a875b29f42d6423d971e08f426e8baa847b08f40568bb314762e3c38f820f177248e4312920b24ce0fb44348b7f10422e6ca76855326210ace38f92f307160aca190c129173508f65c7899f0a9e02b45d98661147618947fe92390bf5029e0568321014e08f458581392a820eb22d7c51309f613bc28084130096368a1d6cc3b144908f60568321014e2c2c09c8a3b171e08f41d68bab0a9612fe1358a030bf50eb698f80ad0642029c09c8a3b047a09ac5c78b0b0d86267c2a791530a9e09ac2da869d24d5029e19080ad16162ecc5568b39046e029c25f93cb1ada144c1d644bfa63e029e0568b3917662ab411b8b0b12de029c69792eb1ad9029e056832124362ce45d98aad046e029c1a58f2e814f12fc4ec80a6864302b485a83208813) (ReplayFast.packedGroup 6 0x3d9221dc0c308761fc483684470ffd1fc621d843114b610ec061906f0fe21ffe70490628ff706746dd94f08fe3112476080eb0c031a44829443b886203344c3906501d6038c0748061096a10cc21d90531e6a3fec831906d01021804930803b20de0b243f8403b80764a9483547f1a60e071c3ebc14d1f3100ee0748ffb039600ea323c0c30922125c97f90668c03012c19b849720ce0f643008646866f160c0ab8f648077012c0718f35010203a47fd80eb20a612d403080cd0076419c1ec8157029a3d947cc819d01e618043a8874d0ea648a406e87930ec20b0483081f306220cdc83546018c0222c42e09024807712d403080e31e6a125c0748ffb01d6414c06687d7204a00ec74382a10ea61dac3c992a520d615dc16c81fa8faf170429686408f7306440ca83b51fb11eb67bc8fd88f4b494c743829f0ef745cc81246b99afe3b0235ac08d032248c2323c4f71ec9180620984f70922160c7b243fd8d8a398a16dc2db046e1c2443483fd10e5172609c95408a234d940df435da56e1ee493882f706ea2434168835d229e05bc0f78fb686f30de428845c38de24272265c7f10c05107e12882eb2079100e11b82db0e12214c42d83fd8f521eec3f282ab289e0c3c97782f91d5d0e063ef93fa858b1b5437941438ca621f2017c6b5077e19a4017841f230e170c201814324b63efc3db86970edd050e38881432aee48020a1c6b50d5a1dbc0a1847522de123c45c84cb087618046e087fa828702f490492150c8d00be334802f0b820ad4257402f8e0a47f41df8fd30ab61c4435c86b50d5a1adc2488669053e172420183fd070254743d287ad00be00bc161877b26a600ec98781430ff6074459a402f8e0a47f43d6805f092200bc04b82b1017a1f5c3db84b301c20b1434887fb12ba1ed43ea87f507aa0f940e887fe910f027c54345118a22044495b87b924e20d62288c09f06ea450c0df81ef0a21220606b8d728b93172438786c0904b50ec41b95868eb7194c32e8ca28d1713a44be452f8a5e3ee22fcd20f219217fc7a440a5814a063226cc1951e910fae370886b0d8617ec39a83ea88f311e4a9a44aba492093a092c1250e7910fe4fe843e88f310fca9989fd159510fe5559533166d0d0e64d8b3886471b54a2e42a58e164ec42fd42658dae1c741a68265232d0a362cf86310daa46c4a25412985b604a20fec2dd02510766382923e839f087caa84137847e091c3d5917b106a513c3538f2a825308dc152875b276900ae281850b1f890096296802508f22c440f7802b17f618d4ab284270e261c54280834302b63d041f4840725c24ac49e68129044204d2094d4c90aca2c2c0ec86c50e161f0409b8a73032e4ccc0948887124e0c2209bc6c5105220f41288393026e2b94999823b11fa3aec146903a826f09448258887124d00ae23c856509e20094a69852d162213bc35f86bb0d6e1ac401581fd245e13545db8137160a051c0ad81cf137a561c4ed8cc4839f2edc91792e1053e15940e78231266a357c191868b095610fc4ed44ab94e608fc4d541cfa5c253242b281cf14e6244430f865b0456159c1f485351369073e5db81cf1ca210fc4ed8f751dda3d2c7a28fe8887f10fc4e389df2af614547ac8fef132d04de1a7813683cf10f457841cf9ec240ec799904b1fae413c0708081039e0b1c1af8061096a51820ecc39305d615944de95870a824252015c299004b11e42968b110d761adc3588025069e109c2d7813702d233ac15381e7245e00ac14b40258a5a13c435f802512720db451e816f03b206240c8943f122e0a548da84d925aa12aa26cc6bb0d62109431a8600895714b45888dd10d620fa423c84ef0d7613942d784131b0a015c13884ab27b60a7c26c8af50aca244476a88751e79136626c8a751c6a0b8c6298b610bf2315a26cc4d9104a0b8c4408ead15412096496851522a1136626c88250a2a25f4533482598c631c45768b6489b3319c643882518f512ae2b289bd198a12ac26c8b21155a25f41718515190924e6012847909de1aec153922f1272357a2a0ca0b14c112ae76a84512145009623c852d0d7e1adc3588541004a12ac34540258d7e2fec38a8501080e1cf494a907b291a0094153468b994e137465f4541962211e42968a6b0a821a2c36286c7131214545ca4a6b8d7e1adc35884ab87ce4a546f384ab016a0852345c431160a056c277944908f214b458884e50a1e08ac30685eb227a0fa4535892d0d16150428a866f252a379c10a836f037e05bc5928b219642334a2a0c431160a2c4429684ef289211e433786bf16920db451e816f168e26f46718d130a8234aa5a3c52d08f213bc2189449160a056c287822b07d218343378b4719523412582c52d09e216bc5824b4982b6094468c868a968f14b423c843109de51243378b1109e24a546f3813b042a50fc209804b00ae2c14287913d0c1a17ac49684e919522a82592cca9177208fc54744d98d8a1b1c5d284d9170d24b64be89aa8d1724b422884391d6d11e648486b1222a1aec345933508f12c8e32d958684071afc3588202964334246b08cfa8bf3151c41285f91569209623e882522352bb6576823f14cd2bb68988c9494c3298416e8aec962314b40f6c4ef0d621aec3ce8631289613c435f86b70de6140438981ed258d2c360748dde961339bc739827b1ce1)))) (q (q (ReplayFast.packedGroup 6 0x3764873808f20c6098c83340e58182030c4738f3501d208a476040538182030c4738f3501d23b0401880ed04b641ac00086b30d7e10ec7078101035a3f640e8805301ca088c4a883cd020e461412a824f0b52170414f9063093a37643ab83f0820f000406080c311ce3cd404080e91d8200c4076905304b641ac25b843b2be60b1c19a906081cb030406188e71e6a02040748ec1006203b4829825b20d612dc21d80cd1992409448a95f305421d0c164926120de439c047867d20cd014e07690530182030c4738f3501d23b0421d805300aa33248129063122a0a8497d8dd881b312749d28d9a812f07240e39061020e3e6201dc5070abd00366e28fd88013000435e86b30d7e0a7c1b3400180123cd4073905301ca4a9400040098076030c000800d1ff623b482980091d8210ec3bd925280eb12cc833403b8922000424b9067093a4514831400d80123b0401880010876110c3a19261001a418c12e80d8801b002476080310876110c3a19261018212746cd8583088d0026004906501d6414c348869720de41b42308a5a8013038c79a800d20d2000401d906304ba12d40748ffb01c63cd40069069087636cc4058809249a49842c18f6500ea002420d807b8a0e04fc7cc407581c63cd407480d91ff500ee0748ffb01c63cd421d849d007a36cc40587ed21ed0036000800d20ca01d479a807b0076418c24e8096807701ec23280eb20a60034832869120de1a5c01d906c812f03a47fd84b5087603348b2857109c62024930833680f701d4006906500023cd476084b508760334114880b012e418c03d84e304bb124424b914520cd036606680c10b06111c04640979afe1d0c3f58031093a43da03ac001001a01d483180e720a6383c348869720de41b46d584f30bc101d6073905301c63b0483284b5019a030c6f785cd0d221a04837400d8002030c707800d20da01d479a80e701231a5c82940759c1e030c000800d20da3ddc03a905301d63b04325868d20de1a14831849d000210ec0668e0f0be656a483384b309c601ee2b8916480eb000470780c300ea003622e85ed1b4900060618e0f20d600042bb85731ff641a40769053001a419403a845d14b610b496e85e280eb1a5c836400da0d6137406080c30aee3fec4738f3501da414c3bd80c1018615dc7fd88e71e6a03a4760803100b603b4829857320d212dc21d80cd109e1d44926927f04ba245404b82d70ed61564269842120c617342e084630c79000683584b70876000483280751e6a00347fd80e901da3b04829803100f6419c24b87ff0bfe0b4c6b4407b81d23b0401880ed096e10ec066807b09c635a44048cc924c2213c14f917280f7030c248849d012100360408061096e10ec06680c300f6003440386b881234bfc831407b80f612dc21d86b51d8203ac82982c720c21fc44058809249a1424930809120ce0f5424b88ad07ca142c7ec8f9906ca35ea048c0cd0cfa3a1c812822122e60a7414f836501b2024233ec491093a19f23f8c43b019a030c35cc4e30922125c24590668d6b01ec25b843b019a08a440584e30922125c24e90670cfb3c3c831407b896e10ec066906f0d22414c0758ec100f6419c24b84e30c9708a4405407ba0de1a4482980eb01da018403d869120a603ac76084b708760334061867914d2418c114880b08ab138c131c49125fd08a621d927f1afd01ee7fd8081087600343a086b880eb0004832906b01ce414c03a807b01cb1a44837407ba0ce039c0718ec100f64c2c04bcec11992098c812407b8e8247e403d91ba80eb039c82984b70876033403a87410e9647e4407809709c61a441e684911ee641ba03ac4b708760334061807509c61244245409781ce414c348906f01c63b0442c807b8b9a4c1203ac0e51ff6038c760843b019a202c926800301ce414c0718ec101860b24837807509120f3433e885880eb039c0718ec1012e128c8b99063199201d2000d06b000201ec8b790668317124424340d9832a3f6203dc4b7087601ec405880924fe1fb4284926101b2414c07380eb0d723cd206cc43b058e0b24830906f01b23cd40c59063021609741148ec0831712046cd85390322062c7ec425d9b1a245206cc43b01c63b0412e80d920d90976837843b0c1a042c8318037092601d41e88d8b07e20a1c325407b88760334271849709263cd483180e720a60b2442d4001a0d6000479a80e301ce0394760905304ba1a4434b807b20de41b4833810b1136418a12ecec11ff610ec066800380b6202c403927f001a000c038407b8d221a5c837845520d9000683584b70876033404080011f3201740ea867b0fe101ce2488497090e419a000c08120d612dc21d80cd018600047fd80e904ba3b04829805b006201cc442807b1fb2418435a8d69093a418c348885b8d2e41bc085906c8d6b0414760803120a610ec0668d8d1afe1d0c93086b50d22216a039c031087603343a0880700e6138c3488d8d10b71274837810b20c51ffe760803100b6020425b843b019a125c2ff84e31ad20a7c4038cc9110a01ec90b8fd906ca4182000c08120d612dc21d87ff001a016c0008ec101d6414c42d90670bfe1dee14f82a10ef5216e02d8ec100fa20ba3ffc43b019a1fc63a0880709c6127424b906320ce20bc22d95151d8110ee0618431087641a4222843920c6361c83244478f72) (q (ReplayFast.packedGroup 6 0x3e6403dc13d0b1207a48d1405380a6418c1149069000201ec218844b020101ee093807320ca014c11480e51c1e01ec07e8ec109f21ac435f85891aba133426a84610c86024483640fd845201ac0b5407b80a6418c000807b20d6077c0a88ec104fe12e4071c98520dd01ee03d8fd9045241a407285710a0a0e3c7b4407b835a01ec114858901c901ee029822902423ef427c407380a6418c1149069024203942b8843509f2040c0398f990a0e546440b921d098225ec3d6906a80e70394029822920c641a421a81210ae2000409e93431ff63f6409f8ec1006e035c03887430e8e1fac3c990f710ee124412e405380e608a4090800101c600a41ec923d20ce380479a849700a601ec76040e3a0ca08a48348439024203942b8800100f63b0406d80e3101649fc3fe82851afe54ac2908f35204a1b741c385c108021902071c0db045241a421c84b501ca15c40d284e31e6a124408d407ba0ca08a48348439096a03942b8807b195e14742338401102e41b48fc88ad0842419c78785d280e708a483483d700e63b0422d813f1f32098c14d8cae80e703f479a80e300e6014e114906908a235fc3a5880f0e8e1e4c3a19261019e0484072857109c612dc8358f790f4a3f64829887700a63fea07ec22920d2048400091bd01fa3b0406d8451034a202c93f952b056a409207ec0550002116c03f40e387ae08a4834812101ca15c400080f101fa03fc7cc8fd9039a038c79a8387032a098c0968779101e0694aba8ec0834b04840008387045241a4072857101b6114403a41958862116c22c8ec120da036c03a880b24fe01dc0d2820c81c703f47cc80ff1fb20f5c114906900020d84218845b08b23b048368d7f01c61d040ca921d1ff63da483581df06c71334065436181fa3e6407f8fd9039a03c4114906901ca15c4131812d2452456c3c8874710ee3fec0a88ec108a235fa13fc12101ca15c413f95430a1a21ea03ac491094601d42714337839a48740b8867b183647a41c1831106aa0e4483040e38062114c1728491092e419c78780e2866b116c6d042e59afe033c6de42d58f1a0b540fd42d7a3f2487420d801302590b4e22c906c8007072c06f880b101a000c93f87931afe01dca9588eb1e6a0b54812925b20a50a16760927f1afe01dc79a81a5230909fe0008491093a09761c38f34834b4bb413f4101a14e3b02072c111045241a4072828520ca04047cc829b05a63b0406d825d07ae0b5c090816b16f227340f782630a3a205c40d921d0e8e25ec6bf952b0f120692131c50504c50b5e142906504ba0f5c114906901ca15cc131cd9f20d509761698ec1045241a4072828520ca418c12e95430e96203c44d826285a7039400090a685370004222845120c63b0402a807e820308a4834810108a204fc7604101845241a40728100850b08a4834843901ca32bc2838f99020304f47fd857d197d0396114906901ca0a14831829b20ca11b403d81008537118476095430e96203c12e889b20ce4b8c24385e9092241bc25c887a820308a4142906301ca10c4834810120ca118476095430e8e206c12e851c82030a148318431045241a420a84d308da1fdc40d851d0afa0402142c0e5086208a48348001080213d41fb846708b23b04832811b1e6a4f641c3411b9afe1d2c407811b0a06141c8358f99027a3fec6d984972912419a08dcd7f0e8e206c083851d20ce15cca44906a81cb41b4114906901ca41942358471080a054409f8ffb1f3215f42838d010c422a22072c22902361e7437c80e50cd9046e090811b024641b411481110002383414289a5080a24ac1c38487279a11cc27c83f9043e5084742813f126a2e349c78bea850b0484836822920d2039423981511ff615f4142916f1b6e12a2142cd99090e3a146738ce302721892072c12120da08a4000840109ea0fdc700845b1e6a03942188ec11afe1d2c4078747103603543cb90691c1a383c21282ff050a41ac25b85730a42138c3128693093e30045d38ba4850b45244f5425d8afa15cc7fd917120d508a6295825d092208a212ec4f720c609740ab8ec1006e550c3a187eb21ee0fbc83283d104c720bc833425d8892055c760422989ee418c114906502ae20bc760906704b7112401b822daa86124c1e890f4845313dc831800108660f3c0908157070e3b0479a80372a86127487a42238efa20dc4de4107888236a46bf410182a23fea076cec10106383c07683ab0772418482982c72be6461466485c11b1103b600084a505724912073c67920dd0396abf80e38d1a41ba06cc29f0bfd023e0a48f9880a712e425b906f124641aa004c49d0bcd00060298f3501c63b0402d80e720a6096c83580091ff6072c2bb84b7000210ec06680c1011e0a7c15a8cc9050a0b943a0874720c21e4c1b181fb1fb20b64442408f80a63cd40718ec100b6039c829825b20d600247fd81cb0aee12dc00086bd0d661afc066822d05360d9c1b08fd920c2020c2f7405384b641ac0048ffb039615dc25b843b019a023c271880d0f2607d40298f6500123fec06087b8811f1274323906280a7096c83580091ff615dc25b843b019a00e40ce80d920c6191c9d2808c8013096c8358001018603044738f3500a63d94072877f011e0a7c0048fd903a208b414d819901ea35aa047c0e50ea2030406188e71e6a03a47608031019a) (ReplayFast.packedGroup 6 0x10cc25a80691ff6037c248906b01b2072c2bb81f509c606444058003249a02bc760410181e201148318433096a01a47fd80df0922014c7b284c920d603640e5857703ea138c0c88193100e3f6426093431f3103c60348ffb00a63d9400080df01e20324264906b01b2072c2bb81f50322064c0518fd900360622078d4a100d23fec06f800120d6072c2bb80d903ea0644051801f09110366022906300521e4493f95431d820364144906481b30114831879124fe550c760924d20d602be07e84d2811f01148318431086620bc8324069831600a404780290126011483180691d82550c3a0921d00020b0415f906a8127014c7b280f3011d01a60ae8028808b00a40298f65008a3cd4096906500ae03540ce8ffb02ba3b044c38af10e8205247cc84c1066241aa022c0290a560004251924500a2028c70783d9076601a40298f65008a3b040198191005204b4832843d01b601c43a0874323f2475408c80f1002603cc07a802d10b23e647ec94d50b9a078409d86eb0f2a024c390404580a20004014846500fd00a60818f35008a00a483184a3090d00a6080819101b200a47ec80af20d607440298f6501ea41a48ef8765243a24c47cc8429040104060818f3502d20362022c1031e6a036402280af20d641a40298f6500024194281810101461244251906309a6551c3524101815e41ac83490650a0603640298f6500523f6407a81031e6a06440809063094606942b98caf08ce41b478785d30c0a356c68140d9815e41ac23a80d8840305147fd40af80a6040c79a94012326018e02984fa8053018c83580af032200a2057d06902063cd4031906b09924c0483180531eca02bc7cc80f323be1d948fc88df031745bc83240af82063cd4031906b113a06bc7fd84c92602418c83480af0922452c22280531eca01041e683df07de419408dc7ed101636ca057c063294241aa031c1031e6a41a423a80531eca15cc031818b035e3fec0e580af01be07d43c892290ffa24c47cc81e10402418c25181a502361222100c0df0ae6072c0fa87910ffa11d400084450236032a0c5c1031e6a11d406c816980a650046cc406382063cd423a80d9008a41a42b984b700a63d9400081911b3212442519063008211140b484e3101649343f687fd075e0fbc1fa852120ca0f3405c84c700c623d46e1416982063cd40c8847501b2495409ec0e1021f0ac482940d99d82036c06c40af8aea0f341ec83df20c6419421a8503015d040e08181e71ff5040e0298f6502063f640cc8056820711d4081818b20d6043c83284c900ae064444e914904023e62087c4750206062c8358ec100a6043c7ec8057032222740b4410f80a63d940cc810f0279040e8b7810284530004ad0420d926245741d74103a0ca41a40298f6500ae06440cc8fd9028a3e64100842320d615cc081420180a63d942b8810320d600a67bc80292295040e25a81d50205079e0298f65035b067402b418b9d82033c06c417b899a45b206cd06920ce014c7b28ec1006611442b984b700e21d043a3874b23f2206c40784e30922046c06c9063075e121c832411b8ae6419c26390650a06147206cd0690ae63b0422884b700a63d9401980710e96203c22a400d9d8241a422880531eca00cc0388741243a24c47cc800d105615cc25b80d920ca140c2ae40d981220b4a006c0531eca076c0f0800d1ff502366c28a7e80af062c08d805701b23b040bd808d230a0d1c14f9308811b0364760818b0236015c0298f65011a03d47ec80f31f3217040d68875053e094a0d6cec100ae383c218898708a20f5c834842b22ce13cc4a3417b81b2062c0bd829f035a10c44c383d71b06457a0d6c0d91d82062c08d805700a63d9404680f100720b9424b90670442242a06cc18b0236015c0298f65011a03cc7cc80f51fb2078401c800113de41b403f8145086211947fd90690afa1a3434b906f20a60c9483380d905d9046e000902502360a7c15082ed20a5046e06a80531eca00e40458751249a06b4836818b0236012c04680f31f32004c000807f028a10c4232845b1ff641a4832857d1bc612d420e81c90396174c83087b520d506b608d818b0002377a08dc11b03ce05ee76080531eca02340798f9901ea3f640c5808710ea10c44c3845107ae41a4215915f22ce052436c8d8325aa37a41ba81c0811b014c7b28039011a41a40bd81a5035a3b043b38d7e83cf0a7c00082ed023506b60c580012b42062c046906902f606940298f65007241940d6849102321db440e914520d6140c2b9851c835b03540298f65007236520d2c439021e41920bdc0d500a63d9401c9067092e3652046c0d500a63d9401c808d1d8205ec8338d4b23dd05ee0468ec1031603540298f650072021c09690650ece079a046c0d500a63d940ae8ffb029a3e640d29067011a00e440a408d81aa15c42bb906b099215ac7ec84dd00a63d9401c8001011a05ec88c9060834b125c757418b80a63d9401c90631b7e366c76087510ed206942229069031604620d2d06300a600247b2418b80a63d9407987d68013366c3a8876901aa477c0098008827b014c7b2803903160b92096c457105d046e760902520a63324100410381e61612080c3af293e477a07fc0f3058103f6281850b0fae41a2048c0010d1a35648374073aa86143444d405381ca08a4039906500a6))) (q (ReplayFast.packedGroup 6 0x3b02030c0291ff6000c83380531eca00cc06d807300e2418c3a5880f09c6124424b8c931e6901660148ffb0292010202bc0291ff601040a480591d8206440148ffb20ca41a4281906b00c2082c83280571e6a0144047906280c34194834850320d6016476080291ff6082c83290690882018c020810900a63d94019819100523fec001906720ca0f54030808500ae3cd40d78fd901ea036c047807120c61d041ed8723042e00b202cc0291ff60514020d06500523fec7cc804100b2141c0ae906880b301047cc800320ce419402c88ad00523fec0ae843920d101660298f650fee456caa9897b2a8a0c447ec8e1720c101067cc90650006419c0298f651d8200cc020898700b222b2020cec100823e64832850b0a0e41ac834898700523fec2c081df00a63d94019800320ce41941ea84bb01b601c43a091f90fce545c03a8482811f00a47fd81df0006419c25d954301b61d046f787e71b1601d633892a320dd01060208f9880b31fdc98a915b0e960e14a5540418922000c83380291ff6000424b84931e6a418c0288c93248a22bc0c88fd9027a07340298f6501e641940148ffb0006419c02087712452481456f817d0a7241ac0ef88e709a241bc164810e808307340298f6501e6000c8339065097601840148ffb010a52ac160850720d641a40ef815d1d82261c019807101da0cdc3a0402983ce3cd4020802900b62142014c0290aee037c0019067097a072c04280531eca01d49288d73245206440c98fd903ce3cd402c906326863e6406c906f0d2223e4829407580b2418c02080751f3202bc04791bf20de0b2406e9052811f419404b89870872023a04bc00320ce0f5493f924d01be014c7b280bf012e502c76040af805215dc06f81cb00a63d943c880af03e901d6014857701be072c000807520a6037483780d924521e448e840d980a63d94079805920c6010406c802881bb079c79a805920c601440008e0f059e418491982b1094a0ea417740758d2201d483740d9858246fc832407580a63d94079805920c600a42bb80df03961a5c16c906d03f6042c3c8906524520b0202cc04103ce3cd401485770006419c0398850808300a42bb80df0006419c25e80531eca10c402c906300820f4424988ee80b301d4832843103ce3cd401485770396014c7b2800108b63b0402c819501b101d621881e71e6a00a42bb80df0396000c833800107aa038c83180dd20d2140c05f87f7249a1e4c40580751b25038e001906707aa00a42bb80df097a124c03984e31d82202c04b924d017d037621881e71e6a00a42bb80df039600042328463050a1e44405807503e903660c88e0081971264448409781fa00a2047c14d20d10166019844325023f6a014c00320ce12cc02c906f005241ac0f78053000226140f4816680b301640f38f3480b300a48358059011e418416781c90006419c04280531eca025c760805b0066035c8e08442812f025c831808f20c20b3c014906920d60cd483280610392000c83380850002037c2be86d11ae6203c03ac19100ea3802057c19103264d0c7ec40978052014c93d408f805241a4835800320ce014c7b2800103ce037c2be8f350f6a41bc0478ec1006601cc228844320c61d2c3488051101e414c03a9232811f00a4834906b0006419c0298f65011e419404b90630926046c0574097800241ac3da906f0d1a41b42338096815f124c352409783ce025a047c00103d60d8a02cd0690862111421c90631b424192014d06b0052023c02c81e7130e025e7df8f3480b3014c7b2906b01b23b0401980d700e21d040b8921d0006419c01490650976018404280591f3203cc0e3812b0cf6032c0f281eb1fb241841c1875c80b341ac05781e71e6a01440478caf00524194001906709760f540298f6501b23b0401980d700e21d048fc841d0d9e018428980850002382c7068e0f03d2032c0e2809703923f64830810522ce1ed419d906f07ba175401682170e4603dc07c86ab00b1032e001906709760f548fc841d00c20214000867b0196134407340d9815e023c0009574815f1594831800320ce00a483284bb00a63d942b880df092601cc2718ec11012203493087930b063cd47e58191029a14ec7cc408f8aca014c7b2808f20c60104218800320ce00a483283d5097615c406f849300e6138c760880b08d249343f6860f20d9023e218800320ce00a483283d50976018404280531eca000423284631d8241b406f803300e20a143a0877f23f2487420e85d30f6a41840e480dd130a07940f48fd91f3203d40c9875d29f634e4095406980021a3407140298006419c7bb906307a2037c24980290862117c22e8ec120da011647f85b1204a1a5c6619052805313348af83e100a63ddc27f400380a63d940348ffb000606b479a400380d23fec06c906b03960364057819101e201a47fd80d920d615dc25b804520ca037c2488029011e20bc271845f00063b0206cc04502f64192057c0691ff6037c83580d90aee07d2022c0691ff603c424880531eca01148318e0b1c1a040c7ec808301ea07140c98117025a02bc0808001019607ac83082c720a60ac452c8296825b014c034810301e2011491b81bb06de0a6208bc433096a0f3c03080df008219ec92891f51ae61d943f4924d0af6045c1f88313046a16e2081c10111e202be078804520c6) (q (ReplayFast.packedGroup 6 0x16482c8fa50652071c6d890492122002c2fb4059a43a47e433785cd2a2e56047d383d90e8a252a01ac7b703de17342898251205e05ac0b68ecb006a035c22181c30e8200048fc85eb0be2423c842918f098610742818def079a422c841812313d613d44a3405783de144c12883110d9a0d4c370902f02da3b2c43989270222016c01a80d708861f94062927f073e28dc56388d90392197c2fb89ec80a7011432084310c7617342a0825105d6119c2308053205e420c84280430bca0c4c1e78f390fe635f4a334053808a190423380410a260aba022c0410a8200a4006825105d640f48468e37124e0d4c188805300b2011402e8fa900c2055402b8f6c80c30944846805d03de144c758816504de04848da80fa80bb0cbc0a58eb080af08e40f785cd0a264dc409380f30ec205943b8877700d647548e6805d00c21b8402b886f158e4b6c119873905220b2c13640618b9a1b2c030865f162d0186385913710ae1e9c25c80df1cd60a42022c3111c6e4234128903d0a26287451b8abb0486011476b815502963db47d480f30ec21dc48ea8a8b0d9617ec02ec19f023101160f78311211a01ac06b804500de05947d487410222071c90e8db102561b2c17c935c80b30bac0148541211a0d4c1888251207a249c00683a720061f840a9814702b621ac7b68fa91dae1b8401f80f30d9604bc8ad874700b2036c037405980520bac2a0908d2006051c7d48353001a0104128903d124e014c2e6831102b63b5c1d387e110d61b8436581531eda03cc0978777239a09a482e8329212e074c914805d162e08dc45088d901b617da029c251207a014c1d387e110d61b843648b33297e2eb2029c3111c6e42340298ed702aa052c7b68fa90ec2071c914879100b22a9c55d86c90bf6067c6c9405984a240f402c8b33046e2eb202cd08d1dae05547b6814b1f521d843b891d501e6094481e8e370d92015c6fd8f3f1f7e3c24a3340578cbe37340cf85fa80a74234128903d01ae01147d4924b00d63ac482e8aa705d21b2439c404586220cbc195905d28c6425a020c541001a00a412882eb0dca21cc3f28041124e0e9c022863b211a42941a98159029e05841888f6d1f523b5c3b0915b0e8e3c6c9258eb0808b150401482eb008a4234844852b0c8101162a0800d00521b9443987e50082249c1d382eb06a60c4402286411c6e42940ac814f02c23db47d48ed70ec2035c9148791281251a40cf857b0a7501162e686e510e61f941d3886f0e7601143838e371c5e1a64231845d02c212e406f8e271c5237bc6b1404588621b9443987e5074e22240e4837710de1cec96d88690f5214ac02294690d3215ec25c82cf00ae3964029805f11aa4edc459405381be014a02bc0df118e2324029c7631ae6203c3e784e2808b2c2c78491b5080213e40a082028083150412882eb12f214ac81c4029801a4dc4537813906a61024175861d0a82388430e81390c56291c32f80290e161f0412c402984a240bc01485c704a240bc38c8029924a152454a400d801a00a453c8a2280530bac567825108f225e40068df31a7a0104014804480834dc4891402980821884014871912e500a62a48a98801b0944567847912f234f49b8800d00a62b3c1758df300ae00a45658f071445015e5a08ab700ae152409b8ba080af04dc38c899c80a72b3c128847905d625e40068d3d26e22cdc0148041935a1c6450240299be6448a006c2eb04a22b3c23c8979086237cc69e9371008a1c2c01480410fca1e9c3d787c1166e2ec45558d2d123e0a4c155830f09ba07c40064045928627ca020c2eb04a22b3c23c8df31a7a4dc438591550ace00a43f287a70f5e28e45658ba9123e0a4c15581f11b7d00a65328b6f032e3232006c03305c9001e7508fcf05023f42001c3bb09d651f2000c003000241aa001c05720c6001c001906700a6125c79a8051092200a47fd88af1fb2010476080db008a14e4006400180523fec02b90630002001c22c906d03be0242029c0411d82001c21880531eca00cc000805720c6036c038874b101e000c83384b308b241b4022906900523fec271857320d6077c0344057800e10c40298f6500823b040198003045a419a022c0070862010476080010006419c22e845720da418c06d849307a20112003c00320ce001c83180411d821124aa180730e8215c43f3856509023d44835400780823b0400080291ff60f5c8af944909621334837906b000e41a4228857300c21a4410492e120a5001e00083d722be51240148ffb012605248378601000213348358f9903aa010476080db20de032402d80291ff6000c833808500a63d94003874124fe48740b885f715ee418418883b11c2e0e440bf8fd8800f0004266906b1f3207540208ec101b6014c7b2803300b600a47fd940b1b96418416784db1b06001c14f8d531e69010600082290082014c2804041805205747fd4001800200a47fd8041028a261a000c0291ff6010400080db00c5000600190670002419445693150e9600a47fd804100a63d94a0580628003016402080291ff6014c0ed800125b213ea000d06500b241a402080291ff6015c03a81451d821104001906700a63d9401980db00e21d048fc95170b9a12ec03085170002076c10a9197137d01d6832805920d2015c0148ffb0082000c83384bb0ae210e40308063828a) (ReplayFast.packedGroup 6 0x7ae27c84f10d6e1ac4280810b0e6e3c548b783e7009a11ac3a2863a83cf15246928549043e1b2c370886910724d3c11880fb0a26018c1f485010a32079c08588b716ed079e28986cb00c60fa4280821f0dc221a427c84ef10ce16541e98ba32a7a38e452841e383ca144c10f81e30b2a079c2a78549199e4fcc91e80630dc20fa443488670a022e44aa08e3916260f4c61a41e783ca2654a9e896683cb07440f281e713c627942a380611125079e2a78549199e018467d41e583a2144c28c86cb03ca03ec4e4896f0462395c08889690f0e212c93341e580c243820f1c9e70a9233f20edccc50a32342a0eac709162907460e8901483a74f8c66241d186d651049fa41cda02a38d410f933109da53a20e2c1f713660a1c1408f5a8387001c752827b1d4506be3858a290f82553a0d6cc19188906ae01391b4834b1b146ab41a382721b820d0c21f0dc106562c993a9047e184c94240158ca6186400a4137826e4b1a0c9cf0b0159062e41c823f0b6d060636b917682ff18c48bb417d8462044447180ac826b1c4c09a94c280a71b3c029417b880a222a0b8c59f15a9035e7e9870f0e221c348f184ab057a4bc40f192e504aa035ca68416d8caa1cc20b5cb69069105a635b92dc82cf197c71e414f8b4614c20a4c00b041629f45438527139621c2008c20f07160acc00889d905d905061a590cc827b1b0c152413b8caa191209bc631051a46ac33494e282630efc056412f805e1d3a096c6c70e6a08dc98b40ed85c603b2095d3f90355049e09281be8237195c92f41178d9e186c950410f8cb64a22086c10d0cc6091416f82ab0d8e043c187819d03460da2087c7c10f761c2c3ef81a1123d043612286630d8e1eac3d7875922f61f8c1878309123e1a8c0cf870a821710042918181255e46f490f885e82130b7411b8f19289d041632d8621047e0c342dd41038c324232080c231134503f676586f11dad03e611f82e30526008c3d1408f811e2b7207bd1a3045503d6382836f26c20a9a078c631058903b638587e5074e039e0f7901281c7196c362881081bb142c3fd40d99fca136480740d7857600bc94740bf8a9e199440840afaa5e289c5098245148d025e78e8aad167208dc5d940939a3207c4493409188f2411a047ca4d181501d626e8bec80df54e420582e680d32ee4031c21f241501863e1840b0cce149c091923d18ea017625780a126fa129a02cc6cb043e2b4423a917880af0dd404f851080a710642ce85dc808b3b9c140908e808353f4773403b8d8e043201ac21f15f100a632d823f1e0e1a8c7f540158ce20b8c418400d88b246b2005c2eb04a200ec020800d0052002caa08045205e0d4c1888979086240f44c1865b0c2200542dd9033241a215441f845908ce1b2c25c87a7206a3acc518842101b60a3c3fc9315059a47343a5844c802b5504022865b002a166489485b50d9620fc3d78247146100568178353062240f432d80350d3a1b2c2da883f10721e9c429933d002a014a01ad02f06a60c4481e865b0dc21e044378035002a4b6c029c2931461011616f82dd1455010601d800b0cb60034014825105d601040298045205e260c81e83530622015c44790390d3a16640b0920d0f02005475940578cb630ec11e8ac4808b196c022405384a20034014800b0cb600ec020954b157a0b8c4bc871912ee2b0c2a484be808b0b8c58a8abc80832c54508403b9e3a002a01bca3104762b0201ac6e110d220e4817903d0b7644a41a9859906220054759816108c2052c81c8033a06a141c7c940158b9a12e406d8def2a8640d43a085f1240e2174811400b801a00a49b8825105d6150402080450c82002c00a8353062200d47f88153028e056c7ae8f931d6600cc36585170a0e1b8481a887308b21f941d39159190900ce01984312aa6456c3a380db00e100d69b8800d00520114320800b0a82249c1d387df0fc221ac370869b0d3e1b2c01b80351a320d0c1d387df10321c6487040378f7600da00ac54104a20bac8178fff124e0e9c3ef87e10f7621ac370869f0d96005401bc11106162e5200ace2104a240bc28980151a3200d67848b0b2792206200ac25104160162005c0450c8210c431d85cd00821504014800d04a20bac0298057006a0d4c0058eb3006e110c3a0874323f2481c3f5803b1f260cbc0a0832b20463d7481882cb04da0054887903308b2216481a403b8862110c3a187eb0e8248748249581002640d422c83f3206500de01b803320663d7422c8141206a00ec7c9400b801608e450e8243146d002e218803503de1734289800b02ca0cbc195806101ae110c0e1874720aa1e4c0e4851304a20172030c51304a23afc766821903920b2c136879f0f2601766c9819100b339a407d400b81be10c401a81410b9a002c02c805d1d2e3b6476885eb2b02141c75f87770ef208648e693151d1e09b202ec5cd0886070c3a0921d00ba17ac85095811f5501767cb958120b101662e685e90be23b640e1905e801710c401a81410f6e17340058e97038e04c476881ef0be2109475f857d09720b3468c87251bca23c4752400b828210c42e6844303861d043a1927f243a1fac005805d00b217c47038f9720ae36c424d868915f1017626195811bde3e8a02cc4430e861fac3a0921d21323e947c79048801748742e684310386016c0a0851308b2))))) (q (q (q (ReplayFast.packedGroup 6 0x1f2c3dd8055010a194c70f864f129a1a9c47088c11f12513c47d88cd030b1c1417e829513ae468205ac055043e020e01a86e480ab256405a893d0e36015444f893301060214040892909ce069c0f78896816b015444f8229010602140408933120e07c40d384e71251026e362902880ab256411487bd00aa0a9c02a8081120e233447d822d11c1015611e80550aca0214040809b1e9d015602a82390aca08f404180811e52026e494893d0aaa24ca02ac23d04760dd402a8fbb037e020c04081531e49015614a8185047a08ec1ba887f016a48dc058809b00aa04d211dc23b127908f649e809f0477137448e42398f6623da119c55b23c61f22116cf890f9a1d640b342298426256210cc52900c5084e2968062841f16a436e800a8407198c41b81392a822eac10185451745080e5d187010641080632f8ac683f71c1454941f784420b0a0f5d0fb092e3d4a0f3c30f1c290796110802c83c74f1412a41dba1da112478241d3852a0a9a0c9ca6329d60efca15404b8a02012c7be41839bae3442087cd9f099a369c31a8f80820b162c9c9405f80be546a043c18316b500de04380371729021e11f81e480d3143c8d6898080c70d44031919716a6021c0318a3b04c2465c4d0806880c7043c04389a1232e064c031810502462a9420081b589ba2a12031c063021e1c7437d8de10dee1ac48cb84fb02a225141e094292366377a031c12303260bd408783e9010e018c38e86f70d6206d410481d31342043c8d688e883a722a44e98cbf0a9a21848ec865d198a40b465341b58e3a465c30a8e05078a0f041b891e0835706aca8741939aba1c748cb86fb032618dc5ee84e11809064e8cb8c0d010e465c0318ec9149d048e10987b0821f1c7477f410584c201a2043c71d0dee1ac404384f881cb197c01d4087810e357408780630e3a1bec30689a1232e064c31b825107d2048c0728b3315b2287c17a810481cb0fa40da8a4901ca2a9a0dac65f07d208dc0da907f180d06d617a8df710c215e48214193810e3574087871d0df618344d09197235a18f42e0819318062a7c65c81b51655064e38e86fb134218f4343871d134246b4043810f00c61bdc35686b1232e074c4548aff17ba197c17a886109ba064a0e9c71d0df61704043810f0c1a26848cb81d30a2a2acc59d82372085074e5f98a8d163206d617a823702124104220904283271534899902d13b9048e6018d291656039617a82452a19021e38e83710dee1ab494789a115661c7437d89a10c7a101c37b8371010e465c13c8d5d0d6213ec2b289b101ca088412a40e581ca411413e8ee281130b74044410f93422ed2043cde1161a0f2a034c2790001018e38e86f702223d5a01ac0871aba021c0318513043e00d42ab8069032608c408f83e3021d047e63a89cb00b901a60348653260501a60318513043e343c6858ead07d201a2030c211112d00d603180611c6a00d2030c519002e021c28986dd00c23304046c75b18ea4a5a030c0611ba205eca104061836a466c20086bf00c207aa02ed23d0f86102c333812300b9021e0318513043e021c0888121023e2ee441981d30a2e1b2c046935d04620bdc0c980fb188a34ac91e83d30cc62cb20e9c0630222087c41987070a26196c68483e3151e31d40968b1a823f021c0888063043e1bfc08f86550bf620cc91c411f823e1bfc043811100c6087c32985fb1066266208fc6ff010e04440318513043e064c118808d0ca6043e09e8b9a811b145c3658a151755021e2898063043e076c046810f0462021c30581d324f63ab2087c08d03b62eac28985a100c6087c09e810f1cd2182c9c181d2811b076c5d585130b42018c10f819303c608c4046813d290a0934125811f06d5076e28d8517195e229c28b851b195e3c242d08063043e021c11881e6810f3c24043851301f60a9c2808407052a21b2043c5a100c6087c04381db0a36145c6578f0901f608c445381e783ee04f40f3938327a107de5dc93831729076e04385a100c6087c5d58c45011a03ec118813d18321f0443986e10d960f8a046c0630a26087c73485010f86182c1f48ead03a5021e289850107d21684031821f03c6021c0468b0b1cd2182c57e8ead0a36076a046c21f006a22ac0468b951516079611b8b16810f078c2898e3f09e214041f485a100c6087c3618c8106ea3d0404381e5105200d445588031a1233ec5aa8cd283cb018c10f81e50a2e043a0f2c1e503cf34243308cd483cb3ab49e841e38a2638fc28085a100c6087c0c99241081608c4594813d03c627e20edc063090a076c68041e389e213bc580819283b74a2401a41d186960a2a08fc40509f9023609e89990bf501a6280811110662e6a031c1d100c6087c0f18547011a047c53e83e919ae1b2c90580692a7a2a0208fc08d0a26074403180958b52082c5b48783024221040dd80951f9a356a046c1d100c602340da89cb03b5023603181d10a26079453e820b150e2da43c18121023e1cf40468193049621c20f2c0632482078c2a38cee83c7078c0e88063043e4fcc53e83e9241601a4a9e8a9683c7144c0e8806303c629f41058a870f0613bc2788d2103262c0443841e380c607440da89cb198a146467d406383ca02e42d481d10a26087c36e86c303c61b2c28c86e110d2219c41c81e7141a018c0b6934f07d20bcc11880fb13a6) (q (ReplayFast.packedGroup 6 0x2dfa0aecbab010621a4361831b029a3bf432f88190a8a13845bb412b97562ca4095814d95820164561412b82720efc095401f810621a436188190e02007a041c139010505161018b02822f04f434d86a324d1015602a8880821301548ba410180aa4c1a07fd1d3188903f64b5859f0c661014a7092170b3e18cc20294e10db233ac07e833920e903f62cf8633080a25ac36c94e105fa0d14137824f0a560c9a074d10b15e60b8c51240e7847e29d206ed0bb1dca430a05ec73f017903660ac88be81ab065c11f948281a3275c2e284fa819b18ec10c863c8197139c49f4089846e022205cc6630acd01b62e1909e80af4e4432c404780ae1f746c8401b83a62462007ca9b001e349c00d8cb50f3a34845d1801f17fe0bd411f86211aee349200fc00f1a4e006c65a801f0d5e320a00fcba3001e349c00d8cb5003e348c0238d210b2614a454d80291e560b8c395883f02221f94ab283a701ce4fd2023c00f1a4e006c3ce8cb4803f006c65a800f0fb6349a007cba3008e2c9c007801f1a42172405c401f801e27d40238b27003632d410f8405003e04448ac852b1e12346c80a8cff27e6268c67093950a2e22941f5401f80da087c18787c110e6007a036c047292a2c9a007c00f1a42006c9208cb4808f011c3158a9a808f011c690801b196a05ec68d806d09ba3382036c01b196a10142d189d726d1011e196826b1535007e9f986e08037007c54d801b1a4e18bc37288691072011c6908ba3047e4d3c69240479536006c693862f003e1b9443487bb008e01b41189391174501b600d89a31a4d011e00d8d270862011c036863f05f501b654d801b1a4e18bc00f86e510d21eec5d18231183230fc0238d2317fe032c64182e300d9032e1a5838b11460a2a036c0551536006c693862f003e1b9443792db051e097c149806d10d21eec60c86c910ce204c421892f26821b8c39c86a70d5207241c4932719fe1d7c08b84c52331011e5ff86d90b9a006c69380cb008e268a065cc8317462a6c171801b1a4e18bc00f86e510e61f9443792db10d21eec49b92c503920404055c28f1832086c1658389079209b2023c2311536006c693862f003e1b9443487bb06962e8c60c8c3f21f20e2c451401b8a5a011c54d806319060b8c0658bff01561c6c0788d211746006c11f822f09b630fc3a48ce081974454055c4e11a3501e607e8ed280bf0dbc9b040479536348c2708d1b0a6644540318bff008e320a01ec0ad081e2254519401f803e349c28c8cfe803f144c54d803d1a42189c0318c83003e2e8a01eca9b0a26018c641803d17fe33fc28a8d1b0e3603c46918047802a349201ed1151a36145467f401f88a203e200dcba30622006c29682f5073616a4593824515360bac128861f14ba04242289038803720dc693400f8cb650da004cfbf1e92002406080c301d603a4846800f00f2006c0ab813f003e403c7da90cd0afa3d2401e8191076a036201ec1c71bc600f46c390ba8037002403c800f01d2403c0758fbf1e92483c7b8804714e237e43a88769003635d47da401b9e923dc46fc87530f260534866857d1b26072c8688da1105e42ec22285f8801f430c00484b501d2403c075908d019a3efc03c801b219a15f421c8a7500be04fc7da8507001e071c16b82d480bf403c2be908d1e923dc40238a711bf21d4c3c982e30155006e004807901d2403c075908d019a3efc7a4814d02ae3ed47b881c70036434402381671bf60e6c1ce83111b9242c2023d08d1e92007e14f82a12612411a00dc1c70aee0372004cfbf1e9201fc18a9575008e411c85d8f710012434400d90c301aa1d443c8801f219a05340ae8f21201e29c406888b11bf207cc6cb908c803f0f3c21a820d08f63ed40a2900e80370024868807f008e006caba8fbf003e03fc7b890cd1e92017c0a28fb512621dc48ea835f07323f9202fd0bb1ee243347a4900f039615d444880cb0922121c864401f8012434403f80471ee255d485d801f003a3efc7a4815d14e2457c417805f21920d5c7f240ff80fe007c0dc915e80133efc03f801b008e00247b88f49032229c40cc81df03123f92004c07f003e03fc004915f218503fe26680fe837301fc02395751f7e06fc0dc815d0a0106fe0c8807f2aea00747df805f01ff002486140d5a49a48a41d790cd029a03fc7da4009aaea42ec03f80471ee23efc7a484330011017e02a84b121763d2426784cd21aa434406a8d9b0e9a1f4c14e836506aa42c40eb92e900be0c4499a8000834707dc7ce41a18c4233120b3cfbf02ae3d2490787551ee104c655c80ac816b1b5ca494085813e537a040c11100ad015605a8869037e254c02a821f01022124435808281031bfc02a81a10736005c36180850102194c4a4864f0d3a1a9c46081a310d221cc3d487bb0fca059c46688e1061624dc40c8309033e08c4098889e834f1bfc63941a180aa069c0d080550d9624a20d3c907034e08a4434895306e201543398847010a1bfc329864f043e1a744a4822d0e3e24f426e891d077e150c44f422d84664a3a114c0550ce621a41168949108e0214329864f0b22015451f87bb0f5208e411488c484730204154422d80aa19cc43487bb0f52020447989411196197c5dc927d02fa0aa2114d3911185069e43481a7037f196c4238e2300aa2ee461d88ba834f21a44a48953108e) (ReplayFast.packedGroup 6 0x3d463040b9817224da07acb7f17ba0bd465f88a90252274c09d80f5274e050e2a2800e81eb32fc5bf812913a604ec07a80e781ce331207acbdd05ea32fc07a8089002222a496386310b3e08c49d3854b2a72329a09dc65b0cba4a5c66283bf194d04a60948653199504a636388a92aaa1f7c1d08a7481eb331c046cccb0b3602342e68b7f0d8e37040a140b9834a1f7a046c0b90022018c00780110a8a023205cc0b9001e151c2a48545194e274c4438cbe8173318405c8c2516fe29d430c8b030112004407a8ccb13920c5c248840281732c0c5bf8a750252332a02fc70500bd02265bf808901723182091d0e5001d02e638b870f01723314389928f16060b7c3338ca70d8e29d411b9125001d02e60918b030112318400888a9027602e42ec8cbf0fbe247c0f787b08277188453a41238cd622a46538a75032e02ae2a3800e8113332c044815d19890226044801124ca183409d8a748113048c53a816b0c32308c05580890cd20682055c6670341022657f80ab17b22deca1987bf0eb200440318ca10112273c29282a682d7048c008860d06a24aaa091c12302bb199c0088063194e1374046412394ea02ac6628b7f29822f72055ca75015619a4662866b0246057465184dd1975057600886f50c1a0994612813b9bea2dfa091c123002102ae53a801104ca332c5bf8c2503fa2c0a046c525197d004666686c31152087c0088219011a20642fe88690106304a046cccd027600440558cc50a4e0232055c8a900cf20dc04181a510d100465bf8ccd00220834662401182ba333409d8b7f0e12087c6658011002e3184188808310d221bc4398a750f764b6c39d87e505c624dc962869900ce07240558a191b8100460628bdd010629d443487bb002208c411b80ad077e2c0a008c011160d05764e981458a92003a09dc13b198a05140be815d13220efc5b9415d827633140be8145199a087c0b583bf082202b465780350462092c3658f232826275c60e811102b905ae666821f027633140a28f5f0f86044401a816b282505f609d8cc5028a33340be808310d221ac3dd821b04523d7c10187c30222080418742298e121b0c153822d081608a4173812b04ee3c44622422d815a3c4460e422988160b9c13b82311832307a10dc1451af22eaa0bec13b198a333410f8bdd16fe0316aa8817d01890516666821b043e1b0c45492971032051210dc13b198a333436188a90432086c5ed808310d21eec40c875b137204440b581e684372ee410f88a90bfa5544062939d0eb5086610f86c31152194c0d381458bf621a4366808317b904ee66688a9106e020c43481a5043233340a28837195e1b2c0418869108e087c65f8ccb0a9a04ec4e94219999a20dc04188690b521b0c4548c9f0c990836a9e8a7484071ca457d4201846e29d2037c63f00dd07ce5258cc68363206438386ff02622ee202bc8690f7621ac36181b121ca015a0f5ce15183222d20efc59309ad0246128809083af1c047e141d38d86253c04141cf857a029a0e5c373075a549a0e3c401095106fe027863e8373197408b41b1a72230645de40ff8a063f1a01dcbf500762e6a010c52f1a1a03fc01041ad8f761c0c60c849482ef06b45d540d981b228aa0b5c2310e4d02e62ec83810171057627f94c70605052617a86cd039e08c4056821f08de238a098c139022d04ae3808db881ff27842c740b9848a02e207ec65f046e49e206ccb6d1689000e10f8035203a3e0c00181eb0f1e3d4a05fc0d90455028632d8200809f1b6407f804f053e486436e80fd0cce028404188690f7602fc2cf8a3304620c3c08887c301fb03f407f859f0db228cc118804f053e486405f8083027204ac0a482a68257197c08b89c912d205dc26d82da809f03fc382859f0db20bf4360804f052a275a027c0ff0b3e1b645198231017e04e490c804f02560524a10813082931b740a441318e5a045a095c04f01fe02fc2cf8a33046204e409582a72799013e07e80ff0e0a167c36c82fd0d8228cc333840b24321b7402740a1a5e60524390404f8e0a1b64257804f049e09bc35080a102920a9a095d421022d00be017956a81ff02fc2cf808310d21eec519823101fe04c418781110f86020c43487bb0462306409c8ae1025504c62cf8a33049603fc11880bf010621a43dd89d702ba1bf4017808310d21eec60c8695116a04e409e40ff81fa04c41df859f146602fc04188690f7608c460c80fe82cf3efc3b785c104e505762cf86d9247e04bc36040ff82d603fa098c0bf010621a43dd859f146608c4098840b23563844097840f005a3d9c137840b0db2167c27f86b7063245e2098c03501fa02fc04188690f76167c519823118322b846b6816b298904be35f82f3255213fa095c695022d03f62cf80c722e604c205fc12b2696031ca10803502722ee437f80bf157e1f3c9208976817f167c0958a330462020c09780bf069603f205fcbb90dfe4d2c041886b0d862d8c05f9241131d04be43487a9220904ae2cf8a33025e04ac5ac86670816243c0ae82eb16fe03a4480415d8b3e448412585270fdd04ae0418bab10d61b0ca3d812b0cbe3ff42708d79102104be0ae871f02ce04bc5ac41678b3e28cc118808310d21ea45dc8a3b03622b320aecbab28f22eac2cf86670816243c0ae91212ab626e43f7815928da159485c8ee30892))) (q (ReplayFast.packedGroup 6 0x26f46d740a5881a0c0a050c0110e3614cc48488971f1a16bc07b408f89ce1b3c0ef408d9d223a2a043c22b08da0042040c6690c6205c473e94d503b204a203dc1bf134901be04092b6809b01bc024c049009a14a495e86b12aca1c6ca488bae80930134200943f009a14a403192bd09de1394ab2879d0092100403d8f27084e021c1e980a4810f023c0078701022244340438a73137a26c436383fd0b2616e4973823f149d021e0478565001e02340508279010d02861c9856501424ccc85740a1872642bc822823f2b0d023e00787010b9615149fc831f03361e14151408d84620e4c380808d215e2c8c490408d9d32021e1c990af1fc600044e3933302e6021a03dc04d2aca14a4200815508e60134ab2815502a614a403181110f3a0124200860d0c6a40544e18565001e1c04328866b04a201645398bb9012e4e0c6f68ff880b324849c780ae809b01eca20804d001e0124200852b1e1213e408884e500b21944333866b011a27cc9b8870110c621e43858811104e49c43e080a1018a02dc187808f048a16ac41d8b1c816f201449d80b7011e1b4c58e40c5975626745ae8c0f173102de408883510f2201449d808f167a0bd40b640a19762281494e8c48811b003c380813280b33c24088807b009a012405b80a100b22d0c5f7821f26b90166050804900f602dc41b84011e12129c23a804d0a5613e42728111001e151402c82230a7a208c8bd937a80b302dc007854501423c2404681110e02012410f80c500b22b4c0968a42814302dc03d8bab28824fe43618401011a129c23a852b09f213940078a730c2e028432f814c816f2eec05b944100f627cc2008f09011a129c23a852b09f21394088800f087e033496b853c819b01ec3be40b7a88202da046c40108fe168c29584f909ca3c24088807b2882013400787010092023441b917d006a087c18f8c0d1c56453470a408da6e2003c380818313e6351c5318d410b2a44ac044cbbb05ee314203dd4410802148c53680cd00f6168c044407b88024a2c2728a6d022201342919441030e15c400780490862158c0448393011a0d4c2e688251fbe42a485680170a42205c3fe881b23f248743c887470626550c8558edb08c201ec0a890b11f5a3dec803914114aa3da406f853f03e90136a20840101a2148c536808925163c5414a84f1009903460078701009203443288667022a04ce41b8035043e0c7ca34411593e6012406886670ca2003c38084010a5613e49b884e5102235045dd8d111a8e30542ca883a81a3003c380840101a227cc3be80b70a5611fc27c829509ca129c23a853d104e34f49b8886281a301248be88370d86003c3808035043e1b7c43580b7063e11fc14a9409102102de295805c81673fe47e485391fed0126295840128b2017402484f90d7e1aec35b86b11e1202dc066826f0632071c059929917f64444005938d0531033691e894a816f0124295840128b2017405287130f8a002c558863b0696024401a8140814b14ac200945912ca12ba024c52b0802516402e84f9247a3c243358049094e270c2478155027e03241248f09080214ac46e923d07a603341ca4049880214ac33591b509f21afc35d86b70d6209bc18c84a6800704545c0817d016e01240528085002e087c1cd8fbf049e394403f80c322ca03440aa81610f8613f424585c100050346024873d00121704068815709fd0456110817c80bb31d402e40b7810a02dc05287c3017f102c0089179105e02fa05bc035014a0b8205ac21f0dca21a43dd8f9f016a2ff459f81150bf5029610f808502fa029401a817f002e1b74073917d049610441b982310412048491394c71efa053c580816702664c842de86db016e51ec79191d2814b005c1b9817f02fa02144bf820902420a9c92483c31c2202920bfc08502fa08c400889cb145a13845d59551180905f604280ad0eea19d450b40b58d3e1b341848b52810b005c33986dd010a05f45378c0d012e5542042c0b50ce60044042851b181a281c366854d25bd021604286731a5d02d6042955d014e19cc36e82090f420dc40089227249215944de8fbf14de190420981da810b02d410f871f02fa19cc0088c0d0d9a1b8443487bb09b633bc3a4922d010902d638f837102fa19cc10f8c0d05ea1b34aa8935d0462044405a80fa82fb19cc5d9416b917e004207cc62101f104ee11f813a808f011c1ae415d8cc62df209bc4db0021047e2a7821f03710436293811e82170db49474023847e008a07ac72701f5039e126824b043902d688f92d0811b18ec46e4089821629b202fc4450023023466380e70112004409b801116fe039c53a80b50e3602244548cc517ba14940318c611d1a3ec402f8e3b13a6043458140e781ce02d44db801081cf02346638011069a29d45bf80b50e36039c6628c61047e03d437880230fbe45fc49b40f58022060405a40e7802202d436b817e816b2dfc04680b50022039c1098c5c816b03d400880b50e1a1f1205ac0f5002202d437a815c816b02d40aec0e718c102d665f801114ea183405a8cc501ea0224454871d04ca44cc0cb854d135e37d44e840b5802202d407a40e7811a331c07a801101ce02d6318852d0169039e0738a75197e22a4662813b8046065c3ef937e81cf02240088231258e039a023c111008d03d6008821301e904a61ff828c81eb) (q (ReplayFast.packedGroup 6 0x3e1206ec003159d035e001811281a3000c67640cd8006522a063c003285502de0018954816b000c28f40b180061482056c003161d029e0018b8c813f000c673409d80062a8a042c003156d020e0018b2e80f7000c64b4075800633e2037c00318a1019e0018d1080cb000c69b405b800630c202bc003141d01560018a82809f000ca75404d8006064a01ec0031a8d00d60018c14805f000c5a0401f80062eea00cc2e317a1005e7df88010345000e00c8003009e003c0018019002e00f4118801f005e1b74026808310d21eec0bb886b0d8607ac095402f802e01540014017802e38d400f90150006020c43487bb0032087c07a803528d208c401740178006074400b402f80b62aa40f34003802e007c00c821f005e1b740018405009202b4118806f00ae019c01a86db0c4621a43dd80b5019a04bc2d182e713ae1b0202bc01900060124056806f0462007c10f802f00ca0a9c01a86e500ae019a032c06f288e00640018049015a08c400f93cd28420192037c0190006007c10f80c70c6600d403781cd0aca14ac87e406f80324904001406797562ee426e8b890bbe01d2032c21f0bf6045c7fe4055802e007c00c82a707160efc80882ad0159005e36e801f002e0064390805500ce01bc0328669015a08c404188690d8606b40d88e3b15d501be33486dd0e42005c04188690f7621ac36183bf001e02b411892f3025605da033c0670ca63252033c01f0ca634d400b808310e61f9401789370032015403381f11bb5019e32e8653077e33da02dc0ad046207aa02ac01f002e0064074806523fe005c04188690d8602b411881b1015a08c48ff8017225e4ff40338054803f007c02d4067810621a43d4929102610156027805480b700640568231005e003c71a8067002e4c7c9b1806f0cba016c9398b5280b7197402d406f97da33dc366928c80cf006400780ad0462020c4348847009e01540338bb9291e2ed2033c00f0cba38d42a3805b843e04f202ac08310d2211c67b81a919e5010e02d8054803f006402480650005006600f80350032342c36588651a7d007e021802f003234fc98f801f010a30342cb88691042012400c806719dd007e00c931f1a5e003c2a28d3f0ca6007a033c0b71a15010e36e800b0086005c04188730fca21a43e587bb003200bc6478bb3126e01bc0f78c4b22860474335923b052a02c2021c017010621ac00c86c3024633ba017c043002213840174043956a087c01786c3009200d43728869150a152c0d3402f805e027c021806580921b7403d4043805e020c43586c3001e4394542402f802e00bc0218aa512fe0272021c02f002e28ec04e80430092019c0534043802205f43148064805f005c021809f005e039c053409f80322ab204ec0d70109019e11880670292047c4af4067945e0524520404380322eac0218a9c80cb08c4aa88a4e8087052452240198d86006441b808310d623440074019808619cc04188691072187400c80a704624d3c67b4043906e010c00c8cf680a70444ab8404380322e3c30e808310d220e495c83e90b2a010c00c8c33010621a443380190f8e38e2021c0df0032005c04180670c3a21a441c934f04624ae41f4809d10de210c433800f0086165437f861d00321b0c66b891b171e4f9467984e7046a1ccc032867105f2014c084409d81f6005c17e87050db2027c04e8c6e813f240c360409d852a03ec04188730fca0db4092873d013207040f789371509019e00c8017010621a45dc80231501006641b8139010621a407b801907d2062c04f85a915d20dfa00cc0df01ba037c41b80f7010621a43358019046218240888b8b09fe12bc278809d03c9006606f866b00ce1c141b6883705fa012409c85a90dba0b0c04e82950e7a006427c8157129600448d28159138a034204fc83700ce037c1b680f7010621a441c81390cd61c2458a8231013e045448682c3013a0a5439e812909f2149ca06412986da19ac161809d121a1c241f483fb0b664d242c88a35028a282208ac09f01ee20dc09c87092a7a037c033808310d220e406e83e907f610342d993490b2228d455740dd8cd60ac425740a5852a48dc1fd80a4813f20dc0418869108e04e441c92b907d2027a068c63901b9027e06f866b094e11d470c4067813e5324033409f81ee20dc04188690f76027c60c823f0f96037c037800f10ce152408a80d1106e020c43480f70f961eec06f806f13d1045600785490b2a25c204fc0f7022a08fc06f88370272020c434809f299204b45298655025104b6007854912c104a60e98836822b20dc09c80f7006a53240ea932a813f0dd404f8115248607fa08ac09f107219ac0888609095e0fa495c823f14a503de41b808310d220e44238bb90caa037c2ca813925720fa425686c30caa267c0eb800e81bf083c339808310d220e409c80df1e3a4d3a06fc20f0ce60d2c4ab820f0ce616a436e813904a2411c32080d7809217d2068c6cb07790256105852714fa2a1c04a8870819b4c7c1b987050e1a003c06880cd121a082418083c7079649b470b8d71091606ec0aa8568819b082453b83730412035c04f86b7263e03349ec8fbe819b095c0d980cd02c61fd41a881cf0ef9035e382829d23c606f2068c3730412034438682090e0a0dcc1e382b50395034615e80d703790336a50838c818b1b1c43c40b7801e) (ReplayFast.packedGroup 6 0x2ed400a8b708107000c0278bb516e2020c0f88bab002b44545a98a3b002a2ee2041c04f16e2003c3808549017228ea03dc0030b5e1ec203ac905000501be001852d28d6019e0a9800a80cb013c00186d5120a14b480980a100c7324c0a9802525a1016e3808549011d015e0a685ba80ab0bdc17a8bc6809f084c001404d84822aca01fd5870c264cca01bc00304a2018c175833f12fa1a2c2d38037206e3cb40838eb2807b0944026803d007d01362438086807b000c031825105d61834380803d009a40dc759825b20650136001825116161c040318541009a159c5d5404d8006018c0f8856701b22d8c56b9026807b000c12882eb007900fe7f98eab04b63fda01ec11d0336256c4b18197131d00d60aa8068805f02cc096901920a214e47ea401f80061bcc36a80688017404c001c02f00ca000c01a811f0016013402b806f003e149c63a80750cba002c02680df0d8e020c272800f23f600f201ac02f0016000c1df807500ca000c005817b026d00be017804900a900be001800b0cd2137403a840b1372243c05f400b80f6003c063805b001600bc01a860d0e0201d42a3870b0fca247c0f7800302ee04dc7308523225900d6005802f02de00d400f86c70e02035c4dd4035803e002c0338003006a154c0b18075026e3dfca7b40358e0203148c1803d1b5e01d2005c03500060124333840b01ba0bac48781288007038c0078095009e002c01f80650112007c03780df000601d433085471ede2184422811122b20fa401e8595030a3ab201fc095010a01bc03d837b06fa000c362800b00ea198403380b7009e4f640078125003e00fc23b84df0201021604a80df00061b14037800b00ea19842a5870b0fa20d6400f404f801604dc03a400b81c6007c005807b012a037c001806f0112019401e8115009e00ba005c095001604841058783220216b47e68de480f700d403d408385ee2b22027c14302b9002e00580359aba020c024800f006a013c01e809f02c6037c00f86c710f201d48c1847d280e019a041c13f00c900d6026803480ab137403a40358132047c02a801f005e00d404280cd01c9016e363801e80ab039c36c80550226486202ac05b012219a400f8667007a03f405680550a962eac62281fd0105024602d809d009219ac1288090813b03dc042801f0006037c0cb405582460152048c34b0301016e0738091023203441a580f5014e046c02d800f02c6159404f852b2196059c1378e31075640342be809d02fe31120b3c52b09de1cf44a583ec8237003c0b185651c8d016e048834b0232034407382ff001e058c2b2809f03c6016c822816709ba027208cc09101ce53dc07a40918092024420592cb121e0d2c0b540918092190453781190696024208cc01f0092557408f8a6f000600f41a0808481cf039c6ae8119009205f208cc63f134a03d2084c0690b82021a07dc4ef09f1039e31d8d5d15620424001859301ce007c0428f2b02ce196c41f87c1183201bc089811a81cf000c2c980fb04a2039c00f8e030b6a270441f811f0f820264044830881fb00bc04280fd00dd00fe8ea854b24ae49e401f8191023205e46c0418588fa19220bac279199102f6109870d0daa420438286b70c6a1bc427c84fb02aa05d441780bd1b0d05d637887d90c6a05643ea411384ca0136089804d01c7033400180e3106a00f42ca801f1e560212089c01f007a194c066804d023e397c0898845030a06a40844113809a007c363811f00ae00d417a8067007a03344148811034239744018111046226e403a800f0226139c23e85911ac205d40cc83e90941038e08f80e283434e3c01a419ba392408cac49414823b0bac2a0811d2045065609c8eb2832704e476f418b82b204e473b418782b204e4753418392423f4429b9036830303ec5378641208d0496272800f0aaa151430b40a7824a2eaa02dc055014e016c0bfc16724f102b60568055014e07f402d416f8a8e01d2093c7af2209025604a8098823700d40ca8084812b000c026809481330a9c026c00f03020264007816f009a000c01e8595014a046c4268827223601d2089c7010226060440f409982fe02643c1411b823601d204cc36f052a049c04c873c82ff05f443f955d0e41013601e86ff001e0efc02680750a8e007c3638863104e05fc0b7911b0303139c033417f809a003c1df803d02fe01d42a386ff003e1b1c38587e500f6021449b81ef258a0ddc44c917b263a0ccc9f4803482ff4c7c1df817d80ea05de26e806482e313d427981ec82db1b140d74167800608fc00f416380ca1554033409f8a8a151c04f4071886201c203bc43100ed02d621880b4816310c405841618862106a008c4330021056621c801082af10dc0084151887a00420a7c4410021053622480108293112c0084141889e004209fc4e1002104f621a8010827311440084133882e0042098c515002104be3168010825b07bcac5412992020042092c4dd014d048e2a5809c823f003c2a4805681ff187c008402b81fe00ac08f8fc08057173c01540ff81fe3f0428290f2823f2bbc28285d121e104764d4896d04c22802034c0690021045e25a84b31ded045632a804700ca08c40a192788007000c6a0408980060222048c0030121044e00181828213000c6a240fb800611e207bc00319bd03d600189a681cf000c69e40df8006)))) (q (q (ReplayFast.packedGroup 6 0x2ec07a4009802e0334069814102b2002409c8b0d013a00ac842857d026e29ec17180d68273033400b81410012056402f90b32106296c348819a81a703347df801700f204e40ac80d2827320bc25440d3819a01e400b805f216501e603c9574819b03340c98068819b03d400b80cd0bd2060409c8f0c819b055c00bc0172582067c07a80bb02de03340758172819b05445108196802f067c07a80bb0bd242fc00b80cd01d6054200bc19f01ea17ac00080df015a1c5438980bb0c1a058c2e69089002e513402b40179c8639047df80171e8e034c821419f833e432c8b28dab019a4b020cfc9b10cfe067c92588d6833f433c0cf90cd0346492c0d041a382de4b020d0c42d085e02dc23087a126b609020cfc60d0166038c0cf867f219e173c2e890bf000209d4217419f82de4224347867f219d008614a80208337433c02f90bc8327065c0a8800d032642fa0cbc19700be04e476e4197a16e0534770415182b205447704195824204a20c5c13d0316061c097402181a200820c0c1391d9504f609e813902b23ba2062cb5f018904f6775815121b500ae80581592011004601590db00224362015c05f02b2435a010c021023604bc015907c80f30654005806e80db065c09e806d00f1055e09c81591dbd01b60ab806c829306045f6413d827a052476841979d9e42640a7909a81ab005406a4195842201ba0c5c18b1df60564780418b8272054487741878aaa011a0c2c5c1044903ee266804f885e35bc07d4019809e006205ec04f14bd00fe027803e800702f40014181809e3e820bfc7bd000505f60278b4a82f7220c001407980f2000a0bcc04f0b4d01b60368002821f043c0014177809e07ea09ac04f026903a602780e882eb1ec40014093809e024a0b9c04f15b50096001804f004905c6027841e82df013c96a416b809e4cca0b3c04f18ed058e191800282bb27540014145809e4dd20a1c04f13bd04be027957a8253013c9174127876e000a092d1c90005048e19e8002823f1e6c001411d809e561a08dc04f189904660278ae4822b013c3214113809e249a086c04f23c9041ea288002820b013ca464101809e4f5a07fc04f25c103f65fd800281ef45a400140f5a28e000a078c6f3000503be376800281db1c6c00140e78dd2000a072c6e70005038e36b800281bf1b5400140dd8a52000a06cc04f18dd035e0278c6681ab013c4c740d1809e0e4a067c04f0429033602782f0818f013c1cb40c5809e2dc205fc631000502ee31a80028173013c17540b78c6e000a05ac6f1000502ce37c8002815b1bdc00140ab809e2f42053c04f192102960278c8881431bbc001409f869e000a04ecddf0186361a04dc79d000502060278c7880f701c48f880b4802f005c1284063809e07bc02b809b0d8e09e4385868b0fca31e49778b1e8097012c031806700f601d631e8003009e015c03a87bd0a4a017438d80a120263e34084840b1926051c0a9856f09f64b54888827912fa0714345818b030e06644f440758006013c292805d0e3608142b7810925aa05d2033c9090005016e02d800280c7000c09f804700b714941db806722d1012e001800f00ae1b540259177008e159402d809b0a5a018c0988555025e43f2031c003009e1b548bb804718f204ec09b8d0b2a76335a02dc00300b602942968003010250fc0908d8504e227da02dc04f0006015c07482eb283250fc0b8809704a204bc81e404b8122013c001863100c6025c12880e905d6016c81786ed00960254001902f1f7e16bc0aa8f2d1fe256247ae9013033a27fa025c0030f7a50fc090887f1b0a012c04a40638e0a0db4031806f827e011a031c04f00061b5438d8075223a002c03787bd00c5026e00a899e8133013c128809701d20bac02d8f2d1d66033c01880710e8e206cac480b0812b013c128809701d20bac0ca805a812314b4001405780ae2a940da8057154a023e024813e80cb013c128809701d20bac6f9405b809e094404b80e905d640e202bc00300ca2ab402d8a850cc228ec3de805680cb000c3ce805b026e2a12030c5250005016e0868aad009203fc02780031476445452785330e36299c55a8d331e3a1d2452b805b06f20444032897480b751ac001804f07d228ec88a8a4f0e36012403087bd08162a440d5957512ea2ab402d8105144a1d2452b83932666023c088806580ca49f2047c0030e364b440078f8d09ca15240b9818d0f360d6c7f385051f0d01960a287c1001e1c0404d405b8c1a007a02bc00312ea124438d87c5149e015c5598cb700c9015e548805b001d011e5d580572872023c1338d2f01fe02440238ce9012a02ac2b34095811e34bc05d8baa808f013c1f48c8907f6103404a8231048a2cc40528047188902560278c890b7614d441f8c451226049c14a8b308123000ca1f8056811f015c0778089a87e000a02bc04f000632245d5852d00ae0224047863100ba50b4393840b0cce243c084408f934a50b2044c04f19122eac4ff8d2f154a02163f187bf01aa24dc11f819f061d01768d6932280af017402b8aa480bb000c296813700ba33a202bc12f107a099c69780f9047e015a00ac04f16e2000c00a80850a5a28ec09f8bab0e3603c45d986c50cb605140018ffd01d902160018049196e1dcc5d5408382ce1e5a00ac00301062ecc3ce8015027e2eaa00ac003009e) (q (ReplayFast.packedGroup 6 0x15a002c00d09f6002c20384f107ee00b401a829501fe089c1108049091a085c14f80410076000c002842f08b2041c0938715026a04a2002c0e100260014038874324c247540038a1b00f61a2c02b400781c2022c0c8818d00ae07141af80068027038408b808d0096004c0c88199031a3aa4003804c802700e40458d4d0ea2004c079924d250e3a7474a8e9f1d36058427483a4809739ec584804c808b3b3406d800500f500d6001867e800300d4000404382be0002020c147000100f60aa80008077056c000403781de0002019c0e7000100ae0728000804b0284000400d82a60002001c00102a6000401580bb017e000c0128d85016a13ec0068f7c804b000401580b502a61402001c0010056000c05a80ef02a6002c27d911d056e0092003c007050e070a015c00102be00aa018c1dd018d00ae06f8029266a16942654029813e0002011c3070315005e2a2854719d1003602880248017000405c809100521834005800d002e14040aa80e900d9005e000800d001600a40778091013e005c2df81230056002c011402b95c601d40334017812e00a46a780e9001a002c04880b92072056481a400d801600a4048805d017e00346c380c32aea0252006c0010052002c048805d017e094404f882f02ee17a42f880ef01ce003405c84f90112140435f800f02d204440a9858d28121c0406480bd17563464888818280170004014800d0122027c04d80490176005c0058459001e09e407d80890a02019c0a9953f1a3215fc01e40178002024423382ae80170004006800b017a02e4048809b04a2346481c80b110361d1c81a8eb3009200a4077809f010e036c1fb85d700e2140c01880171e5a4f64054400b8002012404d8029017603bc048809f02fe2b9c7c6800b0b0e047c0a992d1232609e401b8056805300040488029013600ac07681270aa2054c0aa809880570004014809b04a2003468c80b9017a00ac0178eb3012240e4058881b0e8e05c404f868d207e239475880db00ed00be000809108b60aba015c0010052024400680bd0136346405c8251207202c43fe8791009211c4a33815b02aa052c7968ff11eba3e4c0ce90048053016c011c047001b023c0068015813604fa006c023001a02e45858065000215c4048809f002a1b1c0158111001e14042a2812b07d220648bd87df005202bc4928093022622f42b083a6805305b494d40158002094404f80d5002a262c4bb8b75278e26344928df111b5008e006808f027e026c5858023022200bc01584dd005100be09f809b00c900ae0008571013e016408093d302763e2a014c0151325008e000808f027e026c5858251001a15c4048809f0172003c28084fb0e02151495680290056032497f8033005e051c011402f8122003c128816503c207a404b802e806700042b8800d027e00a401580910a02026c12880b902b6119c2b28097252a280c09688ce8057000404884fb09e21afc3588501013e1e640c480cf02ca119c0788715020900a6000809109f604fc280800d011e4ab400785450e02026c5858251013e02e406080c300fa1e640b28023804a35bc031400d8ae20a9c0008571004602442b28089013e0464068830502b600a4006804908160252006c207024202240488e3f248a27ec0128715001a05ea014c0010122003c2b88565013e008c08c80d1060a051c0ad81ef0a8a1c040c5852f01360124040817915824eec1d140238002197c048800f0a8a1c042b8809f0172159401182df00ae00ec2a287010aaa428c719857d285d008e2b88091001e159405c80810aaa03a404090a30262026c12881132075005e81d81252a22043c019400181220002008c36d0209002609e95750021000601180090056043405c816f02ce000405980f701c609e42b6804f01061e640104001802e0024011816f02ce00ac02b80b7000215b40148bb5014e34ec698813b0ae63912014c0230002183400b800905a2015c0208029175601243b940418002008c05b80aa805308fc32d8dd3107e20f441c87e50f4e214c14782930d32097c05286770052021449b92c50af207240214001804602dc306802b00ae03b40ae80ad04f21ac4000804504c22d4c606823f00a61cba00bc0170082183407b40418046433405b802b00ae005c0ae8041008b34ec6088d4329822ed2020c009004600ac00b815d04f20434867816f0342235a011c0231c86002400b80ed02ba02b406f827902ce05bc08680c7085a42b446b804b0235008e03780f70046002402f8159032603acabb807f133642ca011c0df015a0066076806e8013006406f80f5017602b407680088033015c00c80a70082008c171908902b242143c581811f7e027425481f28047010400c8bb5014e015c05b8d3b05c6008c71087df02760e9c69881ef0015010600c80a7176a015c07b8d3100120b8c710813b013634ea00cd24b00ae000413080410166038c00c81028083015c0008261008201ac02280b700e6057400b8461014a0b8c84285db211e03346d58bab0ae6422a066c05701f202ae69784dd009233ba052c0a509ba012406c407396a6303407c80aa808b015c0008261001205745fa80190266017484240418cfe015ca268cc9230a000402280410d223b2c0c080b708b21e84841842f099a131c84590870ae601ca020c001008a01042ed93288057) (ReplayFast.packedGroup 4 0x3c01e8565060a04bc09885551e02053487440098012050c0ba80090286018400980030012050c030805d13e204bc00c80ff007605ac31e827902121a2a00cc00300c201a401e81268013034400c80210012000c030801c804305d4004c0091a0d0066004801902ea341a00cc0dd0025005e2b281871dda438c0a790dc80130344003801700060064030858701f6084401d8009000a021a00cc01701a2024400189f10032001400ec05d007604f200cc0030a0206542b2804f0a5d005e0ba8bab02ea31143818b43001e139c0038047180a026c07e8049231a34bc6988ce9002e3c4a003c00b003200940038013800a003428040078032001c01b802500260454238401380321c4c38a8083003a00a499a8007009200dc076802503ee22340518a770aca11c48b386070cfe0082003c01900921c5438980250026013c06180c902de002c041802f004e07dc14a80071c02063c0028a76802700642128029006e00ac01285a5266a1a0c3014007803200dc0128472800b000c1fb84070092003427d86b709e200a401d8041001600b41108295044e03fc0188013000e001402b8eb112fa1164345812f0089004e686811b00ae0a0c22c868a800b003427d800b080e13c41fb802d044e088435b8049000a001e07f803b19260ae40db80371d62))) (q (q (ReplayFast.packedGroup 3 0x2fd461c831d00ad004e0048013002a0472009c0090ae200040628055025e000c0098149009205f4098809100ba003c2b28018802719840094019830e43ba009c5a900020314097800302361b3c01f816b001e08fc38080ca800300240fc800f0e020004024800701fa026c00480d1002604bc08e811b0292139c3678661018a00fc0b5823f00aa24fa009c0dd060900060488007002603c435880df000213ea009c0090ae2034400985650609004e007801300f2002409781310aaa15c42b280130032399c01980d102ca1e6406480228033002409781311cce00cc01e84f5030a05ac97b88d2802700242b880d10a02) (ReplayFast.packedGroup 2 0x20b4064814500360ed400180dd000e03c407180c90d660004008800a801b0024021800d09f5002600180070d62001604880f080070004001800b052a020a001c0050c7a000c0ba806e800b000438280070216002a000c0290026000400181ef001215c40688091007600340078501000a017400b80811a1a)) (q (ReplayFast.packedGroup 1 0xc00080df00090006000800d02e900060048001012200f427d40018002000c0038091003d000600480030002001c06e80f109f244ec27d80e307ee) (ReplayFast.packedGroup 0 0xe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41382 : (runProg 6 (evenMask 217) (s41382,get4 s41382 0) p41382).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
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
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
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
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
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
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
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
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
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
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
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
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h56 h63 h64 h76 h84 h85 h87 h90 h106 h107 h109 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u21 := (R u85 Z1023 85)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s41382 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3670,Z7437,(R u1 Z3 1)⟩,⟨Z788,Z5042,Z788,Z788⟩,⟨(R u106 Z1749 106),Z5488,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2660,Z6392,Z2660,Z2660⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3877,(R Z7688 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z976,(R (R Z5144 u84 84) u117 117),Z976,Z976⟩,⟨Z1893,(R Z5630 u109 109),Z1893,Z1893⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z6734,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4442,Z7852,(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),(R Z5254 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z5796 u107 107),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6878,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z626,(R Z4929 u109 109),Z626,Z626⟩,⟨Z1559,(R (R Z5364 u90 90) u107 107),Z1559,Z1559⟩,⟨Z2487,Z6044,Z2487,Z2487⟩,⟨Z3446,Z7167,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3735,Z7488,(R u65 Z25 65)⟩,⟨(R u85 (R u65 Z843 65) 85),(R (R Z5069 u84 84) u117 117),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨Z1790,Z5525,Z1790,Z1790⟩,⟨(R u56 Z2679 56),(R Z6495 u28 28),(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨(R Z294 u69 69),(R Z4122 u84 84),Z7717,(R Z294 u69 69)⟩,⟨Z1088,(R (R Z5174 u84 84) u117 117),Z1088,Z1088⟩,⟨Z1949,Z5658,Z1949,Z1949⟩,⟨(R u57 Z2942 57),Z6765,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R Z4594 u107 107),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨(R Z1365 u28 28),(R Z5285 u109 109),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2268 u12 12) u42 42),(R (R (R Z5827 u63 63) u109 109) u127 127),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6899,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z667,Z4953,Z667,Z667⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5395 u90 90) u109 109),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),Z6128,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3505,(R Z7238 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3784,(R Z7524 u28 28),(R u1 Z44 1)⟩,⟨Z880,(R Z5091 u84 84),Z880,Z880⟩,⟨Z1827,Z5566,Z1827,Z1827⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6553 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4187 u63 63) u84 84) u127 127),(R Z7751 u28 28),(R u71 Z320 71)⟩,⟨Z1121,(R (R Z5199 u90 90) u107 107),Z1121,Z1121⟩,⟨(R u7 Z1995 7),(R Z5694 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6808 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4679 u117 117),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1389,(R (R Z5312 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2319,(R (R Z5862 u63 63) u127 127),Z2319,Z2319⟩,⟨Z3351,(R Z6993 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R Z704 u110 110),Z4984,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1653,Z5424,Z1653,Z1653⟩,⟨Z2602,Z6228,Z2602,Z2602⟩,⟨Z3570,Z7277,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3837,(R Z7588 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z926,(R Z5121 u84 84),Z926,Z926⟩,⟨Z1854,(R (R Z5597 u63 63) u127 127),Z1854,Z1854⟩,⟨(R u62 Z2789 62),Z6668,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R (R Z4311 u63 63) u90 90) u127 127),Z7781,(R u40 (R u7 Z344 7) 40)⟩,⟨Z1199,Z5224,Z1199,Z1199⟩,⟨(R u56 (R u40 Z2047 40) 56),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6844 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4907 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u85 Z1484 85),(R Z5340 u90 90),(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨(R Z2426 u63 63),Z5980,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3388,Z7092,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5011 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1700 65),(R Z5456 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2640,Z6300,Z2640,Z2640⟩,⟨Z3616,(R Z7355 u28 28),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3690,(R Z7446 u28 28),(R u1 Z7 1)⟩,⟨(R u76 Z796 76),(R Z5047 u117 117),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1754,(R Z5495 u117 117),Z1754,Z1754⟩,⟨Z2664,Z6408,Z2664,Z2664⟩⟩,⟨⟨Z267,(R Z3903 u84 84),(R Z7693 u28 28),Z267⟩,⟨Z983,(R (R Z5158 u84 84) u107 107),Z983,Z983⟩,⟨(R (R Z1920 u69 69) u117 117),(R (R Z5637 u63 63) u127 127),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u56 (R u40 Z2881 40) 56),Z6740,(R u56 (R u40 Z2881 40) 56),(R u56 (R u40 Z2881 40) 56)⟩⟩,⟨⟨(R u65 Z428 65),Z4469,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5261,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2202,(R (R Z5803 u107 107) u117 117),Z2202,Z2202⟩,⟨(R u62 Z3191 62),Z6885,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R (R Z4936 u63 63) u127 127),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R Z1579 u63 63),(R Z5368 u90 90),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2502 u104 104) u110 110),(R Z6064 u28 28),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3454,Z7181,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3742,Z7494,(R u65 Z32 65)⟩,⟨(R u65 Z851 65),(R (R Z5074 u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1814,(R Z5534 u109 109),Z1814,Z1814⟩,⟨(R u56 Z2683 56),Z6507,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4134 u84 84),(R Z7733 u28 28),(R Z298 u69 69)⟩,⟨(R (R Z1101 u21 21) u30 30),(R (R Z5179 u84 84) u117 117),(R (R Z1101 u21 21) u30 30),(R (R Z1101 u21 21) u30 30)⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z5673 u107 107),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u57 Z2947 57),Z6778,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z512,(R (R (R Z4619 u63 63) u107 107) u127 127),Z512,Z512⟩,⟨Z1372,Z5292,Z1372,Z1372⟩,⟨(R u106 Z2282 106),Z5838,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3321,Z6929,Z3321,Z3321⟩⟩,⟨⟨(R Z677 u30 30),Z4960,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1634,(R Z5401 u90 90),Z1634,Z1634⟩,⟨Z2560,Z6168,Z2560,Z2560⟩,⟨Z3528,Z7246,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3805,Z7532,(R u65 Z64 65)⟩,⟨Z887,(R Z5097 u84 84),Z887,Z887⟩,⟨(R u40 Z1831 40),Z5575,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2740,(R Z6568 u28 28),Z2740,Z2740⟩⟩,⟨⟨(R u71 Z331 71),Z4231,(R Z7757 u28 28),(R u71 Z331 71)⟩,⟨(R u7 Z1139 7),(R (R Z5204 u90 90) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2018 71),(R Z5703 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3020 57),Z6816,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z4691 u63 63) u127 127),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1393,(R Z5316 u90 90),Z1393,Z1393⟩,⟨(R u62 Z2358 62),Z5890,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3357,(R Z6999 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z713 7),Z4991,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1657,Z5431,Z1657,Z1657⟩,⟨(R Z2611 u122 122),Z6244,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3589,Z7293,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3859,(R Z7593 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z941,(R Z5127 u84 84),Z941,Z941⟩,⟨Z1864,Z5602,Z1864,Z1864⟩,⟨(R u126 Z2816 126),Z6708,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4325,Z7812,(R u71 Z365 71)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5239 u109 109),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u57 Z2097 57),(R (R Z5737 u63 63) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3106,Z6849,Z3106,Z3106⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4913 u84 84) u109 109),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1496,(R Z5345 u90 90),Z1496,Z1496⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z5996,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3415,Z7121,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,(R Z5460 u117 117),Z1712,Z1712⟩,⟨Z2645,Z6328,Z2645,Z2645⟩,⟨Z3632,Z7367,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3703,Z7454,(R u1 Z15 1)⟩,⟨(R u76 Z802 76),(R (R Z5057 u84 84) u90 90),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u106 Z1758 106),(R (R Z5502 u63 63) u127 127),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2668,Z6416,Z2668,Z2668⟩⟩,⟨⟨Z271,Z3947,Z7698,Z271⟩,⟨(R Z995 u28 28),(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z1924,(R (R Z5646 u63 63) u127 127),Z1924,Z1924⟩,⟨(R u56 (R u40 Z2888 40) 56),Z6747,(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩⟩,⟨⟨Z440,Z4494,Z440,Z440⟩,⟨Z1341,(R (R Z5267 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2212,(R (R (R Z5816 u63 63) u107 107) u127 127),Z2212,Z2212⟩,⟨(R u126 Z3199 126),Z6890,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z652,(R Z4940 u90 90),Z652,Z652⟩,⟨(R Z1600 u87 87),(R (R (R Z5382 u90 90) u107 107) u109 109),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z2507,Z6087,Z2507,Z2507⟩,⟨Z3471,Z7202,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3757,Z7513,(R u1 Z36 1)⟩,⟨Z864,(R (R (R Z5079 u84 84) u90 90) u107 107),Z864,Z864⟩,⟨Z1818,Z5540,Z1818,Z1818⟩,⟨Z2694,Z6520,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z308 7),(R Z4162 u84 84),(R Z7739 u28 28),(R u7 Z308 7)⟩,⟨(R u85 Z1105 85),(R Z5185 u84 84),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨Z1977,(R Z5680 u109 109),Z1977,Z1977⟩,⟨(R u121 Z2956 121),Z6793,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4646 u63 63) u109 109) u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1376,(R (R Z5297 u63 63) u127 127),Z1376,Z1376⟩,⟨(R u76 Z2286 76),(R (R Z5846 u63 63) u127 127),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3326,Z6953,Z3326,Z3326⟩⟩,⟨⟨Z681,Z4968,Z681,Z681⟩,⟨Z1640,(R Z5406 u90 90),Z1640,Z1640⟩,⟨Z2576,Z6184,Z2576,Z2576⟩,⟨Z3545,(R Z7253 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3826,Z7561,(R u65 Z68 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5107 u84 84) u109 109),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u40 Z1836 40),(R (R Z5586 u63 63) u127 127),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2772,Z6592,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z336 7),(R Z4266 u90 90),(R Z7766 u28 28),(R u7 Z336 7)⟩,⟨Z1182,Z5211,Z1182,Z1182⟩,⟨(R u71 Z2023 71),(R Z5718 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3033 57),Z6832,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z583 76),(R (R (R Z4718 u63 63) u117 117) u127 127),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u76 Z1439 76),(R Z5321 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2370 u42 42),Z5930,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3375,Z7031,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z720 7),(R Z4998 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1666 1),(R (R Z5442 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2620,Z6264,Z2620,Z2620⟩,⟨Z3596,Z7309,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3863,Z7598,(R Z163 u12 12)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5133 u84 84),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R Z1869 u104 104),(R (R Z5617 u107 107) u109 109),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u56 Z2826 56),Z6718,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z387,Z4346,Z7828,Z387⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),Z5245,(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5743 u117 117),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3117,Z6856,Z3117,Z3117⟩⟩,⟨⟨Z606,(R (R Z4917 u84 84) u117 117),Z606,Z606⟩,⟨(R u126 Z1541 126),(R (R (R Z5351 u63 63) u90 90) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2454,Z6020,Z2454,Z2454⟩,⟨Z3424,(R Z7135 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z774,(R (R Z5032 u109 109) u117 117),Z774,Z774⟩,⟨Z1735,(R Z5475 u107 107),Z1735,Z1735⟩,⟨Z2649,Z6357,Z2649,Z2649⟩,⟨Z3642,Z7400,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3727,Z7475,(R u65 Z19 65)⟩,⟨(R u1 Z814 1),(R (R Z5064 u84 84) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1779,(R Z5517 u117 117),Z1779,Z1779⟩,⟨(R u56 Z2673 56),Z6436,(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨Z290,Z4098,Z7705,Z290⟩,⟨(R (R (R u85 (R Z1073 u69 69) 85) u87 87) u117 117),(R (R Z5170 u84 84) u109 109),(R (R (R u85 (R Z1073 u69 69) 85) u87 87) u117 117),(R (R (R u85 (R Z1073 u69 69) 85) u87 87) u117 117)⟩,⟨Z1931,(R Z5654 u107 107),Z1931,Z1931⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z6754 u28 28),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z4534,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1359,(R Z5280 u107 107),Z1359,Z1359⟩,⟨Z2250,(R Z5821 u109 109),Z2250,Z2250⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z6894,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨Z657,(R Z4945 u90 90),Z657,Z657⟩,⟨(R (R Z1605 u87 87) u127 127),(R (R Z5388 u90 90) u107 107),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R u57 Z2516 57),Z6108,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3498,(R Z7217 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3776,Z7518,(R u1 Z40 1)⟩,⟨Z876,(R (R Z5086 u84 84) u90 90),Z876,Z876⟩,⟨(R u40 Z1823 40),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R Z2713 u120 120),Z6532,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4171 u84 84),(R Z7745 u28 28),(R u7 Z315 7)⟩,⟨(R u85 Z1112 85),(R Z5193 u90 90),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5688,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u121 Z2960 121),Z6802,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z531,Z4666,Z531,Z531⟩,⟨Z1384,(R (R Z5302 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2310,Z5855,Z2310,Z2310⟩,⟨Z3333,(R Z6982 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R Z700 u110 110),Z4979,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1646,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z1646,Z1646⟩,⟨Z2585,Z6208,Z2585,Z2585⟩,⟨Z3563,Z7261,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z88,Z3830,Z7581,Z88⟩,⟨Z917,(R Z5116 u84 84),Z917,Z917⟩,⟨Z1847,Z5591,Z1847,Z1847⟩,⟨(R u62 Z2781 62),Z6632,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4291 u90 90),Z7772,(R u7 Z340 7)⟩,⟨(R u56 Z1191 56),Z5217,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u40 Z2041 40),(R Z5725 u109 109),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u121 Z3059 121),Z6838,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4731 u63 63) u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1469 u21 21) u30 30),(R Z5333 u90 90),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2408,Z5964,Z2408,Z2408⟩,⟨Z3382,Z7050,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z733 71),Z5005,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1692 65),Z5449,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2631,Z6284,Z2631,Z2631⟩,⟨Z3611,(R Z7322 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3873,Z7615,(R u76 Z178 76)⟩,⟨(R Z969 u87 87),(R (R Z5140 u84 84) u109 109),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1876,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1876,Z1876⟩,⟨(R u56 Z2832 56),Z6727,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4386 u107 107),Z7837,(R u1 Z396 1)⟩,⟨(R u57 Z1245 57),(R Z5250 u109 109),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R Z5752 u63 63) u127 127),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨(R Z3121 u122 122),Z6865,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z618,Z4922,Z618,Z618⟩,⟨Z1554,(R Z5356 u90 90),Z1554,Z1554⟩,⟨(R u40 Z2465 40),Z6031,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3430,Z7152,Z3430,Z3430⟩⟩,⟨⟨Z782,Z5037,Z782,Z782⟩,⟨Z1741,(R Z5482 u109 109),Z1741,Z1741⟩,⟨Z2656,(R Z6364 u28 28),Z2656,Z2656⟩,⟨Z3649,Z7408,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3675,Z7442,(R u1 Z4 1)⟩,⟨(R u76 Z790 76),(R Z5043 u117 117),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1750,Z5489,Z1750,Z1750⟩,⟨Z2661,Z6395,Z2661,Z2661⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3878,(R Z7689 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z977,(R Z5146 u84 84),Z977,Z977⟩,⟨Z1894,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1894,Z1894⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z6735,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z422 65),Z4450,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),(R (R Z5257 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2194,(R Z5797 u107 107),Z2194,Z2194⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6879,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z628,Z4930,Z628,Z628⟩,⟨Z1564,(R (R Z5365 u90 90) u109 109),Z1564,Z1564⟩,⟨Z2490,Z6048,Z2490,Z2490⟩,⟨Z3449,Z7168,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3737,Z7490,(R u65 Z26 65)⟩,⟨(R u65 Z845 65),(R Z5071 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1791,Z5527,Z1791,Z1791⟩,⟨Z2680,(R Z6496 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z4126 u84 84) u90 90),Z7727,(R Z295 u69 69)⟩,⟨Z1089,(R Z5176 u84 84),Z1089,Z1089⟩,⟨Z1957,(R Z5659 u117 117),Z1957,Z1957⟩,⟨(R u57 Z2944 57),Z6766,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R Z4598 u107 107),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨Z1368,(R (R Z5288 u109 109) u117 117),Z1368,Z1368⟩,⟨(R u106 Z2279 106),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3317,Z6900,Z3317,Z3317⟩⟩,⟨⟨Z670,Z4955,Z670,Z670⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R (R (R Z5396 u63 63) u90 90) u109 109) u127 127),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2542 121),Z6136,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3509,Z7240,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3789,(R Z7527 u28 28),(R u1 Z45 1)⟩,⟨Z881,(R (R Z5093 u84 84) u107 107),Z881,Z881⟩,⟨Z1828,(R Z5568 u117 117),Z1828,Z1828⟩,⟨Z2722,(R Z6555 u28 28),Z2722,Z2722⟩⟩,⟨⟨(R u71 Z322 71),(R Z4191 u90 90),(R Z7752 u28 28),(R u71 Z322 71)⟩,⟨Z1128,(R (R Z5200 u90 90) u109 109),Z1128,Z1128⟩,⟨(R u7 Z1996 7),Z5696,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6809,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z576 76),Z4686,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1390,(R Z5313 u90 90),Z1390,Z1390⟩,⟨Z2320,(R (R (R Z5865 u63 63) u117 117) u127 127),Z2320,Z2320⟩,⟨Z3352,(R Z6994 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z705,Z4985,Z705,Z705⟩,⟨Z1654,Z5425,Z1654,Z1654⟩,⟨(R Z2607 u122 122),Z6232,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3572,Z7287,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3840,(R Z7589 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z935,(R (R Z5123 u84 84) u117 117),Z935,Z935⟩,⟨Z1858,(R Z5599 u107 107),Z1858,Z1858⟩,⟨(R u62 Z2790 62),Z6672,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z361 71),Z4318,Z7791,(R u71 Z361 71)⟩,⟨(R u56 Z1200 56),(R Z5231 u117 117),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u40 Z2052 40),Z5732,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6845 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4908 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1485,(R Z5341 u90 90),Z1485,Z1485⟩,⟨(R Z2427 u63 63),Z5987,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3390,Z7096,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5021 u107 107) u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1701 65),Z5457,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2642,Z6308,Z2642,Z2642⟩,⟨Z3617,(R Z7359 u28 28),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3691,(R Z7449 u28 28),(R u1 Z12 1)⟩,⟨(R u76 Z797 76),(R (R Z5050 u63 63) u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u106 Z1755 106),Z5497,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2665,(R Z6409 u28 28),Z2665,Z2665⟩⟩,⟨⟨Z268,Z3915,(R Z7694 u28 28),Z268⟩,⟨Z986,(R (R Z5159 u84 84) u107 107),Z986,Z986⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),(R Z5639 u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,⟨(R u56 Z2882 56),Z6741,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4478 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5262,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2207,(R (R (R Z5806 u63 63) u107 107) u127 127),Z2207,Z2207⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6886,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R (R Z649 u69 69) u109 109),(R Z4937 u90 90),(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨Z1580,(R (R Z5369 u90 90) u117 117),Z1580,Z1580⟩,⟨(R Z2503 u110 110),Z6068,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3458,Z7193,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3750,Z7497,(R u65 Z33 65)⟩,⟨(R u65 Z853 65),(R (R Z5075 u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1815 u107 107),Z5535,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u56 Z2684 56),Z6508,(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4142 u84 84),(R Z7734 u28 28),(R u7 Z304 7)⟩,⟨(R Z1102 u30 30),(R Z5181 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z5674 u107 107),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u57 Z2948 57),Z6779,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4630 u109 109),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1373,Z5293,Z1373,Z1373⟩,⟨(R u106 (R u76 Z2283 76) 106),(R Z5839 u117 117),(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,⟨Z3322,Z6939,Z3322,Z3322⟩⟩,⟨⟨(R Z678 u30 30),(R Z4962 u117 117),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1635,(R (R (R Z5402 u63 63) u90 90) u127 127),Z1635,Z1635⟩,⟨Z2564,Z6172,Z2564,Z2564⟩,⟨Z3530,Z7247,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3806,Z7536,(R u65 Z65 65)⟩,⟨Z897,(R (R Z5098 u84 84) u117 117),Z897,Z897⟩,⟨Z1833,(R (R Z5576 u63 63) u127 127),Z1833,Z1833⟩,⟨(R Z2741 u21 21),Z6572,(R Z2741 u21 21),(R Z2741 u21 21)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),(R Z4239 u117 117),(R Z7763 u28 28),(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,⟨(R u7 Z1146 7),(R Z5206 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3021 57),(R Z6829 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4706 u63 63) u127 127),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u76 Z1426 76),(R (R Z5318 u90 90) u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u62 Z2362 62),Z5902,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3359,Z7006,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z714 7),(R Z4994 u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1658,Z5432,Z1658,Z1658⟩,⟨(R Z2612 u122 122),Z6252,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3591,Z7298,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z141,Z3860,(R Z7594 u28 28),Z141⟩,⟨Z942,(R (R Z5129 u84 84) u107 107),Z942,Z942⟩,⟨(R Z1865 u104 104),(R Z5604 u117 117),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u126 Z2818 126),Z6712,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4327,Z7813,(R u71 Z366 71)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z5240,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u57 Z2099 57),(R Z5739 u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3114,Z6852,Z3114,Z3114⟩⟩,⟨⟨(R u76 Z597 76),(R Z4914 u84 84),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u126 Z1530 126),(R Z5346 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6004,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3417,Z7124,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z751 71),(R Z5029 u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1718,Z5462,Z1718,Z1718⟩,⟨Z2646,Z6340,Z2646,Z2646⟩,⟨Z3633,Z7370,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3716,Z7457,(R u1 Z16 1)⟩,⟨(R u76 Z803 76),(R Z5058 u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1761,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1761,Z1761⟩,⟨Z2670,Z6420,Z2670,Z2670⟩⟩,⟨⟨Z287,(R (R Z3971 u63 63) u127 127),Z7701,Z287⟩,⟨(R Z996 u28 28),(R (R Z5165 u84 84) u109 109),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u40 Z1925 40),(R Z5648 u117 117),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u56 (R u40 Z2890 40) 56),Z6750,(R u56 (R u40 Z2890 40) 56),(R u56 (R u40 Z2890 40) 56)⟩⟩,⟨⟨Z446,Z4506,Z446,Z446⟩,⟨Z1352,(R (R Z5277 u107 107) u109 109),Z1352,Z1352⟩,⟨Z2242,(R Z5817 u109 109),Z2242,Z2242⟩,⟨(R u126 Z3201 126),(R Z6891 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z653,(R Z4941 u90 90),Z653,Z653⟩,⟨(R (R Z1601 u87 87) u127 127),(R (R Z5383 u90 90) u107 107),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R u57 Z2509 57),Z6092,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3472,Z7204,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,Z7514,(R u1 Z37 1)⟩,⟨Z866,(R (R (R Z5080 u84 84) u90 90) u109 109),Z866,Z866⟩,⟨(R u40 Z1819 40),(R (R Z5541 u63 63) u127 127),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2695,Z6521,Z2695,Z2695⟩⟩,⟨⟨(R u7 Z309 7),(R Z4165 u84 84),(R Z7741 u28 28),(R u7 Z309 7)⟩,⟨(R u85 Z1106 85),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R (R Z5683 u109 109) u117 117),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u121 Z2957 121),Z6795,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z519,(R (R (R Z4647 u63 63) u109 109) u127 127),Z519,Z519⟩,⟨Z1377,Z5298,Z1377,Z1377⟩,⟨(R u76 Z2287 76),(R Z5848 u117 117),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3327,Z6956,Z3327,Z3327⟩⟩,⟨⟨Z683,(R Z4971 u109 109),Z683,Z683⟩,⟨Z1641,(R (R (R Z5407 u63 63) u90 90) u127 127),Z1641,Z1641⟩,⟨Z2581,Z6192,Z2581,Z2581⟩,⟨Z3547,(R Z7254 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3827,(R Z7578 u28 28),(R u65 Z69 65)⟩,⟨(R Z913 u84 84),(R (R Z5111 u84 84) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u40 Z1837 40),Z5587,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6596,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4278 u90 90) u107 107),(R Z7767 u28 28),(R u7 Z337 7)⟩,⟨Z1183,(R Z5213 u107 107),Z1183,Z1183⟩,⟨(R Z2024 u104 104),(R Z5719 u107 107),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z3034 57),Z6835,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z584 76),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5326 u63 63) u90 90) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2401,Z5942,Z2401,Z2401⟩,⟨Z3376,Z7032,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5001 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1668 1),Z5443,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2623,Z6268,Z2623,Z2623⟩,⟨Z3606,Z7313,Z3606,Z3606⟩⟩⟩,⟨⟨⟨Z164,Z3864,Z7603,Z164⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5136 u84 84),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R Z1870 u104 104),(R Z5618 u107 107),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u56 Z2828 56),Z6720,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4355 u117 117),Z7829,(R u1 Z389 1)⟩,⟨Z1235,(R (R Z5246 u63 63) u127 127),Z1235,Z1235⟩,⟨(R u106 Z2164 106),(R (R Z5746 u63 63) u127 127),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z3118 u122 122),Z6859,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z609,(R Z4919 u84 84),Z609,Z609⟩,⟨(R u126 Z1542 126),(R Z5352 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u40 Z2459 40),Z6024,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3425,Z7138,Z3425,Z3425⟩⟩,⟨⟨(R Z779 u12 12),(R Z5034 u109 109),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1736 u42 42),(R Z5476 u107 107),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2651,Z6359,Z2651,Z2651⟩,⟨Z3644,Z7403,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,Z7476,(R u65 Z21 65)⟩,⟨(R u1 Z825 1),(R Z5066 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1787,(R (R Z5520 u63 63) u127 127),Z1787,Z1787⟩,⟨Z2676,Z6440,Z2676,Z2676⟩⟩,⟨⟨Z291,Z4102,Z7708,Z291⟩,⟨(R (R u85 (R Z1074 u69 69) 85) u117 117),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R (R u85 (R Z1074 u69 69) 85) u117 117),(R (R u85 (R Z1074 u69 69) 85) u117 117)⟩,⟨(R u40 Z1935 40),(R Z5655 u109 109),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u57 Z2938 57),Z6757,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R (R Z4549 u63 63) u127 127),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨Z1360,(R (R Z5281 u107 107) u117 117),Z1360,Z1360⟩,⟨Z2259,(R (R (R Z5822 u63 63) u109 109) u127 127),Z2259,Z2259⟩,⟨(R u126 Z3302 126),Z6895,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z659,(R Z4946 u90 90),Z659,Z659⟩,⟨Z1606,(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),Z1606,Z1606⟩,⟨(R u57 Z2518 57),Z6112,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3500,Z7220,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3778,Z7519,(R u1 Z41 1)⟩,⟨Z877,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z877,Z877⟩,⟨(R u40 Z1824 40),(R Z5559 u109 109),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6536 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4175 u84 84) u117 117),(R Z7746 u28 28),(R u7 Z316 7)⟩,⟨Z1113,(R Z5194 u90 90),Z1113,Z1113⟩,⟨(R u7 Z1990 7),(R Z5689 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),Z6803,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4670 u63 63) u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1386,(R (R Z5306 u63 63) u127 127),Z1386,Z1386⟩,⟨Z2313,(R (R Z5856 u63 63) u127 127),Z2313,Z2313⟩,⟨Z3335,Z6988,Z3335,Z3335⟩⟩,⟨⟨(R Z701 u110 110),Z4980,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1649,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1649,Z1649⟩,⟨Z2586,Z6212,Z2586,Z2586⟩,⟨Z3564,Z7262,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3832,Z7584,(R u7 (R u1 Z89 1) 7)⟩,⟨Z919,(R (R Z5118 u84 84) u107 107),Z919,Z919⟩,⟨Z1848,Z5592,Z1848,Z1848⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6644,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4294 u90 90),Z7778,(R u40 (R u7 Z341 7) 40)⟩,⟨Z1193,(R Z5218 u117 117),Z1193,Z1193⟩,⟨(R u56 (R u40 Z2042 40) 56),(R Z5726 u109 109),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z6839 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4904 u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1470 u30 30),(R Z5335 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2412,Z5968,Z2412,Z2412⟩,⟨Z3384,Z7082,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z736 71),Z5006,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1694 65),(R Z5450 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,Z6288,Z2632,Z2632⟩,⟨Z3613,Z7325,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3874,Z7627,(R u76 Z182 76)⟩,⟨Z971,(R Z5141 u84 84),Z971,Z971⟩,⟨Z1877,(R Z5625 u109 109),Z1877,Z1877⟩,⟨Z2837,Z6730,Z2837,Z2837⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4419 u63 63) u127 127),Z7838,(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),Z5251,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R Z5790 u107 107) u109 109),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨(R Z3123 u122 122),Z6866,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z620,Z4925,Z620,Z620⟩,⟨Z1555,(R Z5358 u90 90),Z1555,Z1555⟩,⟨(R u40 Z2469 40),Z6032,(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3441,Z7154,Z3441,Z3441⟩⟩,⟨⟨(R Z783 u12 12),(R Z5038 u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u106 Z1743 106),(R Z5483 u109 109),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2657,Z6368,Z2657,Z2657⟩,⟨Z3651,(R Z7413 u28 28),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3677,Z7443,(R u1 Z5 1)⟩,⟨(R u76 Z791 76),Z5045,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u106 Z1752 106),(R (R Z5493 u63 63) u127 127),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2662,Z6400,Z2662,Z2662⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3879,(R Z7690 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z980,(R (R (R Z5147 u63 63) u84 84) u127 127),Z980,Z980⟩,⟨Z1897,Z5632,Z1897,Z1897⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z6737,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4466 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),(R Z5259 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2196,(R (R Z5798 u107 107) u117 117),Z2196,Z2196⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6881,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z631,Z4931,Z631,Z631⟩,⟨Z1574,(R Z5366 u90 90),Z1574,Z1574⟩,⟨Z2499,Z6052,Z2499,Z2499⟩,⟨Z3451,Z7173,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3738,(R Z7491 u28 28),(R u65 Z27 65)⟩,⟨(R u65 Z847 65),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1797,(R (R Z5531 u63 63) u127 127),Z1797,Z1797⟩,⟨Z2681,Z6500,Z2681,Z2681⟩⟩,⟨⟨(R Z296 u69 69),(R Z4130 u84 84),Z7728,(R Z296 u69 69)⟩,⟨(R (R Z1098 u21 21) u30 30),(R (R (R Z5177 u63 63) u84 84) u127 127),(R (R Z1098 u21 21) u30 30),(R (R Z1098 u21 21) u30 30)⟩,⟨Z1969,Z5661,Z1969,Z1969⟩,⟨(R u57 Z2945 57),Z6768,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u106 Z484 106),(R Z4602 u107 107),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1369,(R Z5290 u109 109),Z1369,Z1369⟩,⟨(R u106 Z2280 106),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3318,(R Z6922 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R Z673 u30 30),(R Z4958 u109 109),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5397 u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2547 121),Z6156,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3512,Z7241,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3801,(R Z7528 u28 28),(R u65 Z62 65)⟩,⟨Z882,(R Z5095 u84 84),Z882,Z882⟩,⟨(R u40 Z1829 40),(R (R Z5571 u63 63) u127 127),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2725,(R Z6559 u28 28),Z2725,Z2725⟩⟩,⟨⟨(R u71 Z327 71),Z4195,(R Z7753 u28 28),(R u71 Z327 71)⟩,⟨(R u7 Z1135 7),(R Z5201 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),(R (R Z5697 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6811,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z4689 u63 63) u127 127),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1391,(R Z5314 u90 90),Z1391,Z1391⟩,⟨(R u62 Z2351 62),(R (R Z5868 u63 63) u127 127),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3353,(R Z6995 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z707 7),(R Z4987 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1655,(R Z5427 u117 117),Z1655,Z1655⟩,⟨(R Z2608 u122 122),Z6236,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3574,Z7288,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3854,(R Z7590 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z938,(R Z5125 u84 84),Z938,Z938⟩,⟨Z1859,(R Z5600 u109 109),Z1859,Z1859⟩,⟨(R u62 Z2792 62),Z6689,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z362 71),Z4319,Z7796,(R u71 Z362 71)⟩,⟨Z1203,(R (R Z5234 u63 63) u127 127),Z1203,Z1203⟩,⟨Z2083,(R Z5734 u117 117),Z2083,Z2083⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6846 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4910 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u85 Z1487 85),(R (R Z5343 u90 90) u107 107),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z5988,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3412,(R Z7097 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z746 71),(R Z5023 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),Z5458,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2643,(R Z6312 u28 28),Z2643,Z2643⟩,⟨Z3619,(R Z7360 u28 28),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3692,(R Z7450 u28 28),(R u1 Z13 1)⟩,⟨Z799,(R (R (R Z5053 u63 63) u117 117) u127 127),Z799,Z799⟩,⟨(R u106 Z1756 106),(R (R Z5498 u63 63) u127 127),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2666,(R Z6411 u28 28),Z2666,Z2666⟩⟩,⟨⟨Z269,Z3923,(R Z7695 u28 28),Z269⟩,⟨Z989,(R (R Z5160 u84 84) u107 107),Z989,Z989⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z5641,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R u56 (R u40 Z2884 40) 56),Z6744,(R u56 (R u40 Z2884 40) 56),(R u56 (R u40 Z2884 40) 56)⟩⟩,⟨⟨(R u65 Z431 65),Z4486,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1312 u28 28),(R Z5264 u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2208,(R (R (R Z5810 u63 63) u107 107) u127 127),Z2208,Z2208⟩,⟨(R u126 Z3195 126),Z6887,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R Z4938 u90 90),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨Z1585,(R Z5371 u90 90),Z1585,Z1585⟩,⟨(R (R Z2504 u104 104) u110 110),Z6076,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3469,Z7195,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3754,Z7499,(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 (R u65 Z854 65) 85),(R (R Z5076 u84 84) u90 90),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨(R Z1816 u107 107),Z5536,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u56 Z2685 56),Z6512,(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4146 u84 84),(R Z7737 u28 28),(R u7 Z305 7)⟩,⟨(R u85 Z1103 85),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R Z1975 u110 110),(R (R Z5676 u107 107) u117 117),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2954 121),Z6786,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4635 u109 109) u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1374,(R Z5294 u117 117),Z1374,Z1374⟩,⟨(R u106 (R u76 Z2284 76) 106),Z5841,(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3323,Z6948,Z3323,Z3323⟩⟩,⟨⟨Z679,(R (R Z4965 u63 63) u127 127),Z679,Z679⟩,⟨Z1637,(R Z5403 u90 90),Z1637,Z1637⟩,⟨Z2567,Z6176,Z2567,Z2567⟩,⟨Z3531,(R Z7248 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3808,Z7548,(R u65 Z66 65)⟩,⟨Z909,(R Z5100 u84 84),Z909,Z909⟩,⟨Z1834,(R (R Z5580 u63 63) u127 127),Z1834,Z1834⟩,⟨(R Z2743 u21 21),Z6576,(R Z2743 u21 21),(R Z2743 u21 21)⟩⟩,⟨⟨Z334,(R (R Z4251 u63 63) u127 127),(R Z7764 u28 28),Z334⟩,⟨(R u7 Z1148 7),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2021 71),(R (R Z5707 u63 63) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3022 57),Z6830,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4707 u63 63) u127 127),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1427,(R (R Z5319 u90 90) u109 109),Z1427,Z1427⟩,⟨(R u62 Z2364 62),Z5910,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3372,Z7018,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z716 7),Z4995,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,Z5436,Z1659,Z1659⟩,⟨Z2613,(R Z6256 u28 28),Z2613,Z2613⟩,⟨Z3594,Z7300,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z160,Z3861,(R Z7595 u28 28),Z160⟩,⟨Z943,(R Z5131 u84 84),Z943,Z943⟩,⟨(R Z1866 u104 104),Z5606,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6713,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4334 u107 107),Z7815,(R u71 Z368 71)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),Z5241,(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R Z2105 u42 42),Z5741,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3115,Z6853,Z3115,Z3115⟩⟩,⟨⟨(R u76 Z598 76),(R Z4915 u84 84),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u126 Z1535 126),(R Z5347 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6008,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3420,Z7126,Z3420,Z3420⟩⟩,⟨⟨Z754,(R Z5030 u109 109),Z754,Z754⟩,⟨Z1724,(R (R Z5463 u63 63) u127 127),Z1724,Z1724⟩,⟨Z2647,Z6348,Z2647,Z2647⟩,⟨Z3635,Z7377,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3722,Z7458,(R u1 Z17 1)⟩,⟨Z808,(R Z5059 u84 84),Z808,Z808⟩,⟨Z1765,(R (R Z5508 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u56 Z2671 56),Z6424,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨Z288,(R Z4057 u90 90),Z7702,Z288⟩,⟨(R u85 Z1054 85),(R (R Z5166 u84 84) u109 109),(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨(R u40 Z1926 40),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u56 (R u40 Z2894 40) 56),Z6751,(R u56 (R u40 Z2894 40) 56),(R u56 (R u40 Z2894 40) 56)⟩⟩,⟨⟨Z457,(R (R Z4510 u63 63) u127 127),Z457,Z457⟩,⟨Z1353,(R Z5278 u107 107),Z1353,Z1353⟩,⟨Z2247,(R Z5818 u109 109),Z2247,Z2247⟩,⟨(R u126 Z3203 126),Z6892,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z654,(R (R Z4943 u90 90) u107 107),Z654,Z654⟩,⟨(R (R Z1603 u87 87) u127 127),(R (R Z5384 u90 90) u107 107),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R u57 Z2512 57),Z6100,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3488,Z7208,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,Z7515,(R u1 Z38 1)⟩,⟨Z873,(R (R Z5081 u84 84) u90 90),Z873,Z873⟩,⟨Z1820,(R (R Z5551 u107 107) u109 109),Z1820,Z1820⟩,⟨Z2700,Z6524,Z2700,Z2700⟩⟩,⟨⟨(R u7 Z312 7),(R Z4166 u84 84),(R Z7742 u28 28),(R u7 Z312 7)⟩,⟨(R u85 Z1108 85),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R (R (R Z5686 u63 63) u109 109) u127 127),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u121 Z2958 121),(R Z6796 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z522 76),Z4650,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1379,(R Z5299 u117 117),Z1379,Z1379⟩,⟨(R u76 Z2288 76),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3328,(R Z6961 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z689,Z4972,Z689,Z689⟩,⟨Z1642,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1642,Z1642⟩,⟨Z2582,(R Z6196 u28 28),Z2582,Z2582⟩,⟨Z3548,(R Z7255 u28 28),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3828,Z7579,(R u65 Z70 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5113 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1838,(R Z5589 u107 107),Z1838,Z1838⟩,⟨(R u62 Z2777 62),Z6600,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4289 u90 90),(R Z7768 u28 28),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1187,Z5215,Z1187,Z1187⟩,⟨(R u40 Z2035 40),(R (R Z5721 u107 107) u117 117),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u121 Z3046 121),Z6836,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4729 u63 63) u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1447,(R Z5327 u90 90),Z1447,Z1447⟩,⟨Z2402,Z5956,Z2402,Z2402⟩,⟨Z3378,Z7033,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z723 7),(R Z5003 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),(R Z5445 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2625,Z6272,Z2625,Z2625⟩,⟨Z3609,Z7316,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3866,Z7604,(R Z165 u12 12)⟩,⟨(R Z967 u84 84),(R (R (R Z5137 u63 63) u84 84) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1871,(R Z5619 u107 107),Z1871,Z1871⟩,⟨(R u56 Z2829 56),(R Z6721 u28 28),(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4366 u63 63) u127 127),Z7830,(R u1 Z392 1)⟩,⟨(R u57 Z1239 57),Z5247,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2171 106),(R Z5748 u117 117),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3119 u122 122),Z6861,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z612,(R (R (R Z4920 u63 63) u84 84) u127 127),Z612,Z612⟩,⟨(R u126 Z1546 126),(R (R Z5354 u90 90) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2461,Z6028,Z2461,Z2461⟩,⟨Z3427,Z7142,Z3427,Z3427⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z5035 u63 63) u109 109) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1738 u42 42),(R (R (R Z5480 u63 63) u107 107) u127 127),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2652,Z6360,Z2652,Z2652⟩,⟨Z3645,Z7404,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3732,Z7484,(R u65 Z22 65)⟩,⟨(R u1 Z827 1),(R Z5067 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1788,Z5521,Z1788,Z1788⟩,⟨(R u56 Z2677 56),Z6444,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨Z292,(R (R Z4118 u63 63) u127 127),Z7714,Z292⟩,⟨(R (R (R u85 (R Z1075 u69 69) 85) u87 87) u117 117),(R Z5172 u84 84),(R (R (R u85 (R Z1075 u69 69) 85) u87 87) u117 117),(R (R (R u85 (R Z1075 u69 69) 85) u87 87) u117 117)⟩,⟨(R u40 Z1937 40),Z5656,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u57 Z2939 57),Z6760,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u106 Z473 106),(R (R Z4551 u63 63) u127 127),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R Z1363 u28 28),(R Z5283 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2264 u12 12) u42 42),(R (R Z5824 u109 109) u117 117),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R u126 Z3303 126),Z6897,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z663,(R Z4950 u90 90),Z663,Z663⟩,⟨Z1614,(R (R Z5390 u90 90) u109 109),Z1614,Z1614⟩,⟨(R u57 Z2521 57),Z6116,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3501,Z7223,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3780,Z7520,(R u1 Z42 1)⟩,⟨Z878,(R Z5088 u84 84),Z878,Z878⟩,⟨(R u40 Z1825 40),(R (R Z5562 u109 109) u117 117),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6544 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4182 u84 84),(R Z7747 u28 28),(R u7 Z317 7)⟩,⟨Z1114,(R Z5195 u90 90),Z1114,Z1114⟩,⟨(R u7 Z1992 7),Z5691,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),Z6804,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4671 u63 63) u127 127),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1387,(R Z5308 u117 117),Z1387,Z1387⟩,⟨Z2316,(R Z5858 u117 117),Z2316,Z2316⟩,⟨Z3339,Z6989,Z3339,Z3339⟩⟩,⟨⟨(R Z702 u110 110),(R Z4982 u107 107),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1650,Z5420,Z1650,Z1650⟩,⟨Z2596,Z6220,Z2596,Z2596⟩,⟨Z3566,Z7274,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3833,Z7586,(R u7 (R u1 Z99 1) 7)⟩,⟨Z922,(R (R Z5119 u84 84) u109 109),Z922,Z922⟩,⟨Z1852,Z5593,Z1852,Z1852⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6652,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4306 u90 90),Z7779,(R u7 Z342 7)⟩,⟨(R u56 Z1195 56),Z5220,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u56 (R u40 Z2044 40) 56),(R (R Z5728 u109 109) u117 117),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨Z3071,(R Z6840 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z4905 u84 84) u90 90),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R Z1472 u21 21) u30 30),(R Z5338 u90 90),(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨(R Z2422 u63 63),Z5972,(R Z2422 u63 63),(R Z2422 u63 63)⟩,⟨Z3385,Z7084,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z739 71),Z5007,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1695 65),(R (R Z5453 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2634,Z6292,Z2634,Z2634⟩,⟨Z3614,Z7346,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3875,Z7630,(R u76 Z185 76)⟩,⟨Z973,(R Z5142 u84 84),Z973,Z973⟩,⟨Z1879,(R Z5626 u109 109),Z1879,Z1879⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6731,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z415 65),Z4422,Z7849,(R u65 Z415 65)⟩,⟨(R u121 Z1274 121),Z5252,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R u106 Z2186 106) u122 122),(R (R (R Z5792 u107 107) u109 109) u117 117),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3124,Z6867,Z3124,Z3124⟩⟩,⟨⟨Z621,Z4926,Z621,Z621⟩,⟨Z1556,(R Z5361 u90 90),Z1556,Z1556⟩,⟨(R u40 Z2472 40),Z6036,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3443,Z7155,Z3443,Z3443⟩⟩,⟨⟨(R Z784 u12 12),Z5040,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1744,(R (R Z5484 u109 109) u117 117),Z1744,Z1744⟩,⟨Z2658,Z6376,Z2658,Z2658⟩,⟨Z3661,Z7416,Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3689,(R Z7444 u28 28),(R u1 Z6 1)⟩,⟨(R u76 Z795 76),(R (R Z5046 u63 63) u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u106 Z1753 106),Z5494,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2663,Z6407,Z2663,Z2663⟩⟩,⟨⟨Z247,Z3881,(R Z7691 u28 28),Z247⟩,⟨Z982,(R (R (R Z5157 u84 84) u107 107) u109 109),Z982,Z982⟩,⟨(R (R Z1919 u69 69) u109 109),(R Z5634 u117 117),(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6738 u28 28),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4467 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1282 u90 90),(R Z5260 u109 109),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2198,(R (R (R Z5801 u63 63) u107 107) u127 127),Z2198,Z2198⟩,⟨(R u62 Z3181 62),Z6884,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z646 u69 69),(R Z4933 u117 117),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1578 u63 63),(R Z5367 u90 90),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2501 u104 104) u110 110),Z6060,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3452,Z7179,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3739,Z7493,(R u65 Z31 65)⟩,⟨(R u85 (R u65 Z849 65) 85),(R (R Z5073 u84 84) u90 90),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨(R Z1813 u107 107),(R Z5533 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2682,Z6503,Z2682,Z2682⟩⟩,⟨⟨(R Z297 u69 69),(R Z4131 u84 84),Z7729,(R Z297 u69 69)⟩,⟨(R (R Z1100 u21 21) u30 30),(R Z5178 u84 84),(R (R Z1100 u21 21) u30 30),(R (R Z1100 u21 21) u30 30)⟩,⟨(R (R Z1971 u104 104) u110 110),(R (R Z5662 u63 63) u127 127),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u57 Z2946 57),Z6772,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z493,(R (R (R Z4618 u63 63) u107 107) u127 127),Z493,Z493⟩,⟨Z1370,(R (R (R Z5291 u63 63) u109 109) u127 127),Z1370,Z1370⟩,⟨(R u106 (R u76 Z2281 76) 106),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3319,Z6925,Z3319,Z3319⟩⟩,⟨⟨(R Z676 u30 30),Z4959,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5399 u90 90) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),Z6160,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3515,Z7242,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3803,(R Z7529 u28 28),(R u65 Z63 65)⟩,⟨Z885,(R Z5096 u84 84),Z885,Z885⟩,⟨(R u40 Z1830 40),(R Z5573 u117 117),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2731,(R Z6560 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R u71 Z329 71),Z4229,(R Z7755 u28 28),(R u71 Z329 71)⟩,⟨(R u7 Z1137 7),(R Z5202 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2016 71),(R (R Z5701 u63 63) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6814,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z4690 u63 63) u127 127),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1392,(R Z5315 u90 90),Z1392,Z1392⟩,⟨(R u62 Z2356 62),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3355,(R Z6997 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4990 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1656,(R (R Z5430 u63 63) u127 127),Z1656,Z1656⟩,⟨(R Z2610 u122 122),Z6240,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3579,Z7289,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3858,(R Z7591 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z940,(R (R (R Z5126 u63 63) u84 84) u127 127),Z940,Z940⟩,⟨Z1860,Z5601,Z1860,Z1860⟩,⟨(R u126 Z2815 126),Z6692,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4322,Z7799,(R u71 Z363 71)⟩,⟨Z1222,(R Z5238 u107 107),Z1222,Z1222⟩,⟨(R u57 Z2095 57),Z5736,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3104,(R Z6847 u28 28),Z3104,Z3104⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4912 u84 84) u107 107),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u85 Z1490 85),(R (R Z5344 u90 90) u109 109),(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R (R Z2449 u107 107) u109 109),(R Z5992 u28 28),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3413,Z7100,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5025 u107 107) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),Z5459,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2644,Z6316,Z2644,Z2644⟩,⟨Z3620,Z7366,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3696,(R Z7451 u28 28),(R u1 Z14 1)⟩,⟨Z800,(R (R Z5056 u63 63) u127 127),Z800,Z800⟩,⟨Z1757,(R Z5499 u117 117),Z1757,Z1757⟩,⟨(R u56 Z2667 56),(R Z6412 u28 28),(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨Z270,(R Z3939 u107 107),(R Z7696 u28 28),Z270⟩,⟨(R Z992 u28 28),(R (R (R Z5161 u84 84) u107 107) u117 117),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R Z5642 u63 63) u127 127),(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,⟨(R u56 Z2885 56),Z6745,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z436,Z4490,Z436,Z436⟩,⟨(R (R Z1314 u28 28) u30 30),Z5266,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2210,(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),Z2210,Z2210⟩,⟨(R u126 Z3197 126),Z6888,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z651 u69 69) u109 109),(R Z4939 u90 90),(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨Z1591,(R (R (R Z5372 u63 63) u90 90) u127 127),Z1591,Z1591⟩,⟨(R (R Z2506 u104 104) u110 110),Z6080,(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,⟨Z3470,Z7200,Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z35,Z3756,(R Z7512 u28 28),Z35⟩,⟨(R u85 (R u65 Z856 65) 85),(R (R Z5077 u84 84) u90 90),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨(R Z1817 u107 107),(R Z5538 u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2686,Z6519,Z2686,Z2686⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4154 u84 84) u107 107),(R Z7738 u28 28),(R u7 Z306 7)⟩,⟨(R u85 Z1104 85),(R (R Z5183 u84 84) u117 117),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R (R Z1976 u104 104) u110 110),(R (R (R Z5679 u63 63) u107 107) u127 127),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u121 Z2955 121),Z6789,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z517 u12 12),(R (R (R Z4645 u63 63) u109 109) u127 127),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1375,Z5296,Z1375,Z1375⟩,⟨Z2285,(R (R Z5842 u63 63) u127 127),Z2285,Z2285⟩,⟨Z3324,(R Z6949 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z680,Z4967,Z680,Z680⟩,⟨Z1638,(R (R Z5404 u90 90) u117 117),Z1638,Z1638⟩,⟨Z2570,Z6180,Z2570,Z2570⟩,⟨Z3534,(R Z7250 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,Z7549,(R u65 Z67 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5101 u63 63) u84 84) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u40 Z1835 40),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R Z2744 u21 21),Z6580,(R Z2744 u21 21),(R Z2744 u21 21)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4254 u90 90),(R Z7765 u28 28),(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),Z5208,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2022 71),(R (R Z5717 u107 107) u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3032 57),Z6831,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z582 76),(R (R (R Z4717 u63 63) u117 117) u127 127),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u76 Z1430 76),(R Z5320 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u62 Z2368 62),Z5926,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3373,Z7024,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z719 7),Z4997,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1663 1),Z5437,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2619,Z6260,Z2619,Z2619⟩,⟨Z3595,Z7307,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3862,(R Z7596 u28 28),(R Z162 u12 12)⟩,⟨Z958,(R Z5132 u84 84),Z958,Z958⟩,⟨Z1868,(R (R Z5607 u63 63) u127 127),Z1868,Z1868⟩,⟨Z2825,Z6717,Z2825,Z2825⟩⟩,⟨⟨(R Z386 u104 104),Z4342,Z7827,(R Z386 u104 104)⟩,⟨(R (R Z1232 u87 87) u120 120),(R Z5243 u117 117),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z5742 u63 63) u127 127),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3116,Z6854,Z3116,Z3116⟩⟩,⟨⟨Z599,(R Z4916 u84 84),Z599,Z599⟩,⟨(R u126 Z1536 126),(R Z5350 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z6016,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3422,(R Z7130 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z758,(R Z5031 u109 109),Z758,Z758⟩,⟨(R Z1734 u42 42),(R Z5474 u107 107),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2648,Z6352,Z2648,Z2648⟩,⟨Z3641,Z7392,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3725,Z7470,(R u1 Z18 1)⟩,⟨Z811,(R Z5060 u84 84),Z811,Z811⟩,⟨Z1773,Z5509,Z1773,Z1773⟩,⟨(R u56 Z2672 56),Z6428,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨Z289,(R Z4086 u107 107),Z7703,Z289⟩,⟨(R (R (R u85 (R Z1072 u69 69) 85) u87 87) u117 117),(R (R (R Z5168 u84 84) u109 109) u117 117),(R (R (R u85 (R Z1072 u69 69) 85) u87 87) u117 117),(R (R (R u85 (R Z1072 u69 69) 85) u87 87) u117 117)⟩,⟨(R u40 Z1928 40),(R (R Z5652 u63 63) u127 127),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u56 (R u40 Z2897 40) 56),Z6753,(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩⟩,⟨⟨(R Z461 u12 12),Z4530,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1358,(R Z5279 u107 107),Z1358,Z1358⟩,⟨Z2248,(R (R Z5819 u109 109) u117 117),Z2248,Z2248⟩,⟨(R u126 Z3208 126),Z6893,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z656,(R (R Z4944 u90 90) u109 109),Z656,Z656⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R (R Z5386 u90 90) u107 107) u117 117),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u57 Z2515 57),Z6104,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3489,Z7216,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3775,Z7516,(R u1 Z39 1)⟩,⟨Z875,(R (R Z5082 u84 84) u90 90),Z875,Z875⟩,⟨Z1822,(R Z5552 u107 107),Z1822,Z1822⟩,⟨Z2706,Z6527,Z2706,Z2706⟩⟩,⟨⟨(R u7 Z314 7),(R Z4170 u84 84),(R Z7744 u28 28),(R u7 Z314 7)⟩,⟨(R u85 Z1110 85),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5687,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u121 Z2959 121),Z6799,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z525 76),Z4654,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1381,Z5301,Z1381,Z1381⟩,⟨Z2304,(R (R Z5852 u63 63) u127 127),Z2304,Z2304⟩,⟨Z3331,Z6967,Z3331,Z3331⟩⟩,⟨⟨Z692,(R (R Z4978 u63 63) u127 127),Z692,Z692⟩,⟨Z1643,(R (R Z5413 u90 90) u117 117),Z1643,Z1643⟩,⟨Z2584,Z6200,Z2584,Z2584⟩,⟨Z3550,Z7258,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3829,Z7580,(R u65 Z71 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5114 u63 63) u84 84) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1846,(R Z5590 u109 109),Z1846,Z1846⟩,⟨(R u62 Z2780 62),Z6628,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4290 u90 90),Z7769,(R u7 Z339 7)⟩,⟨(R u56 Z1189 56),Z5216,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u56 (R u40 Z2036 40) 56),(R (R (R Z5724 u63 63) u107 107) u127 127),(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨(R u121 Z3048 121),Z6837,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4730 u63 63) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1459,(R (R Z5332 u90 90) u109 109),Z1459,Z1459⟩,⟨Z2406,Z5960,Z2406,Z2406⟩,⟨Z3380,Z7046,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z725 7),(R Z5004 u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1689 65),Z5447,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2626,Z6280,Z2626,Z2626⟩,⟨Z3610,Z7317,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3868,Z7614,(R Z166 u12 12)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z5139 u84 84) u107 107),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1873,(R (R Z5621 u107 107) u117 117),Z1873,Z1873⟩,⟨(R u56 Z2831 56),Z6724,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4367 u63 63) u127 127),Z7831,(R u1 Z395 1)⟩,⟨(R u57 Z1242 57),(R Z5249 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2177 106),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z3120 u122 122),Z6863,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z615,(R Z4921 u90 90),Z615,Z615⟩,⟨Z1553,(R (R Z5355 u90 90) u109 109),Z1553,Z1553⟩,⟨(R u40 Z2463 40),Z6029,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3428,Z7145,Z3428,Z3428⟩⟩,⟨⟨(R Z781 u12 12),Z5036,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u106 Z1740 106),(R Z5481 u109 109),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2655,(R Z6363 u28 28),Z2655,Z2655⟩,⟨Z3647,Z7405,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,Z7486,(R u65 Z23 65)⟩,⟨(R u65 Z840 65),(R Z5068 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1789,(R Z5524 u109 109),Z1789,Z1789⟩,⟨(R u56 Z2678 56),Z6448,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨Z293,(R (R Z4119 u63 63) u127 127),Z7716,Z293⟩,⟨Z1076,(R Z5173 u84 84),Z1076,Z1076⟩,⟨(R u40 Z1939 40),Z5657,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u57 Z2941 57),Z6763,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4590 u107 107) u109 109),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1364 u28 28),(R (R (R Z5284 u63 63) u107 107) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z5826 u109 109),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨(R u126 Z3306 126),Z6898,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z665,(R (R (R Z4951 u63 63) u90 90) u127 127),Z665,Z665⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5391 u90 90) u109 109),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),Z6120,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3503,Z7224,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3783,Z7521,(R u1 Z43 1)⟩,⟨Z879,(R Z5090 u84 84),Z879,Z879⟩,⟨Z1826,(R (R (R Z5565 u63 63) u109 109) u127 127),Z1826,Z1826⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6548 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4186 u63 63) u84 84) u127 127),(R Z7750 u28 28),(R u71 Z319 71)⟩,⟨Z1118,(R Z5197 u90 90),Z1118,Z1118⟩,⟨(R u7 Z1993 7),(R (R Z5692 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),Z6807,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z574 76),Z4674,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1388,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1388,Z1388⟩,⟨Z2318,(R (R (R Z5859 u63 63) u117 117) u127 127),Z2318,Z2318⟩,⟨Z3341,Z6990,Z3341,Z3341⟩⟩,⟨⟨(R Z703 u110 110),(R Z4983 u109 109),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1652,(R Z5423 u109 109),Z1652,Z1652⟩,⟨Z2598,Z6224,Z2598,Z2598⟩,⟨Z3568,Z7276,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3835,Z7587,(R u7 (R u1 Z100 1) 7)⟩,⟨Z924,(R Z5120 u84 84),Z924,Z924⟩,⟨Z1853,(R Z5594 u117 117),Z1853,Z1853⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6664,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R (R Z4310 u63 63) u90 90) u127 127),Z7780,(R u40 (R u7 Z343 7) 40)⟩,⟨(R u56 Z1197 56),(R (R Z5221 u63 63) u127 127),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u40 Z2045 40),(R Z5730 u109 109),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R Z3092 u64 64),(R Z6841 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4906 u84 84),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1476,(R (R (R Z5339 u63 63) u90 90) u127 127),Z1476,Z1476⟩,⟨(R Z2425 u63 63),Z5976,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3386,Z7088,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z740 71),(R Z5008 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1698 65),(R Z5455 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2635,Z6296,Z2635,Z2635⟩,⟨Z3615,(R Z7353 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3876,Z7631,(R Z190 u84 84)⟩,⟨Z974,(R Z5143 u84 84),Z974,Z974⟩,⟨Z1885,(R (R Z5628 u109 109) u117 117),Z1885,Z1885⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z6733,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4434 u107 107),Z7851,(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),Z5253,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R (R Z5795 u63 63) u107 107) u109 109) u127 127),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6870,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z625,(R Z4928 u107 107),Z625,Z625⟩,⟨Z1558,(R (R (R Z5362 u63 63) u90 90) u127 127),Z1558,Z1558⟩,⟨(R Z2477 u64 64),Z6040,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3445,Z7156,Z3445,Z3445⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z5041 u63 63) u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u106 Z1746 106),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2659,Z6380,Z2659,Z2659⟩,⟨Z3663,(R Z7434 u28 28),Z3663,Z3663⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41382 ok41382)
