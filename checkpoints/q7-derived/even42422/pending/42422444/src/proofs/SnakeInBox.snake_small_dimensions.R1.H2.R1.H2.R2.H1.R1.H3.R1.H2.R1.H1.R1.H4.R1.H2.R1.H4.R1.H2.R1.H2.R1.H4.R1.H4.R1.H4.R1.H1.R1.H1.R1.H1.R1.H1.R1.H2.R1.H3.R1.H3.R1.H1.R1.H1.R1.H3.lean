import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s11012 : Store4 := (node (node (node (node (node (lf 1204357) (lf 1486237360290619458) (lf 1204357) (lf 1204357)) (node (lf 10134659219) (lf 15101321375) (lf 10134659219) (lf 10134659219)) (node (lf 1368227) (lf 2105593) (lf 1368227) (lf 1368227)) (node (lf 105015911211163) (lf 105565330604086) (lf 105015911211163) (lf 105015911211163))) (node (node (lf 10000375941) (lf 6375989323) (lf 10000375941) (lf 10000375941)) (node (lf 12215107735) (lf 16040911015) (lf 12215107735) (lf 12215107735)) (node (lf 4228259887) (lf 3162383) (lf 4228259887) (lf 4228259887)) (node (lf 12819292335) (lf 936849886690279432) (lf 12819292335) (lf 12819292335))) (node (node (lf 385041) (lf 14027399313) (lf 385041) (lf 385041)) (node (lf 103914386186381) (lf 1958095) (lf 103914386186381) (lf 103914386186381)) (node (lf 12886352046) (lf 3522881) (lf 12886352046) (lf 12886352046)) (node (lf 13624729795) (lf 828750302701420570) (lf 13624729795) (lf 13624729795))) (node (node (lf 5435957257) (lf 15101272265) (lf 5435957257) (lf 5435957257)) (node (lf 14966595743) (lf 16577781943) (lf 14966595743) (lf 14966595743)) (node (lf 135802505339063) (lf 3285391) (lf 135802505339063) (lf 135802505339063)) (node (lf 48933166964745) (lf 1071957877524906022) (lf 48933166964745) (lf 48933166964745)))) (node (node (node (lf 1597587) (lf 1663171) (lf 1597587) (lf 1597587)) (node (lf 10403111059) (lf 53332689952801) (lf 10403111059) (lf 10403111059)) (node (lf 12013887651) (lf 17249018049) (lf 12013887651) (lf 12013887651)) (node (lf 855786745484361882) (lf 126458870415456) (lf 855786745484361882) (lf 855786745484361882))) (node (node (lf 1188989885118226436) (lf 14027448519) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 837756402579759250) (lf 2040039) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 7449600047) (lf 3227925) (lf 7449600047) (lf 7449600047)) (node (lf 35738356162593) (lf 972852292208853000) (lf 35738356162593) (lf 35738356162593))) (node (node (lf 1695889) (lf 1728659) (lf 1695889) (lf 1695889)) (node (lf 720662262378037388) (lf 2023635) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1466419) (lf 3227973) (lf 1466419) (lf 1466419)) (node (lf 12027736546106405347394) (lf 101165807730720) (lf 12027736546106405347394) (lf 12027736546106405347394))) (node (node (lf 11879456909) (lf 1794139) (lf 11879456909) (lf 11879456909)) (node (lf 12819095703) (lf 25233924184) (lf 12819095703) (lf 12819095703)) (node (lf 9076653869361651925142) (lf 3539321) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48933703852041) (lf 891809487940780080) (lf 48933703852041) (lf 48933703852041)))) (node (node (node (lf 1409359877) (lf 13960298636) (lf 1409359877) (lf 1409359877)) (node (lf 14161240211) (lf 123710025179297) (lf 14161240211) (lf 14161240211)) (node (lf 126455515504802) (lf 3227913) (lf 126455515504802) (lf 126455515504802)) (node (lf 105565801365660) (lf 828750301493461000) (lf 105565801365660) (lf 105565801365660))) (node (node (lf 13422952585) (lf 14966972619) (lf 13422952585) (lf 13422952585)) (node (lf 1286173) (lf 16644882632) (lf 1286173) (lf 1286173)) (node (lf 12819226795) (lf 3178785) (lf 12819226795) (lf 12819226795)) (node (lf 141300197630113) (lf 828747003226963980) (lf 141300197630113) (lf 141300197630113))) (node (node (lf 113261375897744) (lf 14497235092) (lf 113261375897744) (lf 113261375897744)) (node (lf 4228128799) (lf 991351) (lf 4228128799) (lf 4228128799)) (node (lf 12282388643) (lf 3195211) (lf 12282388643) (lf 12282388643)) (node (lf 126457663258823) (lf 828759099599880230) (lf 126457663258823) (lf 126457663258823))) (node (node (lf 14026940553) (lf 122060489244874) (lf 14026940553) (lf 14026940553)) (node (lf 10625612834976808796176) (lf 1153058410315055288) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 136902151184567) (lf 100066027552796) (lf 136902151184567) (lf 136902151184567)) (node (lf 14564270279) (lf 114361557975108) (lf 14564270279) (lf 14564270279)))) (node (node (node (lf 4630683653) (lf 5436465223) (lf 4630683653) (lf 4630683653)) (node (lf 10537312389) (lf 123709622460577) (lf 10537312389) (lf 10537312389)) (node (lf 12550758563) (lf 3195149) (lf 12550758563) (lf 12550758563)) (node (lf 12953575611) (lf 7305703361494888349704) (lf 12953575611) (lf 12953575611))) (node (node (lf 147336437301261) (lf 16040845519) (lf 147336437301261) (lf 147336437301261)) (node (lf 18143888187405) (lf 1654954) (lf 18143888187405) (lf 18143888187405)) (node (lf 16040583343) (lf 3457321) (lf 16040583343) (lf 16040583343)) (node (lf 1597507) (lf 101165002424340) (lf 1597507) (lf 1597507))) (node (node (lf 3288473613) (lf 6376071191) (lf 3288473613) (lf 3288473613)) (node (lf 6375596059) (lf 2040055) (lf 6375596059) (lf 6375596059)) (node (lf 837769598262853778) (lf 3211601) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48933166964805) (lf 909828290939273254) (lf 48933166964805) (lf 48933166964805))) (node (node (lf 1204243) (lf 6510338139) (lf 1204243) (lf 1204243)) (node (lf 1008894837821505680) (lf 140753999085790) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 16644571321) (lf 1638472) (lf 16644571321) (lf 16644571321)) (node (lf 119311039013001) (lf 972891874627551300) (lf 119311039013001) (lf 119311039013001))))) (node (node (node (node (lf 1335429) (lf 181424653688898) (lf 1335429) (lf 1335429)) (node (lf 10403094675) (lf 1008928926708908190) (lf 10403094675) (lf 10403094675)) (node (lf 1400995) (lf 2105569) (lf 1400995) (lf 1400995)) (node (lf 102816351084699) (lf 123157516910646) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 1155205) (lf 7449731147) (lf 1155205) (lf 1155205)) (node (lf 100066162565266) (lf 16577781959) (lf 100066162565266) (lf 100066162565266)) (node (lf 7449485359) (lf 3211535) (lf 7449485359) (lf 7449485359)) (node (lf 12819292319) (lf 1071957875511640072) (lf 12819292319) (lf 12819292319))) (node (node (lf 1216014783430770704) (lf 1008921229322158224) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 88521223348365) (lf 1958063) (lf 88521223348365) (lf 88521223348365)) (node (lf 11879694480) (lf 3547567) (lf 11879694480) (lf 11879694480)) (node (lf 14161600707) (lf 828753601236353050) (lf 14161600707) (lf 14161600707))) (node (node (lf 5436088337) (lf 16711950553) (lf 5436088337) (lf 5436088337)) (node (lf 10671579287) (lf 2039929) (lf 10671579287) (lf 10671579287)) (node (lf 105015642841239) (lf 3482023) (lf 105015642841239) (lf 105015642841239)) (node (lf 48933703852101) (lf 891813893100847152) (lf 48933703852101) (lf 48933703852101)))) (node (node (node (lf 1597603) (lf 1794251) (lf 1597603) (lf 1597603)) (node (lf 12013723795) (lf 53332287299617) (lf 12013723795) (lf 12013723795)) (node (lf 1327236) (lf 17248821441) (lf 1327236) (lf 1327236)) (node (lf 12953559227) (lf 136352327729216) (lf 12953559227) (lf 12953559227))) (node (node (lf 9664798852) (lf 14966989007) (lf 9664798852) (lf 9664798852)) (node (lf 981871590655615122) (lf 1892553) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11879702699) (lf 3162395) (lf 11879702699) (lf 11879702699)) (node (lf 175926223028272) (lf 7674737322161552801800) (lf 175926223028272) (lf 175926223028272))) (node (node (lf 1433759) (lf 14698569923) (lf 1433759) (lf 1433759)) (node (lf 846764701413179532) (lf 2023603) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 450611) (lf 3342661) (lf 450611) (lf 450611)) (node (lf 113263121064130) (lf 891813892027105312) (lf 113263121064130) (lf 113263121064130))) (node (node (lf 14026940557) (lf 52232909840411) (lf 14026940557) (lf 14026940557)) (node (lf 14966579351) (lf 16712130777) (lf 14966579351) (lf 14966579351)) (node (lf 9076626847213796245654) (lf 3187075) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311039013063) (lf 972874282441408560) (lf 119311039013063) (lf 119311039013063)))) (node (node (node (lf 4630585349) (lf 1654924) (lf 4630585349) (lf 4630585349)) (node (lf 1220629) (lf 141302345490641) (lf 1220629) (lf 1220629)) (node (lf 126456052433063) (lf 3260681) (lf 126456052433063) (lf 126456052433063)) (node (lf 1564735) (lf 7969714090555602108424) (lf 1564735) (lf 1564735))) (node (node (lf 1206980094371930116) (lf 16040714443) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 18143888236565) (lf 16040681643) (lf 18143888236565) (lf 18143888236565)) (node (lf 16040452267) (lf 3211553) (lf 16040452267) (lf 16040452267)) (node (lf 9445602264933595545776) (lf 828750301761896460) (lf 9445602264933595545776) (lf 9445602264933595545776))) (node (node (lf 1187857) (lf 1720468) (lf 1187857) (lf 1187857)) (node (lf 6375612447) (lf 8121147447) (lf 6375612447) (lf 6375612447)) (node (lf 12282388627) (lf 3244363) (lf 12282388627) (lf 12282388627)) (node (lf 126457663250626) (lf 855785095410728998) (lf 126457663250626) (lf 126457663250626))) (node (node (lf 11879587985) (lf 122060489244826) (lf 11879587985) (lf 11879587985)) (node (lf 10625756950164884652048) (lf 2105533) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12886417590) (lf 126454307012636) (lf 12886417590) (lf 12886417590)) (node (lf 119310502125705) (lf 936857586492899398) (lf 119310502125705) (lf 119310502125705)))) (node (node (node (lf 9463472261) (lf 6376005711) (lf 9463472261) (lf 9463472261)) (node (lf 85771907383428) (lf 1153045214162190496) (lf 85771907383428) (lf 85771907383428)) (node (lf 102266259726498) (lf 3244301) (lf 102266259726498) (lf 102266259726498)) (node (lf 12953575607) (lf 7969786148149640167432) (lf 12953575607) (lf 12953575607))) (node (node (lf 10537279629) (lf 6510223439) (lf 10537279629) (lf 10537279629)) (node (lf 88521223397525) (lf 7449927727) (lf 88521223397525) (lf 88521223397525)) (node (lf 401455) (lf 3391797) (lf 401455) (lf 401455)) (node (lf 4765294659) (lf 891813891221798932) (lf 4765294659) (lf 4765294659))) (node (node (lf 5435957261) (lf 5973270551) (lf 5435957261) (lf 5435957261)) (node (lf 6375596055) (lf 16712130743) (lf 6375596055) (lf 6375596055)) (node (lf 2523186) (lf 3244369) (lf 2523186) (lf 2523186)) (node (lf 40136939708425) (lf 936849888703545382) (lf 40136939708425) (lf 40136939708425))) (node (node (lf 1543675923) (lf 6510338079) (lf 1543675923) (lf 1543675923)) (node (lf 1008911880453079196) (lf 140753999085758) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 105016045559979) (lf 1785946) (lf 105016045559979) (lf 105016045559979)) (node (lf 14027399305) (lf 7969930297422576746566) (lf 14027399305) (lf 14027399305))))) (node (node (node (node (lf 1597573) (lf 14698537163) (lf 1597573) (lf 1597573)) (node (lf 12013707411) (lf 1843297) (lf 12013707411) (lf 12013707411)) (node (lf 1466531) (lf 2105537) (lf 1466531) (lf 1466531)) (node (lf 855787295844221098) (lf 126456722931776) (lf 855787295844221098) (lf 855787295844221098))) (node (node (lf 1220741) (lf 6375989319) (lf 1220741) (lf 1220741)) (node (lf 10404368998033204142098) (lf 135805726941383) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4228243499) (lf 3244303) (lf 4228243499) (lf 4228243499)) (node (lf 7084410014100092207262) (lf 891787497708224520) (lf 7084410014100092207262) (lf 7084410014100092207262))) (node (node (lf 1302673) (lf 1794259) (lf 1302673) (lf 1302673)) (node (lf 103914654638229) (lf 16040911023) (lf 103914654638229) (lf 103914654638229)) (node (lf 105564995960976) (lf 3178821) (lf 105564995960976) (lf 105564995960976)) (node (lf 1459205866317692932) (lf 828753601639006240) (lf 1459205866317692932) (lf 1459205866317692932))) (node (node (lf 9731940489) (lf 16711885001) (lf 9731940489) (lf 9731940489)) (node (lf 12819095707) (lf 206716307161176) (lf 12819095707) (lf 12819095707)) (node (lf 7010591510958326464662) (lf 3252619) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 44535120437257) (lf 972878686393663536) (lf 44535120437257) (lf 44535120437257)))) (node (node (node (lf 106663500726404) (lf 14027415693) (lf 106663500726404) (lf 106663500726404)) (node (lf 14161207443) (lf 123710025179345) (lf 14161207443) (lf 14161207443)) (node (lf 6912663591) (lf 3178761) (lf 6912663591) (lf 6912663591)) (node (lf 12685107357) (lf 9150620988537844842550) (lf 12685107357) (lf 12685107357))) (node (node (lf 109960827576452) (lf 16040730831) (lf 109960827576452) (lf 109960827576452)) (node (lf 981886983952629915) (lf 16711999689) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16040468655) (lf 3195163) (lf 16040468655) (lf 16040468655)) (node (lf 175926222913568) (lf 7969885227341442498568) (lf 175926222913568) (lf 175926222913568))) (node (node (lf 1695903) (lf 14564352149) (lf 1695903) (lf 1695903)) (node (lf 2214846491) (lf 1728691) (lf 2214846491) (lf 2214846491)) (node (lf 483379) (lf 3162439) (lf 483379) (lf 483379)) (node (lf 1035941177416278210) (lf 7969885240535582031904) (lf 1035941177416278210) (lf 1035941177416278210))) (node (node (lf 10805715081) (lf 122610245066907) (lf 10805715081) (lf 10805715081)) (node (lf 14966841503) (lf 16712130745) (lf 14966841503) (lf 14966841503)) (node (lf 9076653869361651826838) (lf 3219847) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14027399367) (lf 7969885249331675054128) (lf 14027399367) (lf 14027399367)))) (node (node (node (lf 1409392645) (lf 1704076) (lf 1409392645) (lf 1409392645)) (node (lf 1243008891726479364) (lf 123710025113761) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 3288653833) (lf 3326217) (lf 3288653833) (lf 3288653833)) (node (lf 106115691405495) (lf 828753600028393480) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 1206980094371930116) (lf 14966972615) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 18143888236557) (lf 1949898) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819226791) (lf 3244321) (lf 12819226791) (lf 12819226791)) (node (lf 9445602264933595545760) (lf 828753600296828940) (lf 9445602264933595545760) (lf 9445602264933595545760))) (node (node (lf 1140957193) (lf 1769620) (lf 1140957193) (lf 1140957193)) (node (lf 2080595991) (lf 974951) (lf 2080595991) (lf 2080595991)) (node (lf 12550824099) (lf 3342667) (lf 12550824099) (lf 12550824099)) (node (lf 1646665) (lf 101166210383910) (lf 1646665) (lf 1646665))) (node (node (lf 14027071633) (lf 999919527894007962) (lf 14027071633) (lf 14027071633)) (node (lf 87046201075363972919820304) (lf 2097340) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 16644513974) (lf 1523770) (lf 16644513974) (lf 16644513974)) (node (lf 13490512009) (lf 936857579513495620) (lf 13490512009) (lf 13490512009)))) (node (node (node (lf 10000343173) (lf 7449747535) (lf 10000343173) (lf 10000343173)) (node (lf 10604437650) (lf 61029808136231) (lf 10604437650) (lf 10604437650)) (node (lf 1433647) (lf 3260685) (lf 1433647) (lf 1433647)) (node (lf 12953575599) (lf 101164197117960) (lf 12953575599) (lf 12953575599))) (node (node (lf 10537246853) (lf 12396644407632502259728) (lf 10537246853) (lf 10537246853)) (node (lf 86322065875085) (lf 1958119) (lf 86322065875085) (lf 86322065875085)) (node (lf 532529) (lf 3473717) (lf 532529) (lf 532529)) (node (lf 5033730115) (lf 828753600967917590) (lf 5033730115) (lf 5033730115))) (node (node (lf 2214731785) (lf 6375923735) (lf 2214731785) (lf 2214731785)) (node (lf 6375858207) (lf 2023655) (lf 6375858207) (lf 6375858207)) (node (lf 2523156) (lf 3342673) (lf 2523156) (lf 2523156)) (node (lf 48933703852103) (lf 972878685722574886) (lf 48933703852103) (lf 48933703852103))) (node (node (lf 1812111379) (lf 12913153249393756454942) (lf 1812111379) (lf 1812111379)) (node (lf 1008911880453079184) (lf 140753998954686) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 105015911276715) (lf 2031736) (lf 105015911276715) (lf 105015911276715)) (lf 14564270217)))) (node (node (node (node (lf 1335443) (lf 1695947) (lf 1335443) (lf 1335443)) (node (lf 14161191059) (lf 53332690018385) (lf 14161191059) (lf 14161191059)) (node (lf 11476983971) (lf 17249018081) (lf 11476983971) (lf 11476983971)) (node (lf 855787295844221082) (lf 119860189937736) (lf 855787295844221082) (lf 855787295844221082))) (node (node (lf 1122313) (lf 7449862223) (lf 1122313) (lf 1122313)) (node (lf 102814874558611) (lf 1108016365720617126) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228243495) (lf 3260687) (lf 4228243495) (lf 4228243495)) (node (lf 1581121) (lf 936823494653018120) (lf 1581121) (lf 1581121))) (node (node (lf 1433745) (lf 1728707) (lf 1433745) (lf 1433745)) (node (lf 103914386137229) (lf 7449747505) (lf 103914386137229) (lf 103914386137229)) (node (lf 12886352016) (lf 3195205) (lf 12886352016) (lf 12886352016)) (node (lf 1459205866317692932) (lf 7674593220167616217120) (lf 1459205866317692932) (lf 1459205866317692932))) (node (node (lf 10805715085) (lf 136354476007624) (lf 10805715085) (lf 10805715085)) (node (lf 14966579355) (lf 25233924214) (lf 14966579355) (lf 14966579355)) (node (lf 9076653869361651925158) (lf 3408249) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48933166948361) (lf 1071957878195994672) (lf 48933166948361) (lf 48933166948361)))) (node (node (node (lf 872488965) (lf 1704138) (lf 872488965) (lf 872488965)) (node (lf 12013756563) (lf 141302345490649) (lf 12013756563) (lf 12013756563)) (node (lf 100067236438178) (lf 3211529) (lf 100067236438178) (lf 100067236438178)) (node (lf 12953559197) (lf 828743704423596040) (lf 12953559197) (lf 12953559197))) (node (node (lf 13422895236) (lf 13893198023) (lf 13422895236) (lf 13422895236)) (node (lf 981886983952621714) (lf 2040009) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11745452199) (lf 3244315) (lf 11745452199) (lf 11745452199)) (node (lf 106115557105825) (lf 7969930263337716285448) (lf 106115557105825) (lf 106115557105825))) (node (node (lf 1695919) (lf 1769682) (lf 1695919) (lf 1695919)) (node (lf 2214846487) (lf 16510501042) (lf 2214846487) (lf 2214846487)) (node (lf 12550856883) (lf 3162443) (lf 12550856883) (lf 12550856883)) (node (lf 126457260597442) (lf 828755801064947750) (lf 126457260597442) (lf 126457260597442))) (node (node (lf 11879456905) (lf 122610245001371) (lf 11879456905) (lf 11879456905)) (node (lf 53330676293661) (lf 16711884985) (lf 53330676293661) (lf 53330676293661)) (node (lf 9076653868811560468630) (lf 3416479) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 114912455614601) (lf 108863999754308) (lf 114912455614601) (lf 114912455614601)))) (node (node (node (lf 4630618117) (lf 5436465227) (lf 4630618117) (lf 4630618117)) (node (lf 10537312403) (lf 141302345441489) (lf 10537312403) (lf 10537312403)) (node (lf 19864616968) (lf 3178765) (lf 19864616968) (lf 19864616968)) (node (lf 106115691405471) (lf 792708305771692040) (lf 106115691405471) (lf 106115691405471))) (node (node (lf 147335631970308) (lf 16040714439) (lf 147335631970308) (lf 147335631970308)) (node (lf 15944730714125) (lf 1949866) (lf 15944730714125) (lf 15944730714125)) (node (lf 16040452263) (lf 3277089) (lf 16040452263) (lf 16040452263)) (node (lf 9445602264933595480224) (lf 828753600833699860) (lf 9445602264933595480224) (lf 9445602264933595480224))) (node (node (lf 2214731789) (lf 6376071239) (lf 2214731789) (lf 2214731789)) (node (lf 4228112411) (lf 974903) (lf 4228112411) (lf 4228112411)) (node (lf 12550824083) (lf 3178833) (lf 12550824083) (lf 12550824083)) (node (lf 44535120453701) (lf 891813892429758502) (lf 44535120453701) (lf 44535120453701))) (node (node (lf 14027202705) (lf 1826911) (lf 14027202705) (lf 14027202705)) (node (lf 10625756967207516225552) (lf 16040845503) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 136352328261814) (lf 1572928) (lf 136352328261814) (lf 136352328261814)) (node (lf 14564335817) (lf 972886377069330500) (lf 14564335817) (lf 14564335817)))) (node (node (node (lf 1122437) (lf 5302214727) (lf 1122437) (lf 1122437)) (node (lf 12215050386) (lf 16040911047) (lf 12215050386) (lf 12215050386)) (node (lf 3288719403) (lf 3326221) (lf 3288719403) (lf 3288719403)) (node (lf 12819325111) (lf 891813890416492552) (lf 12819325111) (lf 12819325111))) (node (node (lf 85771571798148) (lf 14027448521) (lf 85771571798148) (lf 85771571798148)) (node (lf 103914386186389) (lf 16040911055) (lf 103914386186389) (lf 103914386186389)) (node (lf 105564995960976) (lf 3350935) (lf 105564995960976) (lf 105564995960976)) (node (lf 5033746499) (lf 828759098526138390) (lf 5033746499) (lf 5033746499))) (node (node (lf 3288473609) (lf 1777753) (lf 3288473609) (lf 3288473609)) (node (lf 10805829783) (lf 2023607) (lf 10805829783) (lf 10805829783)) (node (lf 105015777091751) (lf 3162463) (lf 105015777091751) (lf 105015777091751)) (node (lf 44535120453641) (lf 999900283486847014) (lf 44535120453641) (lf 44535120453641))) (node (node (lf 1812127763) (lf 15101321435) (lf 1812127763) (lf 1812127763)) (node (lf 1008911880453062800) (lf 135255903944894) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 105015911276699) (lf 102266795671606) (lf 105015911276699) (lf 105015911276699)) (lf 972891882211819656)))))
set_option maxRecDepth 524288 in
private def p11012 : Prog := (q (q (ReplayFast.packedGroup 6 0x26a217c121085d0c1e0078028853701c423c412f860e0a6a083c107025e043a117c22f0382074a0eec1dd08c9141e13f82728a0b04dc08944e784d60f0a24bc01100fa02cc02e8153814a054c014443b80fa033405240f180ba03c421d8028873f0e5414e839e835f01ac0d743ff83ca004c014432d803a00b2162c2dd058a0bea096c12d092d0a9e15b83ff054d051e0a38473041d054e196830e815f091412480ae814f054c057400d801a029c2734503848e094a095c12b025a0ada02dc01700b511ee003847a88ef05ac23b8166822304d40884501802200a227fc16b011a0b3a27ec15102a6003227dc1370221025e1fe800d012e094227cc085010e0b3a27bc15302cd13d6123824e867b0cf411e431786860c5a279c22b0505133e180841d0472133a278c231050513be11c8282813f023404f44ed85ba0bea275c15f030913a60aa818489cf05540c344e5847210220aac15502ae0032109c21300d6090a085c30503320bf2082c1050215138e0a7819f03090be618082f8807b00f410a44e1804a094a17cc2d905f1137e0cf82df05f913761fe824e89b70c0426744d98136094a26bc30505f1135616e82a689a7038c04480aa89a301d4121439185de0e420aec15d06cd133e16c82fc88c7015c23142a5846e0a9202dc05b006900ce02d8032899b003c21f44c5842e131225dc0e70981128e00a84ba893f022424f417b860a128a098c13102f509b6073826c883b0c0420e43ff825e0ffa265c14f02cd13260cc82fa8947066c25144c783f2006a262c1bd0401129614f84a4898701b42534487838a121c11e4463802a118a260c26f015505ee0bd841a852f0a5c17a44bf86060a6a25ec2c9059a05ba1cec1d7073912ee05c805700690cbe194832e88c702e4231436d802a015c1b642e585a20b921fcc1df07f10e9e0ee81d9074d12e60ec839882bb0cec0ae43f183b60fc21b6c0b906d912de0df820086db0db401a44b587de0e7a259c013095600a21f7c1df03ca0fba258c17306c106b609e81ac839306ec0e444af83760712256c1bb09570c3c1a381c4836f062c0db44a9822a0f8a253c1fd0061127e071809c8037006c24f435386920d4a252c2370399128e16f82fa80b3048c02c83248943063417a449f80ca00b2246c18b0919127600e802e89370994127444f85be066c227413382660ad21b7c39507aa076c1eb414b82960dba227c30505f90d8e007802906c6113a24cc12f020e044224bc07301c303840284495846e0742249c26b0401124600c8094891f0b84167448b81c602240514147845e122a0a0c147008e0502246c195029e0612184c30905e904ce099841a891707040e64489848a094a243c34706b1121604c825289070914139448183160bd223fc06700a105660ac847b8002042a229c05908f5072600981db0392114c014447d88fa0fb40f383e888fb076c0f083ea84db09b4048447b802e00da23cc1f9006111de074809c88eb09a414142a58012021404381d3054a0b3a0d8c1c3059d06be0a381b1035e0bd2239c229039911c61af80df00020272237c1f3005911b610d832088d7001c04d4033801e07940194469800200aa233c1ef00591196145823c88c703cc230c03506320cca22fc23503a5117611a81d088b7112411e416d81d205b2228c235039510c611481ca882b0a7c0e94407864210c20bac17501e504e60d2813905f10dae0dd81c885db0d5c11e417586d60cd20b0c4150136021c167816105da05d21b6c31b06d70ca404a436581b20c821b0c301080d0b2e036843482db020404e416582ca0b2c0b6435d80c211421a7c02502150ca61b2832886430dac190434386d60d3a1a0c34306810cfe19f835c86970cfc1a5433786c20cda1a3c36d068d10560128414881b070420641fb80e207ea22cc30305e9102e14a840a88af006c032802a88ab008404d435581c20a4407c432b867e0d52193c36b06550846116821080870c9c021401f803e0d7a21cc439006d114e1a6830c86a30db41a8445183ca08f20a1c049009e050a227c00f006d113614c824288970114025814288930c441ad43218642010a217c043085e03da223c081088b03ac04e4443810211021a4c3650691110606f809c887310e402141038046040c08543238646010a21fc055006700cc014836386220c6a09fc04b027d0cf61ae833f063d0ce619e8363067110f6040809e835704f40d5414d829a056a219c067086510de0328436882f007c20b443b866a0c461b2831086df056c1b782e686330db418c443986420dac18b4437803600fa192c325008507ee00f81fa886b00740154433818610a2215c04308560c32196c36d06590d361b5834c88630cc4079442f88560cc209fc045027d10b604480ae88570dac1904429804200fa213c135084b04040884423800a002c0854421807608521b7c36706770dbc19d441f848a093a178c2db061205c4178441d85b20bea20dc1030235106611a8408882f07f40174415810a026a209c04500920a0a208c049009a03e2207c1cd05460b3a082c105059d103611781ca881708ac204c0e105050d7e036802a81ff0dac1af40fb81fe011407d41fb83f600b2203c2d905e110161158242880708f41a6836b06ad0a4e14982f48803063c17a43ff820e046a048c09101550ff612382490019) (q (ReplayFast.packedGroup 6 0xf1423f83b500da0e54007807307a2086c029813b04f610e2035c3df00d60f5c03a83b501b60f1403683570729036e01b83db0436016402980db08da0bb206dc0db006e0f6c10d8357072a01bc1e88121023e0f4c1e7822306b20d4415983d9037e124c100825d078609a41de818104dd036e1f080db07a201bc0398123006e0f6c10d805900a60aec1fa83d482470f1401b83db00b211b418683ec81b700dc16383da80eb01ac1eb83df00ea0f640df8065072a00dc1ed805907aa004c10b835b0692071a03ac03707b6086c02c8053047a019c1e2803707b6036c034807481070acc1f0406b87be089c1ec806b076a01a404183d080d70f7c035822707b20d5c1ca806f00eb0f44091811f00ea0f821abc03707b6086c02c805308b601641834227806e0f6c10d822306b20d4401b83db0a160f52111c059006e0f6c029823c81b711b41ab4083806e0f6c16383af07c101ae01b83db07be086c02c805300d60ef406d832105d901ae01b83db07be086c029806b00e30d9424f83c280d7016401b83db00a60bb202cc05903aa0f1c1f083d5006e0f6c0f2839500de0b1c1e84059806e0f6c1eb81d707a900de029806b00e20ed41ca800f006e00a41b7805907c201c41ca806b076a00dc0078053005207541e34077816202d41e18083098101d615983ce80b301c41ca806b076a003c029805906de00dc014405986e60f7402c83df07aa01dc1e8806b076a012402281eb0396145c20681b904d20f64111820106560c7c229405980ea0f14069806b076a01c4113807707a2016418883ed06de108c28a43ed860e0e521b9c07100d60ed403a83c507aa0e5400781e70a2600de187831900e20e5403583b5001e014c01b431787860ad624f83bc84230c04250420785de0fb20cac20704220ad20c5c17905e1061602e840682df06f4249831700690516001846a8233062c2468119029e11e40c28195028a0b7c0b74145832a062c0a7814482df062c0a7837302dd100610f832487eb100c1b543c7853e125210bc21706b90e861a184c4871b004c014816b00ba0f1a1bbc13d06ed04360868370825b04b4282841c87170b7c0cd8165089d0bc6164838a849b09340ff422587ae08941ef42a784ca0bc2088c11109f610720c2c499022206120d9c101087502be057825282d30af4153404b88ee109c2128169009602720a8c4f10a1d001e003815103650e2e1668166831b008c28c403d85be067c265400d831a00f40068209041d09061208420801b003408c84e88673066c19c4389857a0fd20c3c18d09c505be0a7816f030d026612a809909b9059627b844502c90e16182840086e7126427542d7857a0ada162c13d07150b0616182c100a10676182819d05890b5615583a085730b5c16a838c826704cc15c41b385be05a422282fc828b06cc0c3412b825605120a1c3890709049e0a18126821b04341b943f18452090a0d9c49f02c9041e08381b3056d077e1ca83d703be0f6a1d0c40d05470a7c15a41b1854606c21cec05d01ed04d609a839d07e20e821f7c45d092a0be21cec3ef07390e4e20884d087230e441c943c180360e52181c1c3049d077603181dc8503018c1e0416386060a02045c163011511b6069846c83bb08640ee43c181a60f020d2c22b045a0692074c0eb01d20bf2002c005007d0ce616f8339089d10ee24c851a87130dcc077838885030b7c0d1828105f910b612282ce82df127c0b742ff85ba0af417f43fb85fa139417d410b83320c1408584ef05f50fde010825282af055c04d43f5860613b21cdc39709720e6a1f9c2bd09a9024612280908193062c06441a589ae06921f2c3fd04a50eb61d683e4877f0efc14143e384920b3a1dfc30305f50eb61f1825b077d05fe072817f0a110eae022804d04850ce6222816e824f01dc12141178672045a092c057006d028e0938125079d022e04580a283c703340f143a9819a125a1d3c21f096d0c1e02a8306874b02cc21d427d83f213fa137c0e3085905860128160801b063400640e784de039a0f1c05709f103fe13e80ff0661032e06583a903c20e9a065c0cb074a079c0f183aa874b0fd40f483a48197032c1fb4135896a0fca096c1350225032e1d683fa81930664096810a815f032c064818d015d06d606780f283670a84282412d860a06d40d9812d05f506c60d881ca86170c2c240451f85ba0bf209cc13905f9124e11084928a3b020c05544f18012001404d40e184620382073c0e709e1029e0a780a68a3713ec15b43ad875207941d6451980d600fa237c01d08dd11b6031846c894b081c15a42d385220b4a202c28d080900be0fa84a5000a00ba1b5c21903ae0daa169c23105a5145e115828d050514560f68430826f04dc15084248a270174014451183e61032287c1c304a514360f5840c814703a4051450b842e06f410143f9824a0c921d7c29f045d0ea61d783f907510ebe0eb81db075d0d8e02a83628a13023c05444ff80e20cb227cc0b501e51026132825487ff081c10742d384de10220a5c2d3029505ae03083fe82cf059c0b580e909fe027223cc2bd02f504b611c812c87830a2407a404380be047c021417580f6033c0ba43b3837a080c1a9c353038d0ec61d983c1076109ce041808704e50ece05c83b0805b10c4002802c87630ecc05983b0878302dc1e0446589f2) (ReplayFast.packedGroup 6 0xe5401a83b5001e0154142803707b60a6414683c507be034c01583d9044206f401983c300ce0e74038832b063e0492038c1a707b2005c10082690a3a03941e981a9027e0f42033c00f06660c640924033816a05ba015c0330056103201bc02b00ed00d60178017085100ce0178435072a0f5c01983db043200841ea403380d20a341ef83d704ba0ef4040843d02c60272015c26100d10086034828502d611241ae401780d20a140588017076a008406180bd078a0f0c06683d500660f6c03180f3066a0c440b5802b072900ce1ea8017076a030c1e280bd07860334063806901620a140198395002601740798335062200a40f3829707b900ce00b83b5004200bc233827d07ba005c1da80c700d20f5c149825707bd005e1ea801700aa015c0338394802f02c40348285005e00d41ee8037077a005c13e846f065a0f6c1eb81d5043201c200bc01701620a141ca803307b60a6403f4037806a0f7403480b1050a00bc040844507be10d41ca803307b60a641e280d301e60cd41888037060d00d60178073077a00d404583c300d20a140f3830706260cdc0f18443078900d605d83c500e60ef400b80b100d20a1401a831d066e03cc068816d07a501fe1e28461036901ce00b80b100d20a1401a831d066e06d41e280c508b101be196839480d302ac1ca806907b601bc1ee80a501520f5c1ea841f00fe05ac18a833f042e01ca055c0a5005e0cb2054c06f011f023c1ee40a580de0f7403483db07aa107c052808f07ad02960fa839502d60c5419f807f042e0f64117829f07c208741ae408f84ae096c1ef8447077901fe1458287078a10641ef406f80d20f6c01783d500fe01bc045c435072901be037801302d60c3c1a384af03e20f5a03fc06907b60f5403bc06f005e0cb41ca801302d60c3c1a384af038a0f5c0de8073881a0f62037c02f03ae07941eb846f072901b6017843480d705ac0de84aa80d301a403583d709ea1452035c06909ea0f7420f825700d60f7c11f828301d6096c1de406984fa0e541ea801300d201b41eb836f095e0d2c18a830708660ed2036c1eb04521342034c3d504fa0e540178069078901ae21883d704b6095c1de83df01d613ca034c05d00d201ac1f8836e80d70174034801300520c3c1a384af038a0f5c0dc843080d3004c0ea81eb005212b41eb406785960f12032c1f707b90166119805385760f82021c441077900ae017802a807300bc23483d507860edc059844507be00e40ea81f903e60f6c1128063051201c401dc457076900e60178030806f0f54007802703aa0dbc0f2840d07b610c424f83d909e20f0c058816e805f00e41da8065072a01a41e8803b07be01cc1e2803707b6014c021802f079d010e06982890436010c19b813d01ed00be01c83b500d20f4401d83df00e60f14069803707b60a2410d802f00a6011c084811b02fa0f4c0d4842e807300ec1ef8073078a00dc1ed828904360164029823d06b20c6401c806b076e01cc1e28067008a02c405a811e80d700dc1ed803b07be01cc1e282890436016402980b900e20f52033c03b04d2120c03580b1006e0f6c01d83df043600bc022808f02fe02a41e9818301ba0f3c03683b500ca01a4033839507a20f14021828903520cdc1ce406d805e01ac058808f008a02a40c1817f07a6028c01d83df01ba01bc1ca806d078a02e407a83b680df00dc1ed803b07be086c029800f087101ae03583b500de0f14036839500b21332038c33d00b501be01d83df01a600dc1ed828900a603cc01d83df01a600dc1ed8289043603fa035c03707b600ec1ef821b005e014c034806707a20f14035808b07a606a4090828100e20cc2035c03707b600ec1ef8067078a0a24032839500b2014c1de81b5066a0c441c683d4807700bc02c803707b6014c03983c5019e0f540378395071a004c186830f06260c9c18c833700d60f0c01d805b01e203cc1da828500d2104c1e88269035202941e9807f01b500ee03b83b500e60f1403583c301660edc010802f010a00ec04d406b87aa016401b807300de0e541c6830d068600ec01783db008a023c05584bb00d501de1ea8059006e01cc0378395071a0c341a1803b078a00bc1ed8045016a01dc1e183d9011e02ac13484c480df00ec03983c5005e011403283b500de02d405c83c3076e142407ac01d02ad00ee05883d5006e0f6c07a8395006600ec1da40f5816201be1ea802f00e60f14067803707b6014c037806507a20ed400b805b063a0cdc16383e105ee0f4c0d4812101ea08ec21c40cf81a2033c1e980db81160ef203bc0b900ed01d61d483c280e70114023804908fe0ed403680da80d709a426283d8805f0f5403983dd005e0e5409183b500ce0f1401b83db051601a41e8806b00b201d41c68315067e0b1c10b83e107b2070414f845e824700bc06dc39500b20d8a03bc077076d00be01b83db01b60f5c03783d1058e00bc1f040db80e60f7406d83d4823f14741e140db80da0f1403283b500b200dc1ed801703ba0d6c1a484ae80e7105c06d807307ae0ed41ca805907aa0c1c1878347001e12ba06dc07300d60f5403ac067078a01a41e88065072a00dc1ed83d704320164029801300520c341888343058e0f8417b83d301a20fe428583cf05660f62039c06b009207c40d8845c80d701ac1ef8045008e012401b83db0512))) (q (q (ReplayFast.packedGroup 6 0x7dc17483670676004c0bc801d0036052c174836906820e040d681ab01de064c0068370803b05340a5815b06fe052416f816680270534009814b02b60dfc0a482df07c60ce200dc11902f200f200cc2c9059a09240254017832e06da00ac43d013e094a009c305090100460ce841b05ad003e1d1811507cd00261cf83a2800b0c14264400187aa00140ea8009076e004c1ca80110002003c1ec806b03da0f6a002c019002e0f6c00a83d500260e5400283c5005e079c22683dc8033005c1ed8009076e004c1ca8005078a0064280830700be0ed40d783d08033003c1ec83d5037a00241db8013072a00442554017801e0f641ea81bd00260e5403081e5096500561ea8013072a000400783d9045208d41ed83df02d6005c18682790741004e0188001005e0072000c019002a00141e2801301be003c1ec802f088200d4000808d06aa03e41e183df04ea0a641af826b03be09841c34015800a0f1400980df001e0f6400483b7016200541ca80110032010c01a80a10786006c148829907be0f6c0ef80d904d601840a9401b800a0f14017838b01f9006600283c50026037c00480a105e2094200ac005078a11c4009c3d7000a0f1401783bd0026097412d83df07ba0d540588457076a0a6c00a401380120edc1ca8011077a003c1ec83d7037e00141e283d506de09741ef801307b6102c1348353074d004e00783d902d60c341a1850a800b0f54009800500a20ed401083db0512003c1ec80170781004e010800507b60a24031800f07b2088400483b703aa0f5400c81bd090d001601080d3001e0f6400483b707aa00640138013000a07540fc81eb072a0f5c02e802906221002002c009076e0f5400c8021001e0f6400283c300fa02cc135802d01290016009802101a600241db802b050a118c1da800500ba0e5400d8296800b00241db802101a600ac1428463076a004c00283bd098e0a140138009076e0f5400c800f07b2008411080d304ee0e540c2832501620c44269802904e20dbc1258430800b00ac1428009076e0f5400c8021005e01ec0ba836d01620ed412e83d7000a10c2015c013004e003c1ec83d5037a00241db801900420884069802f048608a401f832506460d2418c81c509460dbc26383b48037030421b4013801e0f641ea80210442034c01383dd00260e5401583dd00120edc00783d900420f5401983c30442034c0138013072a006c0718277001e095c24583d7045210c40e881c3091e09c4053403380fa02cc1358491005b0cbc1d24027804200bc0138395005600cc01683d6806700e4010402b83de07e41eb825707b9009e010802703da0f5c12b8064804f009c007802b06de08a415181d0805700241ea802100560f5c28784308057010400783d9044200bc0e4825d077a00ac16080528057003c1ec80e309ce00aa00dc009076e0ef403d801b06da0ed2010c0210061004e0f3805d0856004a010c3df004200cc01d805500a200dc0ef405587be00cc0178404807700ec1ef405180120edc05c8014807f015c02e83c1076900ee00783d900420f5c10f83d500120edc00c800f07660f6201bc01b076900ce0fb83d5001e0f6401083d7037e087c1ed81fd072a05ac1868343040500860f882350396070c0048252801f00241db8031006e0f1400783b501720054286800f076a00dc1e28009076e02e400a83d5003200c414d839506de10fa007c02107ae003c018402180120edc01b83c500660f0c0668021007e08341ed83d5005e00ec08e805101da0f4c0948083014500ee0eb82190376018c00c8321068a071a019c021006200cc06082f5051e039a019c02f0066008610683db006e0f140318009076e0f7c01d80d3051203cc0598021078500fe10683db006e0f140318009076e08c410283df0076034c14480f3016202cc1e1825d09a60ef201dc3d500620cd4188816b072a00ec28883d680770f5419a831102d60e541ef8037078a00e601880090042097401c83bc806f00fc1da820d00620f6c01b83d500760e540b5830d069a0c44030802f06d601541de803501be02841e1805901b2035c1ef83d30342038202cc219005e0c9408e805900a1015610c803107aa00ec1ca816b06220184017825d07be0a4407380e10786047406a8324808700241db807900f6010a01dc03b007f00c400483b7007e0f0c05b8015053601540ea840d06dd01560048031076e00fc1e180b7002a0a6c1ca83d5003210fa01fc031006a0ef416983df04ba00de00783d6806b022422040338976000401f403180120952015c009076e037c0718075078900561ed8009076e00541ea805b06360ca404a8009076e01ec03e83168043097415a401d83e600c200bc16b0892085a007c1f108190026034800f00120ef400b8443097d005e01983d70452005c0e5803307ae003c1814017806607b41eb400980660f5c00b8009010a021c00e83db045207b4207401d80da0e5400b803307ae0f54010821d054a0f8200bc3d5001e0f74017801703aa079c0374017802e00d41e1802b006e0e5400e809a806f0f141ea801700d20a140098313066e078c22a83b48057005c034802f006e0f7c14a83db05960e540158429076900d601a83df006f003c12c83dc806b003c00b826d049d004e00985128067003c047402b801e0f740f48362801f0f540178069086a) (ReplayFast.packedGroup 5 0xe6177801e8067005c0a0402d86c2007a011c01f04be0bbc011839100820f2200dc263003d004600f82d90022133a00bc01f0066105c00f803304ca014c00d82a905d60bbc1c2803901920fbc00b803b009a04b41c983ab000200b4099820d07620432029c385028a0d3a028c2a9003d005600a801e805700ac23a404d87720e3c02083ba809708ac23a404183b60de201fc1e106f100f60f38378806b07641bc402d84d202b2014c20b06f5009e02280ae80470f2c17783cc803f007c1be4021848a0dea00fc01f05c60014158401f80420aac020401b89120dea00ac26300360054006801f025d006e0fd803302820abc1bc8423055211cc1bb802c802b0aa415783ee801b032c0ff8378800b00341328033000a12c2006c00d006a00fc002838502ee090400d802900160054095801300460aac0e982c50759008e00280930556009c0ae82e68037004c04c4005800a0abc0bc801a800b0a9c002401b8556006c0fb8019049d006e028801b04a60b2412a821508ae0134011811903e205a400d805104a6085422b804d0046083c104804b049206cc19c401b80a20adc10a8457041e082400d804b049a00f2026c20f0412102424d824d00360ada011c20f042a008c104804b0079008e028820f0412085422b82b7009a085401183e50202062a028c1030429013600d824c80970b341fb84fc80830b8c15882d5020e0fca01dc13506f100a611f83fe802f05c41c580170095006e11b8414802f0a840bd400586fa00ec002801702f60b0c23d842506720b340148252802f010418581990076006c18280170215010602080050076000c1c282e30562119401f4041800a0b8c02083fd004a008c158825503ee0852020c03b02b20b3a01dc47b070a0b2427084d880570bf411c82fa8037107c171801b005500a6012810480430aac01482e1029e0b3c216819f0076040c10a8021009a0af417f83ab077d00a6014836706760102026c38905ae04c422c404b82e2066c00340438542059200bc3fb002d001e18082d905fa001c0888164808305341ba403f8026095201ec2df059d00ee0a784e3030e0624179826d0a3d00e61318032806f1144156845e806700cc01ac255028a009426e4033831e0c22018c49d04a9005e2258016805f05440e5402d88fa0e6a015c01304cd00a616882e680230134008402785a20ae2010c2bf0949004602781a4800b0af416e80050021007608b814c80371224122827f003609cc270809a8037091428380bf08b10036006837c80270034132837c801b097c1308265001a0b941b3833b055606cc00981790296007400d8382801b099412f82ab0366)) (q (ReplayFast.packedGroup 4 0x93a008c00b0022017402c80e9034612f412740118002057c09b8060801f0954005c0390001001e00a805d000d00260298000800f00ac031400180020164004800700c6010c03040098002067c02e800900be0bd2004c001034201440008059084a108c00c8167090a13f2000c051005a004c000800b0012108c00781470075003e034805d00ae0eac00880670426012c0144009801200b422b80010986009c2534009805a004c24e4001802e00b4000802500b61192000c02d00a2002402381130002004c02481d1008a002c02a810d04a6013401d818d01220ec2004c051001600b400980090a06073c01d818d032a090a004c02d00aa004c278800f039e00ec0118127048608b40044017882e00b2007c02d002605140878047009e00bc121803a8017006c0164009802e00040078009053a12a2001c031003a000c00581550092011402b805d002a00b4167802108ea137c029401d80a2012400581cd005a00cc1ba806b003e007401a804100d900d601a803d0731007e1cb83e9007e0faa00bc0170285001e003801e80db081c00f4037806e007a035c01706ed01a6108801e80cf005c09c406585f2007a031c4db003d018620e801e80bf005c0c8405d8602007a02dc2eb003d016616d801e80af0b6400f4055802e03ea029c01702e5) (ReplayFast.packedGroup 1 0x24007800b00020084127400180020044005801500b2001c0098247001a01940b08025012e0b040028002801b11d40258037009210d400640138016))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11012 : (runProg 5 (evenMask 217) (s11012,get4 s11012 0) p11012).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3981 := (m.poolC true [11, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h12 h28 h30 h52 h54 h56 h64 h76 h84 h86 h90 h98 h106 h107 h110 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u3 := (R (R (R (R Z3981 u12 12) u22 22) u76 76) u86 86)
  have u67 := (R (R (R (R Z3982 u12 12) u22 22) u76 76) u86 86)
  have u5 := (R (R (R (R Z3983 u12 12) u22 22) u76 76) u86 86)
  have u69 := (R (R (R (R Z3984 u12 12) u22 22) u76 76) u86 86)
  have u20 := (R (R (R (R (R Z4751 u12 12) u22 22) u76 76) u84 84) u86 86)
  have u26 := (R (R (R (R (R Z4768 u12 12) u22 22) u76 76) u86 86) u90 90)
  have u102 := (R (R (R (R (R Z4773 u12 12) u22 22) u38 38) u76 76) u86 86)
  have u43 := (R (R (R (R (R Z4775 u12 12) u22 22) u76 76) u86 86) u107 107)
  have u114 := (R (R (R (R (R Z4778 u12 12) u22 22) u50 50) u76 76) u86 86)
  have u117 := (R (R (R (R (R Z4780 u12 12) u22 22) u53 53) u76 76) u86 86)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u116 := (R (R (R u114 (R (R Z2607 u98 98) u113 113) 114) u118 118) u122 122)
  have u82 := (R (R (R u114 (R (R Z2611 u98 98) u113 113) 114) u118 118) u122 122)
  have u18 := (R u82 Z864 82)
  have good : Claims4 f s11012 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1893 u5 5) u38 38),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z415 65),(R u127 Z2437 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u82 (R u65 Z840 65) 82),(R u127 (R u126 Z3291 126) 127),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1487,(R (R Z4800 u12 12) u76 76),Z1487,Z1487⟩⟩,⟨⟨(R u65 Z66 65),(R u7 Z1992 7),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z544 u67 67) u76 76) u107 107),(R u116 Z2646 116),(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨(R u7 Z1137 7),Z3382,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u127 Z1597 127),(R Z6843 u28 28),(R u127 Z1597 127),(R u127 Z1597 127)⟩⟩,⟨⟨(R u7 Z305 7),(R u102 Z2069 102),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z686,(R u127 (R u117 Z2865 117) 127),Z686,Z686⟩,⟨(R (R (R Z1230 u84 84) u86 86) u120 120),Z3619,(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R (R Z1230 u84 84) u86 86) u120 120)⟩,⟨(R u65 Z1698 65),(R Z7297 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩⟩,⟨⟨(R u7 Z341 7),(R u106 Z2279 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z740 71),(R u121 Z3059 121),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1374,Z3823,Z1374,Z1374⟩,⟨Z1827,(R Z7596 u28 28),Z1827,Z1827⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u117 (R u102 Z1903 102) 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z424 65),Z2463,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z854 65),(R u126 Z3303 126),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1499 u125 125),(R (R Z4884 u12 12) u76 76),(R Z1499 u125 125),(R Z1499 u125 125)⟩⟩,⟨⟨(R (R Z163 u3 3) u12 12),(R u71 Z2010 71),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨(R Z646 u69 69),(R u116 (R u114 Z2694 114) 116),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u7 Z1149 7),Z3415,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1614,(R Z6859 u98 98),Z1614,Z1614⟩⟩,⟨⟨(R u71 Z322 71),(R u121 (R u106 Z2119 106) 121),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z700 u110 110),(R u121 Z2956 121),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1235,Z3635,Z1235,Z1235⟩,⟨(R Z1788 u3 3),(R (R Z7445 u28 28) u98 98),(R Z1788 u3 3),(R Z1788 u3 3)⟩⟩,⟨⟨(R u71 Z363 71),Z2295,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z748 71),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1390,Z3864,Z1390,Z1390⟩,⟨Z1836,(R Z7705 u98 98),Z1836,Z1836⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R u102 Z1974 102) u110 110) u118 118),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z431 65),Z2487,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z966 u67 67) u84 84),Z3353,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z6783 u28 28),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩⟩,⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R u71 Z2018 71),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z652,(R (R u116 (R Z2717 u84 84) 116) u120 120),Z652,Z652⟩,⟨(R u71 Z1169 71),Z3469,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1652,(R Z6922 u28 28),Z1652,Z1652⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R (R u106 Z2185 106) u110 110) u122 122),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u7 Z713 7),(R u57 (R u43 Z3021 43) 57),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u121 Z1276 121),Z3663,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z1816 u67 67) u107 107),(R Z7578 u28 28),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z2342 u110 110) u125 125),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z779 u12 12),(R Z3120 u122 122),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1427,(R (R Z4736 u12 12) u76 76),Z1427,Z1427⟩,⟨(R u116 Z1852 116),(R (R Z7743 u28 28) u98 98),(R u116 Z1852 116),(R u116 Z1852 116)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u7 Z1984 7),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u106 Z484 106),Z2498,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u117 Z1067 117),Z3373,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u127 Z1583 127),Z6832,(R u127 Z1583 127),(R u127 Z1583 127)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u22 22) u38 38),(R u71 Z2023 71),(R (R (R Z271 u5 5) u22 22) u38 38),(R (R (R Z271 u5 5) u22 22) u38 38)⟩,⟨Z663,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),Z663,Z663⟩,⟨(R u71 Z1175 71),Z3512,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1659,(R (R Z7129 u28 28) u98 98),Z1659,Z1659⟩⟩,⟨⟨(R u7 Z337 7),(R u43 Z2196 43),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z720 7),(R u127 (R u121 Z3045 121) 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1282 u90 90),Z3690,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z1820,(R Z7591 u28 28),Z1820,Z1820⟩⟩,⟨⟨Z387,(R u43 Z2402 43),Z387,Z387⟩,⟨(R Z806 u76 76),(R u127 (R Z3258 u125 125) 127),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R (R Z4772 u12 12) u22 22) u76 76) u86 86),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z1862,(R Z7808 u98 98),Z1862,Z1862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z1894 u5 5) u38 38) u53 53),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z418 65),(R Z2449 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u82 (R u65 Z843 65) 82),(R u127 (R u126 Z3293 126) 127),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1490,(R (R Z4806 u12 12) u76 76),Z1490,Z1490⟩⟩,⟨⟨(R u82 (R u65 Z67 65) 82),(R u7 Z1993 7),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R Z545 u67 67) u107 107),(R u116 Z2647 116),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R u7 Z1139 7),Z3384,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u127 Z1598 127),(R Z6847 u28 28),(R u127 Z1598 127),(R u127 Z1598 127)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z2081 u120 120),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z689,(R u127 (R u117 Z2866 117) 127),Z689,Z689⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),Z3620,(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,⟨(R u65 Z1700 65),(R Z7322 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩⟩,⟨⟨(R u7 Z343 7),(R u106 Z2280 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z742 71),Z3071,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1379,Z3830,Z1379,Z1379⟩,⟨Z1829,(R Z7690 u28 28),Z1829,Z1829⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u117 (R u102 Z1905 102) 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z427 65),Z2472,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R (R u82 Z911 82) u84 84) u86 86) u90 90),(R u126 Z3306 126),(R (R (R (R u82 Z911 82) u84 84) u86 86) u90 90),(R (R (R (R u82 Z911 82) u84 84) u86 86) u90 90)⟩,⟨(R u126 Z1530 126),(R (R Z5245 u22 22) u86 86),(R u126 Z1530 126),(R u126 Z1530 126)⟩⟩,⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R u71 Z2012 71),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R Z647 u69 69),(R u116 (R u114 Z2695 114) 116),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u71 Z1158 71),Z3441,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6864,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R u121 Z2126 121),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z704 u110 110),(R u121 Z2957 121),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z3641,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R Z1813 u67 67) u107 107),(R Z7446 u28 28),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩⟩,⟨⟨(R u71 Z364 71),Z2310,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z749 71),(R u116 Z3105 116),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1391,Z3866,Z1391,Z1391⟩,⟨Z1849,(R Z7708 u98 98),Z1849,Z1849⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R u102 (R Z1975 u98 98) 102) u110 110) u118 118),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z440,Z2488,Z440,Z440⟩,⟨(R (R Z968 u67 67) u84 84),Z3355,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1553,Z6789,Z1553,Z1553⟩⟩,⟨⟨(R (R Z268 u5 5) u22 22),(R u71 Z2019 71),(R (R Z268 u5 5) u22 22),(R (R Z268 u5 5) u22 22)⟩,⟨Z653,(R u117 Z2761 117),Z653,Z653⟩,⟨(R u71 Z1171 71),Z3470,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1654,(R Z6936 u28 28),Z1654,Z1654⟩⟩,⟨⟨Z334,(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),Z334,Z334⟩,⟨(R u7 Z714 7),(R u57 Z3022 57),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u121 Z1277 121),Z3665,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z7588 u28 28),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z2344 u110 110) u125 125),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z780 u12 12),(R u126 Z3203 126),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z4746 u12 12) u76 76),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z1853,(R Z7749 u28 28),Z1853,Z1853⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u7 Z1986 7),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z487 u76 76) u90 90),(R Z2506 u110 110),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1070 u69 69) u86 86),Z3375,(R (R Z1070 u69 69) u86 86),(R (R Z1070 u69 69) u86 86)⟩,⟨(R u127 Z1586 127),Z6835,(R u127 Z1586 127),(R u127 Z1586 127)⟩⟩,⟨⟨(R u102 Z288 102),(R u56 Z2038 56),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z679,(R u56 Z2832 56),Z679,Z679⟩,⟨(R u56 (R u20 Z1189 20) 56),Z3564,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R u1 Z1663 1),(R Z7130 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩⟩,⟨⟨(R u7 Z338 7),(R u43 Z2198 43),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z723 7),(R u121 Z3048 121),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),Z3691,(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58)⟩,⟨Z1822,(R Z7592 u28 28),Z1822,Z1822⟩⟩,⟨⟨(R u1 Z389 1),(R u43 Z2408 43),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z807 u76 76),(R u127 (R Z3259 u125 125) 127),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1475,(R (R (R (R Z4776 u12 12) u22 22) u76 76) u86 86),Z1475,Z1475⟩,⟨(R u116 Z1863 116),Z7823,(R u116 Z1863 116),(R u116 Z1863 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u102 Z1899 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z421 65),Z2454,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u82 (R u65 Z845 65) 82),(R u127 (R u126 Z3294 126) 127),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R Z1495 u125 125),(R (R Z4833 u12 12) u76 76),(R Z1495 u125 125),(R Z1495 u125 125)⟩⟩,⟨⟨(R u82 (R u65 Z69 65) 82),(R u7 Z1995 7),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z621 u5 5),Z2656,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u7 Z1143 7),Z3385,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1600,(R Z6856 u98 98),Z1600,Z1600⟩⟩,⟨⟨(R u71 Z320 71),(R u121 (R u106 Z2115 106) 121),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z690,(R u127 Z2869 127),Z690,Z690⟩,⟨(R (R Z1232 u86 86) u120 120),Z3632,(R (R Z1232 u86 86) u120 120),(R (R Z1232 u86 86) u120 120)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z7413 u28 28),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩⟩,⟨⟨(R u71 Z361 71),(R u106 Z2282 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z745 71),(R (R (R Z3092 u52 52) u58 58) u64 64),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1388,Z3854,Z1388,Z1388⟩,⟨Z1831,(R Z7693 u28 28),Z1831,Z1831⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R u102 Z1954 102),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u65 Z428 65),Z2485,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u20 Z926 20),Z3351,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u126 Z1536 126),Z5501,(R u126 Z1536 126),(R u126 Z1536 126)⟩⟩,⟨⟨(R (R Z190 u67 67) u84 84),(R u71 Z2013 71),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R Z649 u69 69),(R u116 Z2700 116),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u71 Z1165 71),Z3443,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6865,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R u106 Z2166 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z707 7),(R u121 Z2963 121),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z3642,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R Z1814 u67 67),Z7470,(R Z1814 u67 67),(R Z1814 u67 67)⟩⟩,⟨⟨(R u71 Z365 71),Z2334,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z751 71),(R u116 Z3106 116),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1392,Z3868,Z1392,Z1392⟩,⟨(R u116 Z1850 116),Z7714,(R u116 Z1850 116),(R u116 Z1850 116)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R u102 (R Z1976 u98 98) 102) u110 110) u118 118),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z462 u12 12) u42 42),Z2489,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R u20 Z976 20),Z3359,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1580,(R Z6808 u28 28),Z1580,Z1580⟩⟩,⟨⟨(R (R Z269 u5 5) u38 38),(R u71 Z2021 71),(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,⟨Z654,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),Z654,Z654⟩,⟨(R u71 Z1172 71),Z3471,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1655,(R Z6961 u28 28),Z1655,Z1655⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z716 7),(R u57 (R u43 Z3032 43) 57),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u121 Z1279 121),Z3670,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1818,(R (R Z7589 u28 28) u98 98),Z1818,Z1818⟩⟩,⟨⟨(R u71 Z369 71),(R Z2347 u125 125),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z782,(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),Z782,Z782⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R (R Z4770 u12 12) u22 22) u76 76) u86 86),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u116 Z1854 116),(R Z7798 u98 98),(R u116 Z1854 116),(R u116 Z1854 116)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u7 Z1987 7),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z2632,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1129,Z3376,Z1129,Z1129⟩,⟨(R u127 Z1588 127),(R (R Z6840 u28 28) u98 98),(R u127 Z1588 127),(R u127 Z1588 127)⟩⟩,⟨⟨(R u102 Z291 102),(R Z2052 u38 38),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z683,(R u127 (R u117 Z2862 117) 127),Z683,Z683⟩,⟨(R u56 (R u20 Z1200 20) 56),Z3568,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u1 Z1666 1),(R Z7217 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩⟩,⟨⟨(R u7 Z339 7),(R u43 Z2207 43),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z725 7),(R u127 (R u121 Z3055 121) 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),Z3696,(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58)⟩,⟨Z1823,(R Z7593 u28 28),Z1823,Z1823⟩⟩,⟨⟨(R u1 Z392 1),(R Z2425 u63 63),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z809 u76 76),(R u127 (R Z3260 u125 125) 127),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1484,(R (R (R (R Z4782 u12 12) u22 22) u76 76) u86 86),Z1484,Z1484⟩,(R u116 Z1864 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u117 (R u102 Z1900 102) 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z422 65),Z2459,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z849 65),(R u126 Z3302 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1496 u125 125),(R (R Z4841 u12 12) u76 76),(R Z1496 u125 125),(R Z1496 u125 125)⟩⟩,⟨⟨Z141,(R u7 Z1997 7),Z141,Z141⟩,⟨Z631,(R Z2665 u113 113),Z631,Z631⟩,⟨(R u7 Z1146 7),Z3386,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1606,(R Z6858 u98 98),Z1606,Z1606⟩⟩,⟨⟨(R u71 Z321 71),(R u121 (R u106 Z2117 106) 121),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z695,(R u56 Z2888 56),Z695,Z695⟩,⟨(R (R (R Z1234 u84 84) u86 86) u120 120),Z3633,(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R (R Z1234 u84 84) u86 86) u120 120)⟩,⟨(R (R Z1735 u38 38) u50 50),Z7418,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z2293 u76 76) u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z746 71),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1389,Z3859,Z1389,Z1389⟩,⟨Z1833,(R Z7696 u28 28),Z1833,Z1833⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R u102 (R Z1971 u98 98) 102) u110 110) u118 118),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z430 65),Z2486,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z964 u67 67) u84 84),Z3352,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u126 Z1542 126),(R Z6738 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩⟩,⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R u71 Z2016 71),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R Z651 u69 69),(R u116 (R u114 Z2706 114) 116),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u71 Z1167 71),Z3445,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1646,Z6874,Z1646,Z1646⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z710 7),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u121 Z1274 121),Z3661,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z7568 u28 28),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩⟩,⟨⟨(R u71 Z366 71),Z2336,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z774,(R u116 Z3117 116),Z774,Z774⟩,⟨Z1393,Z3875,Z1393,Z1393⟩,⟨Z1851,(R (R Z7741 u28 28) u98 98),Z1851,Z1851⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u7 Z1981 7),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u106 Z473 106),Z2497,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R (R (R u20 (R Z996 u18 18) 20) u28 28) u52 52),Z3372,(R (R (R u20 (R Z996 u18 18) 20) u28 28) u52 52),(R (R (R u20 (R Z996 u18 18) 20) u28 28) u52 52)⟩,⟨Z1582,(R Z6831 u98 98),Z1582,Z1582⟩⟩,⟨⟨(R (R (R Z270 u5 5) u22 22) u38 38),(R u71 Z2022 71),(R (R (R Z270 u5 5) u22 22) u38 38),(R (R (R Z270 u5 5) u22 22) u38 38)⟩,⟨Z657,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),Z657,Z657⟩,⟨(R u71 Z1174 71),Z3472,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1656,(R Z7097 u28 28),Z1656,Z1656⟩⟩,⟨⟨(R u7 Z336 7),(R u43 Z2194 43),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z719 7),(R u57 (R u43 Z3034 43) 57),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u121 Z1280 121),Z3689,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1819,(R Z7590 u28 28),Z1819,Z1819⟩⟩,⟨⟨(R u71 Z370 71),Z2401,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z783 u12 12),(R u127 Z3257 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R (R Z4771 u12 12) u22 22) u76 76) u86 86),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u116 Z1861 116),(R Z7799 u98 98),(R u116 Z1861 116),(R u116 Z1861 116)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R u7 Z1990 7),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R u116 Z2645 116),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R u7 Z1132 7),Z3380,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u127 Z1592 127),(R Z6841 u28 28),(R u127 Z1592 127),(R u127 Z1592 127)⟩⟩,⟨⟨(R (R Z294 u69 69) u86 86),(R u102 Z2057 102),(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,⟨Z684,(R u117 Z2863 117),Z684,Z684⟩,⟨(R (R Z1229 u84 84) u86 86),Z3613,(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨(R u1 Z1672 1),(R Z7238 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩⟩,⟨⟨(R u7 Z340 7),Z2242,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z736 71),(R u127 (R u121 Z3057 121) 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1372,Z3750,Z1372,Z1372⟩,⟨Z1825,(R Z7594 u28 28),Z1825,Z1825⟩⟩,⟨⟨(R u1 Z398 1),(R u127 Z2430 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z810 u76 76),(R u127 (R Z3263 u125 125) 127),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1485,(R (R Z4799 u12 12) u76 76),Z1485,Z1485⟩,(R Z1866 u98 98)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11012 ok11012)
