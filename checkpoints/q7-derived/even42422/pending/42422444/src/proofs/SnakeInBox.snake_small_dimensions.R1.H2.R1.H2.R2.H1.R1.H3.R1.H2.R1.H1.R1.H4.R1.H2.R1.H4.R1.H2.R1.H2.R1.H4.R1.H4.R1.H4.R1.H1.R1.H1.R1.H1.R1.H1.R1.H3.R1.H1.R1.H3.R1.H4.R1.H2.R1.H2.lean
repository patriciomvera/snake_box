import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s23608 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8412697176895033917484) (lf 155653) (lf 155653)) (node (lf 7449600047) (lf 1103475378200330276) (lf 7449600047) (lf 7449600047)) (node (lf 104576584816600607743361050) (lf 7674737328758622568468) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3424565)) (node (node (lf 1812127763) (lf 8412616119798322495546) (lf 1812127763) (lf 1812127763)) (node (lf 846779546229620890) (lf 7969669054559328321544) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1859779) (lf 7969732118148251156512) (lf 1859779) (lf 1859779)) (lf 3309935)) (node (node (lf 10478164982626875768844) (lf 1144024264971223112) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 11953940561512800755716) (lf 5534689831825006821388) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1949872) (lf 972868785957175334) (lf 1949872) (lf 1949872)) (lf 12885426183)) (node (node (lf 1026915284114751620) (lf 139654620758136) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928820162635) (lf 7453367388276404027404) (lf 59928820162635) (lf 59928820162635)) (lf 16376365244) (lf 1144000075715411996))) (node (node (node (lf 4630814725) (lf 7379562420672666271798) (lf 4630814725) (lf 4630814725)) (node (lf 12550824083) (lf 134704134553680) (lf 12550824083) (lf 12550824083)) (node (lf 6510321741) (lf 7010501420816051503126) (lf 6510321741) (lf 6510321741)) (lf 3375425)) (node (node (lf 85771907383428) (lf 8412697184591615311930) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115691405495) (lf 6493992579054663139336) (lf 106115691405495) (lf 106115691405495)) (node (lf 57731273252903) (lf 8191264183819008819232) (lf 57731273252903) (lf 57731273252903)) (lf 3391869)) (node (node (lf 8117414157133615890572) (lf 9371927884122838220872) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13423403202) (lf 8781316788803793485836) (lf 13423403202) (lf 13423403202)) (node (lf 2007219) (lf 104465953521726) (lf 2007219) (lf 2007219)) (lf 123151745466379)) (node (node (lf 7046750245) (lf 8486511200076538052698) (lf 7046750245) (lf 7046750245)) (node (lf 7449862223) (lf 6493929535256949604372) (lf 7449862223) (lf 7449862223)) (lf 3318163) (lf 9150566931048665137180))) (node (node (node (lf 139273) (lf 119858981978166) (lf 139273) (lf 139273)) (node (lf 105015777091751) (lf 134704670769240) (lf 105015777091751) (lf 105015777091751)) (node (lf 17114603743) (lf 7674728322658879438870) (lf 17114603743) (lf 17114603743)) (lf 3162443)) (node (node (lf 5972959241) (lf 12885524544) (lf 5972959241) (lf 5972959241)) (node (lf 175926222913568) (lf 7010555456314998652936) (lf 175926222913568) (lf 175926222913568)) (node (lf 57731273498697) (lf 855785095276511268) (lf 57731273498697) (lf 57731273498697)) (lf 10469212171)) (node (node (lf 6510092321) (lf 125351037157452) (lf 6510092321) (lf 6510092321)) (node (lf 48933703852101) (lf 8191048000041778364428) (lf 48933703852101) (lf 48933703852101)) (node (lf 8523800663) (lf 936856481612562500) (lf 8523800663) (lf 8523800663)) (lf 819740899860201500)) (node (node (lf 12550774955) (lf 1103469878763061256) (lf 12550774955) (lf 12550774955)) (node (lf 52232775720983) (lf 7231844334202947633172) (lf 52232775720983) (lf 52232775720983)) (lf 3227927) (lf 7379535393577343860780))) (node (node (node (lf 81000834017446539126980612) (lf 8486529194683838267446) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 136352328261814) (lf 6051198663690790535176) (lf 136352328261814) (lf 136352328261814)) (node (lf 123709890961569) (lf 7969714100451206758426) (lf 123709890961569) (lf 123709890961569)) (lf 3408225)) (node (node (lf 120409073885339) (lf 8486484164185122619456) (lf 120409073885339) (lf 120409073885339)) (node (lf 5033730115) (lf 7305793433487435923464) (lf 5033730115) (lf 5033730115)) (node (lf 15168258218) (lf 8191147093527231856678) (lf 15168258218) (lf 15168258218)) (lf 837769590141796363)) (node (node (lf 12013854883) (lf 16643981398) (lf 12013854883) (lf 12013854883)) (node (lf 119310502125705) (lf 7305658327697637818380) (lf 119310502125705) (lf 119310502125705)) (lf 206716307046488) (lf 8412580074508629049372)) (node (node (lf 95119232770189) (lf 134702523645972) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526963769417) (lf 6494001592850987663380) (lf 66526963769417) (lf 66526963769417)) (lf 3260711) (lf 11543347244)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8486529189186280128556) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953460909) (lf 1103500666968145956) (lf 12953460909) (lf 12953460909)) (node (lf 121510733373595) (lf 7969930269934786052116) (lf 121510733373595) (lf 121510733373595)) (lf 3359031)) (node (node (lf 14161191059) (lf 12482953274) (lf 14161191059) (lf 14161191059)) (node (lf 12685107357) (lf 7453178234893030866952) (lf 12685107357) (lf 12685107357)) (node (lf 57731139018789) (lf 7305658338692754096160) (lf 57731139018789) (lf 57731139018789)) (lf 3424627)) (node (node (lf 121506572230805) (lf 125357748158536) (lf 121506572230805) (lf 121506572230805)) (node (lf 109964384813188) (lf 6124985642184786214924) (lf 109964384813188) (lf 109964384813188)) (node (lf 1007735) (lf 855785096081817648) (lf 1007735) (lf 1007735)) (lf 1026926274868150279)) (node (node (lf 1368103) (lf 1144034160575987798) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 8781541968785162420236) (lf 44535388872717) (lf 44535388872717)) (lf 14093884496544902529086) (lf 125354795368476))) (node (node (node (lf 13221568645) (lf 8043645207327418089526) (lf 13221568645) (lf 13221568645)) (node (lf 169328146415636) (lf 1103490773108179006) (lf 169328146415636) (lf 169328146415636)) (node (lf 14832853149) (lf 6494001593950499291158) (lf 14832853149) (lf 14832853149)) (lf 3506497)) (node (node (lf 10256777044238822162438) (lf 8486529196882861523002) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 140200686117047) (lf 8191093033839028895752) (lf 140200686117047) (lf 140200686117047)) (node (lf 108203214755541699262988326) (lf 972865487422292000) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3506557)) (node (node (lf 1826977) (lf 9150611991234194735176) (lf 1826977) (lf 1826977)) (node (lf 15436669122) (lf 7453160222693544607756) (lf 15436669122) (lf 15436669122)) (node (lf 1859795) (lf 972886383511928902) (lf 1859795) (lf 1859795)) (lf 1144037459110920203)) (node (node (lf 3288637449) (lf 9371972930014716657754) (lf 3288637449) (lf 3288637449)) (node (lf 101553310987325458780586000) (lf 6051225691885624573972) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3383707) (lf 9371954881531346681884))) (node (node (node (lf 13422895236) (lf 136351656640566) (lf 13422895236) (lf 13422895236)) (node (lf 135802102669463) (lf 5682227753418909384712) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332690018337) (lf 7674755344256643710998) (lf 53332690018337) (lf 53332690018337)) (lf 3211601)) (node (node (lf 1261056276323008520) (lf 12885606464) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 106115691389089) (lf 792708308187611144) (lf 106115691389089) (lf 106115691389089)) (node (lf 7047274569) (lf 882795693897973796) (lf 7047274569) (lf 7047274569)) (lf 819749693805658123)) (node (node (lf 123158188531868) (lf 1008926169741606988) (lf 123158188531868) (lf 123158188531868)) (node (lf 48933166948361) (lf 828750301761896460) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986667575) (lf 8191327255104513048646) (lf 7986667575) (lf 7986667575)) (lf 9371765730346996776988)) (node (node (lf 26941055131685) (lf 1103478674856214536) (lf 26941055131685) (lf 26941055131685)) (node (lf 65426780905495) (lf 720657311219318804) (lf 65426780905495) (lf 65426780905495)) (lf 3408153) (lf 7379562415175108132908))) (node (node (node (lf 11543879812) (lf 7379562422871689527354) (lf 11543879812) (lf 11543879812)) (node (lf 1531963) (lf 7305577260705321746440) (lf 1531963) (lf 1531963)) (node (lf 1013431976714764448) (lf 7010510430214329516058) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3539297)) (node (node (lf 981886983818403986) (lf 9371954901322555981888) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 13624713411) (lf 882780300735184904) (lf 13624713411) (lf 13624713411)) (node (lf 1957999) (lf 891813892429758502) (lf 1957999) (lf 1957999)) (lf 981884780365135883)) (node (node (lf 1351717) (lf 126458467762266) (lf 1351717) (lf 1351717)) (node (lf 119311039013001) (lf 8781397853597086302220) (lf 119311039013001) (lf 119311039013001)) (lf 1121531563521802424) (lf 109961632350236)) (node (node (lf 846773498580123812) (lf 1103478675795738646) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 136904298930377) (lf 7969759133148945661972) (lf 136904298930377) (lf 136904298930377)) (lf 3522857) (lf 119858310889516)))) (node (node (node (node (lf 1335443) (lf 9372062976718496792620) (lf 1335443) (lf 1335443)) (node (lf 483379) (lf 134702523793446) (lf 483379) (lf 483379)) (node (lf 999920078253867210) (lf 7453178242589612261398) (lf 999920078253867210) (lf 999920078253867210)) (lf 3359035)) (node (node (lf 7748434236364146507923) (lf 126456320278586) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 864795044787617948) (lf 6493974564656153624584) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 13134568226422339960868) (lf 792721502327144480) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3424633)) (node (node (lf 103914654638221) (lf 981894675970048072) (lf 103914654638221) (lf 103914654638221)) (node (lf 125357748953220) (lf 7010429357724455305228) (lf 125357748953220) (lf 125357748953220)) (node (lf 1007667) (lf 7969849220534656024624) (lf 1007667) (lf 1007667)) (lf 125351037075467)) (node (node (lf 127005875298467) (lf 1144037459110920278) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465223) (lf 8781559983183671934988) (lf 5436465223) (lf 5436465223)) (lf 140203773386943) (lf 981870486714236956))) (node (node (node (lf 11074183301) (lf 900819986133090358) (lf 11074183301) (lf 11074183301)) (node (lf 11437260579116744491030) (lf 1103500669115629636) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 53332690034775) (lf 747680008495218710) (lf 53332690034775) (lf 53332690034775)) (lf 3195205)) (node (node (lf 1543675913) (lf 9372062984415078187066) (lf 1543675913) (lf 1543675913)) (node (lf 17114325179) (lf 7010510420318724866056) (lf 17114325179) (lf 17114325179)) (node (lf 131407143297191) (lf 7010510435711887654948) (lf 131407143297191) (lf 131407143297191)) (lf 3408255)) (node (node (lf 1564823) (lf 704588) (lf 1564823) (lf 1564823)) (node (lf 57729259987013) (lf 6125012663782550487052) (lf 57729259987013) (lf 57729259987013)) (node (lf 2040053) (lf 114361558171728) (lf 2040053) (lf 2040053)) (lf 774704903586414620)) (node (node (lf 1333122667527847972) (lf 9371972933313251541088) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 1728595) (lf 7305604288900155785236) (lf 1728595) (lf 1728595)) (lf 3260685) (lf 9371981903129110954012))) (node (node (node (lf 106507) (lf 1116992771199778870) (lf 106507) (lf 106507)) (node (lf 7010591510958326464662) (lf 7231754255613330292744) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12986944728738332016672) (lf 999881587628425238) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3490135)) (node (node (lf 10404368996933625331722) (lf 126456722931776) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 106115557105825) (lf 936849886690279432) (lf 106115557105825) (lf 106115557105825)) (node (lf 8121032777) (lf 936838889426518052) (lf 8121032777) (lf 8121032777)) (lf 94563100622859)) (node (node (lf 3422871587) (lf 1035953265466703948) (lf 3422871587) (lf 3422871587)) (node (lf 57729796874249) (lf 7453205258689818394636) (lf 57729796874249) (lf 57729796874249)) (node (lf 17114783975) (lf 972891875701358672) (lf 17114783975) (lf 17114783975)) (lf 102265050841116)) (node (node (lf 11068262641749675245580) (lf 1103490769484300296) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 103367511432038939215052822) (lf 7010501419716539875348) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3277083) (lf 8412580083304722071596))) (node (node (node (lf 3288473613) (lf 8412580091001303466042) (lf 3288473613) (lf 3288473613)) (node (lf 11585104751532957843482) (lf 5903633718300100444168) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6913040483) (lf 909828290133966874) (lf 6913040483) (lf 6913040483)) (lf 3457381)) (node (node (lf 15944730714125) (lf 9371981922920320254016) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161600707) (lf 891787499989942280) (lf 14161600707) (lf 14161600707)) (node (lf 1648386740299874350) (lf 999900283486847014) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 864793387331960843)) (node (node (lf 6778363941) (lf 126458870415456) (lf 6778363941) (lf 6778363941)) (node (lf 972891882211819656) (lf 8191120057635816423436) (lf 972891882211819656) (lf 972891882211819656)) (lf 1007675) (lf 8486403079600620503068)) (node (node (lf 3288719403) (lf 1103472078994309146) (lf 3288719403) (lf 3288719403)) (node (lf 16644776136) (lf 882806691967041556) (lf 16644776136) (lf 16644776136)) (lf 3326251) (lf 136350985551916)))) (node (node (node (node (lf 1089541) (lf 8043618185729653817398) (lf 1089541) (lf 1089541)) (node (lf 12550856883) (lf 1103503966308384816) (lf 12550856883) (lf 12550856883)) (node (lf 1810525) (lf 7010483406417541988374) (lf 1810525) (lf 1810525)) (lf 3277119)) (node (node (lf 85771907383428) (lf 1008908577555529786) (lf 85771907383428) (lf 85771907383428)) (node (lf 69823350956087) (lf 7674566185375712411656) (lf 69823350956087) (lf 69823350956087)) (node (lf 134155788124324) (lf 999900283084193824) (lf 134155788124324) (lf 134155788124324)) (lf 3539321)) (node (node (lf 8117288054694580748428) (lf 1117002666804428872) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 98530627489893313900199942) (lf 7674512144379207122956) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13651140118577370775602) (lf 972874283515314224) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 15435874315)) (node (node (lf 15436529831) (lf 1117019159478976598) (lf 15436529831) (lf 15436529831)) (node (lf 6375989323) (lf 5682272796012252938260) (lf 6375989323) (lf 6375989323)) (lf 140203706269886) (lf 1144000075715493916))) (node (node (node (lf 188423) (lf 12214435894) (lf 188423) (lf 188423)) (node (lf 11437512784544503480342) (lf 1103500669249847366) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 69825498701903) (lf 972878684648833046) (lf 69825498701903) (lf 69825498701903)) (lf 3260743)) (node (node (lf 5972877321) (lf 8043681241621995257920) (lf 5972877321) (lf 5972877321)) (node (lf 35738356162593) (lf 8191102041038283653128) (lf 35738356162593) (lf 35738356162593)) (node (lf 1108012517094375590) (lf 747687705076613156) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 837755296490422283)) (node (node (lf 1318945) (lf 15435874380) (lf 1318945) (lf 1318945)) (node (lf 44535120453641) (lf 7231817308207136849932) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121147495) (lf 972881980096708670) (lf 8121147495) (lf 8121147495)) (lf 9371720694350722990108)) (node (node (lf 1400875) (lf 9371981942711529554020) (lf 1400875) (lf 1400875)) (node (lf 14698569923) (lf 6125039689778361270292) (lf 14698569923) (lf 14698569923)) (lf 3244303) (lf 100067101294636))) (node (node (node (lf 1155085) (lf 9150566945342316298294) (lf 1155085) (lf 1155085)) (node (lf 9076653869361651826838) (lf 630578721601978376) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123710025212065) (lf 7010483408616565243930) (lf 123710025212065) (lf 123710025212065)) (lf 3490139)) (node (node (lf 12550643867) (lf 1026926274868330560) (lf 12550643867) (lf 12550643867)) (node (lf 869299194305052832) (lf 7305766411889671651336) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15235375275) (lf 828759099599880230) (lf 15235375275) (lf 15235375275)) (lf 1008900880973791243)) (node (node (lf 11476967587) (lf 14630469718) (lf 11476967587) (lf 11476967587)) (node (lf 119310502125765) (lf 7453223273088327909388) (lf 119310502125765) (lf 119310502125765)) (lf 2039929) (lf 8412553052910864777244)) (node (node (lf 97318390292645) (lf 134702523580428) (lf 97318390292645) (lf 97318390292645)) (node (lf 6510288983) (lf 7969732111551181389844) (lf 6510288983) (lf 6510288983)) (lf 3440925) (lf 8265042159511796252716))) (node (node (node (lf 5436088337) (lf 109963645616186) (lf 5436088337) (lf 5436088337)) (node (lf 105015911211163) (lf 828744803935240200) (lf 105015911211163) (lf 105015911211163)) (node (lf 15369789635) (lf 6125057710773940551712) (lf 15369789635) (lf 15369789635)) (lf 3424615)) (node (node (lf 10477894764999764770828) (lf 981894675969966152) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1613893) (lf 936823496263729160) (lf 1613893) (lf 1613893)) (node (lf 17114718439) (lf 8191246172719034187814) (lf 17114718439) (lf 17114718439)) (lf 102260353220619)) (node (node (lf 125905692565667) (lf 136354743648356) (lf 125905692565667) (lf 125905692565667)) (node (lf 12175256455500754599946) (lf 972878683977744396) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 208915397443676) (lf 981870486714155036)) (node (node (lf 4228243499) (lf 1103478676466827296) (lf 4228243499) (lf 4228243499)) (node (lf 52232909840411) (lf 999900282278887444) (lf 52232909840411) (lf 52232909840411)) (lf 3522861) (lf 1026915279752052780))))) (node (node (node (node (node (lf 286725) (lf 8486484153190006341676) (lf 286725) (lf 286725)) (node (lf 1450033) (lf 1103478676735262756) (lf 1450033) (lf 1450033)) (node (lf 122610379350219) (lf 891794097059708948) (lf 122610379350219) (lf 122610379350219)) (lf 3473717)) (node (node (lf 10134659219) (lf 9371846811632964010042) (lf 10134659219) (lf 10134659219)) (node (lf 855786745484361882) (lf 675614717875765256) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1859747) (lf 738678306798600224) (lf 1859747) (lf 1859747)) (lf 3342703)) (node (node (lf 88521223397517) (lf 13422477384) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907571876035) (lf 5682263784414951669772) (lf 125907571876035) (lf 125907571876035)) (node (lf 15973613744) (lf 999890383721447462) (lf 15973613744) (lf 15973613744)) (lf 12885426187)) (node (node (lf 125355399856260) (lf 1026940568519524438) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535388921869) (lf 7453376395475658784780) (lf 44535388921869) (lf 44535388921869)) (lf 2089087) (lf 10469687324))) (node (node (node (lf 9463472261) (lf 864791189114060854) (lf 9463472261) (lf 9463472261)) (node (lf 837769598262853778) (lf 134704671424600) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6510321693) (lf 7969732112650693017622) (lf 6510321693) (lf 6510321693)) (lf 3408193)) (node (node (lf 10470203524) (lf 8486484160886587736122) (lf 10470203524) (lf 10470203524)) (node (lf 12953575611) (lf 828752500516749320) (lf 12953575611) (lf 12953575611)) (node (lf 61029808136231) (lf 8191291205416773091360) (lf 61029808136231) (lf 61029808136231)) (lf 3416479)) (node (node (lf 1319067) (lf 8412724213885960978504) (lf 1319067) (lf 1319067)) (node (lf 126457260597442) (lf 6272568601973985820684) (lf 126457260597442) (lf 126457260597442)) (node (lf 2023651) (lf 891820490707484740) (lf 2023651) (lf 2023651)) (lf 139646433148939)) (node (node (lf 3288653833) (lf 9150593986731289870426) (lf 3288653833) (lf 3288653833)) (node (lf 1712209) (lf 828744804740546580) (lf 1712209) (lf 1712209)) (lf 3449251) (lf 9371927859933582409756))) (node (node (node (lf 598025) (lf 123157516910646) (lf 598025) (lf 598025)) (node (lf 105015777091735) (lf 1071975466825269336) (lf 105015777091735) (lf 105015777091735)) (node (lf 17114587355) (lf 7674737329858134196246) (lf 17114587355) (lf 17114587355)) (lf 3195211)) (node (node (lf 1261056276323024916) (lf 105558888251456) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 106115691421881) (lf 7305703361494888349704) (lf 106115691421881) (lf 106115691421881)) (node (lf 7047274597) (lf 936849888569327652) (lf 7047274597) (lf 7047274597)) (lf 85767678558219)) (node (node (lf 12953329821) (lf 126450683002956) (lf 12953329821) (lf 12953329821)) (node (lf 57729796874309) (lf 8781343810401557757964) (lf 57729796874309) (lf 57729796874309)) (node (lf 8523800631) (lf 972885278631592004) (lf 8523800631) (lf 8523800631)) (lf 8264961085922410414108)) (node (node (lf 12550758563) (lf 1103472077786349576) (lf 12550758563) (lf 12550758563)) (node (lf 48934106488855) (lf 7305631310497920057364) (lf 48934106488855) (lf 48934106488855)) (lf 3277079) (lf 102266124582956))) (node (node (node (lf 95118293049477) (lf 9371972910223507357750) (lf 95118293049477) (lf 95118293049477)) (node (lf 136352328261814) (lf 6124985639985762959368) (lf 136352328261814) (lf 136352328261814)) (node (lf 123709890896033) (lf 7453223280784909303834) (lf 123709890896033) (lf 123709890896033)) (lf 3440993)) (node (node (lf 14698111123) (lf 9150566950839874437184) (lf 14698111123) (lf 14698111123)) (node (lf 5033746499) (lf 7453367386077380771848) (lf 5033746499) (lf 5033746499)) (node (lf 7315693645) (lf 792724800862027814) (lf 7315693645) (lf 7315693645)) (lf 100060658843659)) (node (node (lf 15235080355) (lf 17046683734) (lf 15235080355) (lf 15235080355)) (node (lf 119311039013061) (lf 7453232280287582666764) (lf 119311039013061) (lf 119311039013061)) (lf 136905775325369) (lf 9150449837458353291292)) (node (node (lf 103915460059277) (lf 972858891627593748) (lf 103915460059277) (lf 103915460059277)) (node (lf 6510288969) (lf 828753600833699860) (lf 6510288969) (lf 6510288969)) (lf 3375401) (lf 981879282807177260)))) (node (node (node (node (lf 1204357) (lf 9150611975841031946284) (lf 1204357) (lf 1204357)) (node (lf 12886352044) (lf 1103503965503078436) (lf 12886352044) (lf 12886352044)) (node (lf 122610245066955) (lf 936830093333495828) (lf 122610245066955) (lf 122610245066955)) (lf 3408183)) (node (node (lf 12013723795) (lf 119859250413626) (lf 12013723795) (lf 12013723795)) (node (lf 12953559213) (lf 693629116385280008) (lf 12953559213) (lf 12953559213)) (node (lf 13134568226422340206660) (lf 7969741125347505913888) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3252619)) (node (node (lf 121506572230797) (lf 126457259802696) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026930679425286276) (lf 6272559594774731063308) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 974947) (lf 936849889374634032) (lf 974947) (lf 974947)) (lf 622603)) (node (node (lf 3691307043) (lf 1026943867054456918) (lf 3691307043) (lf 3691307043)) (node (lf 59928820162573) (lf 7969903243938975268876) (lf 59928820162573) (lf 59928820162573)) (lf 14093884496544902398014) (lf 126454307012636))) (node (node (node (lf 10000375941) (lf 8412580088802280210486) (lf 10000375941) (lf 10000375941)) (node (lf 20669825044) (lf 1103500668712976446) (lf 20669825044) (lf 20669825044)) (node (lf 15101304989) (lf 828753600967917590) (lf 15101304989) (lf 15101304989)) (lf 3522881)) (node (node (lf 12282159251) (lf 9371972912422530613306) (lf 12282159251) (lf 12282159251)) (node (lf 17114341567) (lf 738665112659066888) (lf 17114341567) (lf 17114341567)) (node (lf 131407143526567) (lf 1071944679627227168) (lf 131407143526567) (lf 131407143526567)) (lf 3539325)) (node (node (lf 1269911) (lf 9371972920119112007752) (lf 1269911) (lf 1269911)) (node (lf 1646665) (lf 7674521151578461880332) (lf 1646665) (lf 1646665)) (node (lf 1859763) (lf 108864000032838) (lf 1859763) (lf 1859763)) (lf 1144039658134208523)) (node (node (lf 7046832165) (lf 9371981937213971415130) (lf 7046832165) (lf 7046832165)) (node (lf 12396576851988690042896) (lf 6125012668180596998164) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3178765) (lf 8486529180390187106332))) (node (node (node (lf 13422895236) (lf 139650191573046) (lf 13422895236) (lf 13422895236)) (node (lf 105015642841255) (lf 5903588682303826657288) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332689952801) (lf 936831192845123606) (lf 53332689952801) (lf 53332689952801)) (lf 3342673)) (node (node (lf 1269787) (lf 119859653066816) (lf 1269787) (lf 1269787)) (node (lf 106115691323553) (lf 855785093397463048) (lf 106115691323553) (lf 106115691323553)) (node (lf 66527500738633) (lf 7969885242734605287460) (lf 66527500738633) (lf 66527500738633)) (lf 837764092583575563)) (node (node (lf 2617548835) (lf 1026940568519524428) (lf 2617548835) (lf 2617548835)) (node (lf 57729259970569) (lf 7010483400919983849484) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114800375) (lf 972886378143219782) (lf 17114800375) (lf 17114800375)) (lf 7084387479601361141788)) (node (node (lf 26941055131661) (lf 134702523547656) (lf 26941055131661) (lf 26941055131661)) (node (lf 103367511432038939215151174) (lf 6125057704176870785044) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3424537) (lf 864785691555921964))) (node (node (node (lf 11544002701) (lf 105565599039546) (lf 11544002701) (lf 11544002701)) (node (lf 34638576050203) (lf 7674512142180183867400) (lf 34638576050203) (lf 34638576050203)) (node (lf 1013431976714698912) (lf 7305676349792728727578) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3375461)) (node (node (lf 1286173) (lf 8486529200181396406336) (lf 1286173) (lf 1286173)) (node (lf 14161584323) (lf 7453376393276635529224) (lf 14161584323) (lf 14161584323)) (node (lf 69826438291535) (lf 909828290939273254) (lf 69826438291535) (lf 69826438291535)) (lf 1008906378532012043)) (node (node (lf 303139) (lf 136354072559706) (lf 303139) (lf 303139)) (node (lf 972891882211819716) (lf 7010528436916257636364) (lf 972891882211819716) (lf 972891882211819716)) (lf 136905573990584) (lf 900805693153017884)) (node (node (lf 846773498580123788) (lf 134702523662358) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 136354476007624) (lf 7969786154746709934100) (lf 136354476007624) (lf 136354476007624)) (lf 3195179) (lf 123156845821996)))) (node (node (node (node (lf 1597587) (lf 7379535399074901999670) (lf 1597587) (lf 1597587)) (node (lf 3959873587) (lf 972868787232243750) (lf 3959873587) (lf 3959873587)) (node (lf 999920078253867162) (lf 6125039690877872898070) (lf 999920078253867162) (lf 999920078253867162)) (lf 3391803)) (node (node (lf 1220629) (lf 136351925076026) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 828750301493461000) (lf 1564735) (lf 1564735)) (node (lf 134155788370116) (lf 855785095008075808) (lf 134155788370116) (lf 134155788370116)) (lf 3449251)) (node (node (lf 121506840682637) (lf 1008916274136924232) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630279) (lf 7231790286609372577804) (lf 1630279) (lf 1630279)) (node (lf 811091) (lf 855780693203468336) (lf 811091) (lf 811091)) (lf 704523)) (node (node (lf 12215181474) (lf 1035953265466703958) (lf 12215181474) (lf 12215181474)) (node (lf 6376005711) (lf 972854492306014220) (lf 6376005711) (lf 6376005711)) (lf 140204243271902) (lf 1008892084881113116))) (node (node (node (lf 13221666949) (lf 109963377180726) (lf 13221666949) (lf 13221666949)) (node (lf 11437512784544503578662) (lf 972885279906660420) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332690034767) (lf 7969786155846221561878) (lf 53332690034767) (lf 53332690034767)) (lf 3227973)) (node (node (lf 5972877333) (lf 900825483691229248) (lf 5972877333) (lf 5972877333)) (node (lf 17114325175) (lf 7305658325498614562824) (lf 17114325175) (lf 17114325175)) (node (lf 1108016365720846534) (lf 7674593222366639472676) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3441023)) (node (node (lf 1826967) (lf 14630469708) (lf 1826967) (lf 1826967)) (node (lf 40136939708425) (lf 6272586616372495335436) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007269) (lf 999917876880851032) (lf 2007269) (lf 2007269)) (lf 8043555121041219354652)) (node (node (lf 1333122666856742920) (lf 9371981940512506298464) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 6107619411) (lf 7453178241490100633620) (lf 6107619411) (lf 6107619411)) (lf 3293453) (lf 9372062967922403770396))) (node (node (node (lf 221195) (lf 1144014369366655030) (lf 221195) (lf 221195)) (node (lf 9076653869361651925158) (lf 7305541231908302716936) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12986944727638820388896) (lf 6051252716781923729434) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3359067)) (node (node (lf 10404369013426366930954) (lf 136352327729216) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 106115288670369) (lf 972878683709308936) (lf 106115288670369) (lf 106115288670369)) (node (lf 13282196222757368004680) (lf 8191327236412815376420) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 11543085067)) (node (node (lf 6644097059) (lf 1144039658134208588) (lf 6644097059) (lf 6644097059)) (node (lf 57730333745161) (lf 7674566187574735667212) (lf 57730333745161) (lf 57730333745161)) (node (lf 17114783927) (lf 1071978764487688286) (lf 17114783927) (lf 17114783927)) (lf 837755298369716252)) (node (node (lf 11068532859376786292772) (lf 1103500665089097736) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1777753) (lf 7231862348601457147924) (lf 1777753) (lf 1777753)) (lf 3293467) (lf 900814488574951468))) (node (node (node (lf 5435957261) (lf 8486367067296275890234) (lf 5435957261) (lf 5435957261)) (node (lf 11585104749883086422042) (lf 6051207670890045292552) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6913024067) (lf 7305766421785276301338) (lf 6913024067) (lf 6913024067)) (lf 3506533)) (node (node (lf 18143888187405) (lf 9372062987713613070400) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235342531) (lf 8781541966586139164680) (lf 15235342531) (lf 15235342531)) (node (lf 13503584176538181550126) (lf 101166210678822) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 900822184887795723)) (node (node (lf 303109) (lf 136354475212896) (lf 303109) (lf 303109)) (node (lf 972891882211803272) (lf 765688909446594572) (lf 972891882211803272) (lf 972891882211803272)) (lf 1007725) (lf 9371846795140289593372)) (node (node (lf 4228259887) (lf 972862190162477082) (lf 4228259887) (lf 4228259887)) (node (lf 136354476007624) (lf 891813891221798932) (lf 136354476007624) (lf 136354476007624)) (lf 3391789) (lf 139649520484396)))) (node (node (node (node (lf 2483101701) (lf 8412553067204515938358) (lf 2483101701) (lf 2483101701)) (node (lf 12282388643) (lf 134701986414640) (lf 12282388643) (lf 12282388643)) (node (lf 6510321755) (lf 7969714098252183502870) (lf 6510321755) (lf 6510321755)) (lf 3309887)) (node (node (lf 85771907383428) (lf 1026922976333447226) (lf 85771907383428) (lf 85771907383428)) (node (lf 69823216705591) (lf 7969714090555602108424) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892455) (lf 7969849211738563002400) (lf 1892455) (lf 1892455)) (lf 3187075)) (node (node (lf 8117414157133615939732) (lf 1144024264971305032) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 98531217785703672605851654) (lf 7969660049559096819724) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023669) (lf 882809992917844030) (lf 2023669) (lf 2023669)) (lf 16643981323)) (node (node (lf 126456052375714) (lf 1144040757645852758) (lf 126456052375714) (lf 126456052375714)) (node (lf 7449731147) (lf 5903633724897170210836) (lf 7449731147) (lf 7449731147)) (lf 1148553160883421374) (lf 8265123215508996046876))) (node (node (node (lf 319495) (lf 100061330112566) (lf 319495) (lf 319495)) (node (lf 105015777091763) (lf 972886379418288198) (lf 105015777091763) (lf 105015777091763)) (node (lf 69825364451415) (lf 999900282413105174) (lf 69825364451415) (lf 69825364451415)) (lf 3293511)) (node (node (lf 2214764553) (lf 8412616123096857378880) (lf 2214764553) (lf 2214764553)) (node (lf 175926223028272) (lf 747672311913824264) (lf 175926223028272) (lf 175926223028272)) (node (lf 1108016365720617126) (lf 828759099465662500) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 864776894657298443)) (node (node (lf 4362346525) (lf 16643981388) (lf 4362346525) (lf 4362346525)) (node (lf 57730333745223) (lf 7305604284502109274124) (lf 57730333745223) (lf 57730333745223)) (node (lf 8121147479) (lf 7969885260326791331908) (lf 8121147479) (lf 8121147479)) (lf 6863008536317934354460)) (node (node (lf 90067113590792198824411146) (lf 9372063008604333998182) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698569875) (lf 6493974571253223391252) (lf 14698569875) (lf 14698569875)) (lf 3260687) (lf 819749695953223724))) (node (node (node (lf 42334217805837) (lf 9371927874227233570870) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076653868811560468630) (lf 5534689829625983565832) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025179345) (lf 7231844337501482516506) (lf 123710025179345) (lf 123710025179345)) (lf 3539291)) (node (node (lf 14698127515) (lf 1144019866924793920) (lf 14698127515) (lf 14698127515)) (node (lf 869298094524989600) (lf 7674701293364533772296) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15973761226) (lf 7010555472807673069606) (lf 15973761226) (lf 15973761226)) (lf 1026915279751708679)) (node (node (lf 12013838499) (lf 15033172054) (lf 12013838499) (lf 12013838499)) (node (lf 110514274869385) (lf 6272640659568023879692) (lf 110514274869385) (lf 110514274869385)) (lf 1693419988264484952) (lf 9371783744745506291740)) (node (node (lf 103915728511147) (lf 1103464382010146836) (lf 103915728511147) (lf 103915728511147)) (node (lf 66526426882121) (lf 8191093040436098662420) (lf 66526426882121) (lf 66526426882121)) (lf 3490077) (lf 8412616112101741101100))) (node (node (node (lf 5436219409) (lf 900822185827434554) (lf 5436219409) (lf 5436219409)) (node (lf 855787295844221098) (lf 7010438362724686807048) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15369789603) (lf 7010501426313609642016) (lf 15369789603) (lf 15369789603)) (lf 3457383)) (node (node (lf 10478164982626875818004) (lf 1008916274136842312) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 55530505183301) (lf 972852293282758664) (lf 55530505183301) (lf 55530505183301)) (node (lf 17114718439) (lf 891803992664358950) (lf 17114718439) (lf 17114718439)) (lf 981886979388424203)) (node (node (lf 125905692565637) (lf 139653278580836) (lf 125905692565637) (lf 125905692565637)) (node (lf 14698504387) (lf 7305766414088694906892) (lf 14698504387) (lf 14698504387)) (lf 2007261) (lf 1008892084881031196)) (node (node (lf 7449468971) (lf 134702523744288) (lf 7449468971) (lf 7449468971)) (node (lf 104576584825608357357961290) (lf 101165002719252) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3309873) (lf 1035922479141011500))))) (node (node (node (node (node (lf 548875) (lf 9150566939844758159404) (lf 548875) (lf 548875)) (node (lf 4362477613) (lf 134702523777060) (lf 4362477613) (lf 4362477613)) (node (lf 122610379350171) (lf 7674755343157132083220) (lf 122610379350171) (lf 122610379350171)) (lf 3506485)) (node (node (lf 10403094675) (lf 12482871354) (lf 10403094675) (lf 10403094675)) (node (lf 12953559227) (lf 5903651732698609958920) (lf 12953559227) (lf 12953559227)) (node (lf 1876069) (lf 6494001599448057430048) (lf 1876069) (lf 1876069)) (lf 3482023)) (node (node (lf 121506840682651) (lf 119860189937736) (lf 121506840682651) (lf 121506840682651)) (node (lf 125907571875973) (lf 5903624713299868942348) (lf 125907571875973) (lf 125907571875973)) (node (lf 15973613744) (lf 8781650069469870669862) (lf 15973613744) (lf 15973613744)) (lf 105558888153099)) (node (node (lf 1026915284114751620) (lf 1035947767908483158) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 42336231399437) (lf 8191246158425383026700) (lf 42336231399437) (lf 42336231399437)) (lf 69826438225983) (lf 119857237147676))) (node (node (node (lf 10000343173) (lf 105565330604086) (lf 10000343173) (lf 10000343173)) (node (lf 20669939748) (lf 134705074077790) (lf 20669939748) (lf 20669939748)) (node (lf 6241755165) (lf 8191093041535610290198) (lf 6241755165) (lf 6241755165)) (lf 3440961)) (node (node (lf 1237015) (lf 9150566947541339553850) (lf 1237015) (lf 1237015)) (node (lf 140200686117051) (lf 7674584199774221926408) (lf 140200686117051) (lf 140200686117051)) (node (lf 108203214782563847118798918) (lf 936836690403262496) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3441021)) (node (node (lf 1319063) (lf 8486511190180933402696) (lf 1319063) (lf 1319063)) (node (lf 126457260597442) (lf 7010438364923710062604) (lf 126457260597442) (lf 126457260597442)) (node (lf 2023635) (lf 972885284000301124) (lf 2023635) (lf 2023635)) (lf 1026940568519524363)) (node (node (lf 7046832167) (lf 8486529214475047567450) (lf 7046832167) (lf 7046832167)) (node (lf 53331750395977) (lf 7969669061156398088212) (lf 53331750395977) (lf 53331750395977)) (lf 3514795) (lf 8412724189696705167388))) (node (node (node (lf 1122436) (lf 125356540198966) (lf 1122436) (lf 1122436)) (node (lf 101717107859607) (lf 134705073422430) (lf 101717107859607) (lf 101717107859607)) (node (lf 139653010940122) (lf 7969885235038023893014) (lf 139653010940122) (lf 139653010940122)) (lf 3260747)) (node (node (lf 1261056275651919880) (lf 981890277923455040) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 106115691421873) (lf 7969786148149640167432) (lf 106115691421873) (lf 106115691421873)) (node (lf 66527500755017) (lf 101166076461092) (lf 66527500755017) (lf 66527500755017)) (lf 1008892084880637963)) (node (node (lf 15101075617) (lf 136347495612492) (lf 15101075617) (lf 15101075617)) (node (lf 44535120437257) (lf 6051252709085342334988) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798679) (lf 7969930297422576746566) (lf 7986798679) (lf 7986798679)) (lf 8412535038512355262492)) (node (node (lf 102266125508770) (lf 1103473177297993736) (lf 102266125508770) (lf 102266125508770)) (node (lf 47834326425623) (lf 7453205263087864905748) (lf 47834326425623) (lf 47834326425623)) (lf 3326231) (lf 8043618180232095678508))) (node (node (node (lf 94568470126724) (lf 9371981917422762115126) (lf 94568470126724) (lf 94568470126724)) (node (lf 16644513974) (lf 6493920521460625080328) (lf 16644513974) (lf 16644513974)) (node (lf 123709622460577) (lf 6272640667264605274138) (lf 123709622460577) (lf 123709622460577)) (lf 3490145)) (node (node (lf 14698373275) (lf 8412724209487914467392) (lf 14698373275) (lf 14698373275)) (node (lf 97322144410151951708749891) (lf 7674728314962298044424) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 7315693613) (lf 855785095410728998) (lf 7315693613) (lf 7315693613)) (lf 12214255627)) (node (node (lf 12013887651) (lf 123159932829786) (lf 12013887651) (lf 12013887651)) (node (lf 114912455598217) (lf 8191102043237306908684) (lf 114912455598217) (lf 114912455598217)) (lf 136905708437720) (lf 9371810766343270563868)) (node (node (lf 103915728511141) (lf 134700107366420) (lf 103915728511141) (lf 103915728511141)) (node (lf 8120967257) (lf 7969741118750436147220) (lf 8120967257) (lf 8120967257)) (lf 3408169) (lf 1144008871808434220)))) (node (node (node (node (lf 1335429) (lf 9371972904725949218860) (lf 1335429) (lf 1335429)) (node (lf 1466419) (lf 134701181108260) (lf 1466419) (lf 1466419)) (node (lf 122610245001371) (lf 8191327227616722354196) (lf 122610245001371) (lf 122610245001371)) (lf 3424567)) (node (node (lf 14161207443) (lf 123157785346106) (lf 14161207443) (lf 14161207443)) (node (lf 12953559197) (lf 6051252706886319079432) (lf 12953559197) (lf 12953559197)) (node (lf 13134568226422340206628) (lf 747685506053357600) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3375481)) (node (node (lf 103914654638229) (lf 136352864600136) (lf 103914654638229) (lf 103914654638229)) (node (lf 1026930679425286276) (lf 6493920523659648335884) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 974899) (lf 972878686393663536) (lf 974899) (lf 974899)) (lf 119852807847947)) (node (node (lf 6912663591) (lf 1035951066443415638) (lf 6912663591) (lf 6912663591)) (node (lf 100344827939107644646129676) (lf 8191264172823892541452) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 14093884496544365527102) (lf 136349911810076))) (node (node (node (lf 11074117765) (lf 8486367065097252634678) (lf 11074117765) (lf 11074117765)) (node (lf 1499191) (lf 1103490773510832196) (lf 1499191) (lf 1499191)) (node (lf 123160135155868) (lf 7305658333195195957270) (lf 123160135155868) (lf 123160135155868)) (lf 3547567)) (node (node (lf 12215050386) (lf 9150620990736868098106) (lf 12215050386) (lf 12215050386)) (node (lf 12819325111) (lf 6494001586253917896712) (lf 12819325111) (lf 12819325111)) (node (lf 127008828350631) (lf 6494001601647080685604) (lf 127008828350631) (lf 127008828350631)) (lf 3359103)) (node (node (lf 1564827) (lf 9150620998433449492552) (lf 1564827) (lf 1564827)) (node (lf 44535120453701) (lf 8191029985643268849676) (lf 44535120453701) (lf 44535120453701)) (node (lf 1728691) (lf 972888582535184458) (lf 1728691) (lf 1728691)) (lf 7379472334386467536924)) (node (node (lf 7046733833) (lf 9372063002007264231514) (lf 7046733833) (lf 7046733833)) (node (lf 15101206729) (lf 828747003763834900) (lf 15101206729) (lf 15101206729)) (lf 3195149) (lf 9371972895929856196636))) (node (node (node (lf 1638537) (lf 1026920777310191670) (lf 1638537) (lf 1638537)) (node (lf 100617327796375) (lf 6124949611188743929864) (lf 100617327796375) (lf 100617327796375)) (node (lf 12986944728738600517712) (lf 8191327228716233981974) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359063)) (node (node (lf 50031738724379) (lf 123158187999296) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115557171377) (lf 882806691161735176) (lf 106115557171377) (lf 106115557171377)) (node (lf 8121032805) (lf 8191246171619522560036) (lf 8121032805) (lf 8121032805)) (lf 864785690750451723)) (node (node (lf 2885984291) (lf 1117012562409111628) (lf 2885984291) (lf 2885984291)) (node (lf 57730333810761) (lf 7231844329804901122060) (lf 57730333810761) (lf 57730333810761)) (node (lf 16712130791) (lf 999907975907491910) (lf 16712130791) (lf 16712130791)) (lf 7379535384781250838556)) (node (node (lf 59926403964965) (lf 1103486371437723656) (lf 59926403964965) (lf 59926403964965)) (node (lf 103367511432038939215151126) (lf 6493992585651732906004) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3490073) (lf 105564659515436))) (node (node (node (lf 94568470126724) (lf 864793388808405050) (lf 94568470126724) (lf 94568470126724)) (node (lf 11585104751532957909034) (lf 7969660047360073564168) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1013431976446263456) (lf 8781415875692177211418) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3391845)) (node (node (lf 18143888236565) (lf 9371972915721065496640) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235326147) (lf 7674737322161552801800) (lf 15235326147) (lf 15235326147)) (node (lf 69826438291503) (lf 936849888703545382) (lf 69826438291503) (lf 69826438291503)) (lf 1026920777309929483)) (node (node (lf 6778298403) (lf 139652607492186) (lf 6778298403) (lf 6778298403)) (node (lf 936859236700815496) (lf 7305676342096147333132) (lf 936859236700815496) (lf 936859236700815496)) (lf 1040507) (lf 8265042150715703230492)) (node (node (lf 846771849111306380) (lf 1103486372377247766) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15034163400) (lf 792714905257377812) (lf 15034163400) (lf 15034163400)) (lf 3260715) (lf 125355869110316)))) (node (node (node (node (lf 1597603) (lf 102266795671606) (lf 1597603) (lf 1597603)) (node (lf 3959840803) (lf 134701315325990) (lf 3959840803) (lf 3959840803)) (node (lf 990912328639266970) (lf 6493974572352735019030) (lf 990912328639266970) (lf 990912328639266970)) (lf 3440955)) (node (node (lf 237589) (lf 139650460008506) (lf 237589) (lf 237589)) (node (lf 35738356244535) (lf 7010483398720960593928) (lf 35738356244535) (lf 35738356244535)) (node (lf 134155788370084) (lf 936849888300892192) (lf 134155788370084) (lf 134155788370084)) (lf 3473785)) (node (node (lf 121506572181645) (lf 1026930672914841672) (lf 121506572181645) (lf 121506572181645)) (node (lf 56630687899719) (lf 7305577262904345001996) (lf 56630687899719) (lf 56630687899719)) (node (lf 811059) (lf 891809490222497840) (lf 811059) (lf 811059)) (lf 14630469643)) (node (node (lf 15436406946) (lf 1117018059967332438) (lf 15436406946) (lf 15436406946)) (node (lf 7449747535) (lf 8781650055176219508748) (lf 7449747535) (lf 7449747535)) (lf 140204243271870) (lf 1026906483659030556))) (node (node (node (lf 13221798021) (lf 900819986804178998) (lf 13221798021) (lf 13221798021)) (node (lf 11437512784544503578646) (lf 134703328591940) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825498701915) (lf 855785094336987158) (lf 69825498701915) (lf 69825498701915)) (lf 3211591)) (node (node (lf 2214780937) (lf 109964048269376) (lf 2214780937) (lf 2214780937)) (node (lf 1144019871287689398) (lf 7674593206973476683784) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1108016365720846502) (lf 7969741127546529169444) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3506559)) (node (node (lf 1827007) (lf 15033172044) (lf 1827007) (lf 1827007)) (node (lf 48933703852103) (lf 828747003226963980) (lf 48933703852103) (lf 48933703852103)) (node (lf 2023543) (lf 1071975470918910040) (lf 2023543) (lf 2023543)) (lf 8412490002516081475612)) (node (node (lf 1333122667527847944) (lf 9372063005305799114848) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 5839151171) (lf 7969687075554907602964) (lf 5839151171) (lf 5839151171)) (lf 3326221) (lf 7379517379178834346028))) (node (node (node (lf 352267) (lf 8412697182392592056374) (lf 352267) (lf 352267)) (node (lf 9076653869361651925142) (lf 7453115184498247565320) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025212121) (lf 6125039693076896153626) (lf 123710025212121) (lf 123710025212121)) (lf 3391835)) (node (node (lf 10404369013426299748362) (lf 139650862661696) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 869299194305118384) (lf 999900281473581064) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040878283) (lf 972867686445547556) (lf 16040878283) (lf 16040878283)) (lf 981879282806915079)) (node (node (lf 3422904355) (lf 1144040757645852748) (lf 3422904355) (lf 3422904355)) (node (lf 99135754527527676485877828) (lf 7969714092754625363980) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16577781943) (lf 8043618171436002656284)) (node (node (lf 11068532857727317475340) (lf 134699302060040) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 53332287348809) (lf 7305649324896429572116) (lf 53332287348809) (lf 53332287348809)) (lf 3375389) (lf 109962706092076))) (node (node (node (lf 2214731785) (lf 9150449853951027707962) (lf 2214731785) (lf 2214731785)) (node (lf 105016045559979) (lf 6124994647185017716744) (lf 105016045559979) (lf 105016045559979)) (node (lf 15504023779) (lf 855768598575562778) (lf 15504023779) (lf 15504023779)) (lf 3539301)) (node (node (lf 51129505521685) (lf 13422395464) (lf 51129505521685) (lf 51129505521685)) (node (lf 14161633475) (lf 7674755336560062316552) (lf 14161633475) (lf 14161633475)) (node (lf 1958119) (lf 7305766428382346068006) (lf 1958119) (lf 1958119)) (lf 102259682131979)) (node (node (lf 827429) (lf 139653010145376) (lf 827429) (lf 827429)) (node (lf 1663051) (lf 7453277316283856453644) (lf 1663051) (lf 1663051)) (lf 1007709) (lf 10469605404)) (node (node (lf 7449485359) (lf 134700510019610) (lf 7449485359) (lf 7449485359)) (node (lf 136354476007624) (lf 936849887495585812) (lf 136354476007624) (lf 136354476007624)) (lf 3440941) (lf 981879282807259180)))) (node (node (node (node (lf 4630585349) (lf 8486340043499488362550) (lf 4630585349) (lf 4630585349)) (node (lf 12282388627) (lf 134703329247300) (lf 12282388627) (lf 12282388627)) (node (lf 6241869901) (lf 720658410730946582) (lf 6241869901) (lf 6241869901)) (lf 3326271)) (node (node (lf 10470203538) (lf 1144016568389910586) (lf 10470203538) (lf 10470203538)) (node (lf 11732417495893935570990) (lf 720650714149552136) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 61029942616135) (lf 7674737335355692335136) (lf 61029942616135) (lf 61029942616135)) (lf 3219847)) (node (node (lf 8117414157133615939724) (lf 8265123239698251857992) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 98531217821735768226848774) (lf 8191020978444014092300) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2007267) (lf 972881985465417790) (lf 2007267) (lf 2007267)) (lf 17046683659)) (node (node (lf 3288653861) (lf 1144050653250650198) (lf 3288653861) (lf 3288653861)) (node (lf 6375989319) (lf 6051207677487115059220) (lf 6375989319) (lf 6375989319)) (lf 3195139) (lf 8412697168098940895260))) (node (node (node (lf 581639) (lf 1026920777310109750) (lf 581639) (lf 581639)) (node (lf 101717107957927) (lf 972888578441543754) (lf 101717107957927) (lf 101717107957927)) (node (lf 140202833862875) (lf 7969849206241004863510) (lf 140202833862875) (lf 140202833862875)) (lf 3342663)) (node (node (lf 5972959253) (lf 8486403099391829803072) (lf 5972959253) (lf 5972959253)) (node (lf 175926223028256) (lf 8781397851398063046664) (lf 175926223028256) (lf 175926223028256)) (node (lf 9076870067985174806694) (lf 7969786163542802956324) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 900805692213133323)) (node (node (lf 6509830173) (lf 17046683724) (lf 6509830173) (lf 6509830173)) (node (lf 48933166964745) (lf 7453178237092054122508) (lf 48933166964745) (lf 48933166964745)) (node (lf 8121147447) (lf 891820485338775620) (lf 8121147447) (lf 8121147447)) (lf 7084369465202851627036)) (node (node (lf 10994466657705893576714) (lf 1103458883646619656) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 119860928987282) (lf 828750302298767380) (lf 119860928987282) (lf 119860928987282)) (lf 3293455) (lf 8264961094718503436332))) (node (node (node (lf 80999653353768227677749252) (lf 8412724203990356328502) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 136902151184567) (lf 5682263782215928414216) (lf 136902151184567) (lf 136902151184567)) (node (lf 123710025113761) (lf 7305631313796454940698) (lf 123710025113761) (lf 123710025113761)) (lf 3318163)) (node (node (lf 102814874558611) (lf 8265123235300205346880) (lf 102814874558611) (lf 102814874558611)) (node (lf 1597507) (lf 7969849198544423469064) (lf 1597507) (lf 1597507)) (node (lf 15973761194) (lf 7305703377987562766374) (lf 15973761194) (lf 15973761194)) (lf 1026915279751708683)) (node (node (lf 15235063971) (lf 15301640278) (lf 15235063971) (lf 15235063971)) (node (lf 119311039013063) (lf 6494001588452941152268) (lf 119311039013063) (lf 119311039013063)) (lf 206716307161192) (lf 7379562406379015110684)) (node (node (lf 97318390292621) (lf 1103472078591655956) (lf 97318390292621) (lf 97318390292621)) (node (lf 5973401673) (lf 738671709728833556) (lf 5973401673) (lf 5973401673)) (lf 3522845) (lf 8486403088396713525292))) (node (node (node (lf 1543675923) (lf 8043681238323460374586) (lf 1543675923) (lf 1543675923)) (node (lf 855787295844221082) (lf 7305586267904576503816) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1892579) (lf 7231862355198526914592) (lf 1892579) (lf 1892579)) (lf 3309929)) (node (node (lf 10478164982626875817996) (lf 1026930672914759752) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 11953832472922519257092) (lf 999873891047030792) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16040730801) (lf 936839988938145830) (lf 16040730801) (lf 16040730801)) (lf 1026922976333217803)) (node (node (lf 94569074278532) (lf 136354877866086) (lf 94569074278532) (lf 94569074278532)) (node (lf 14631395522) (lf 7453340366678639755276) (lf 14631395522) (lf 14631395522)) (lf 2007229) (lf 1026906483658948636)) (node (node (lf 4228243495) (lf 101165808181280) (lf 4228243495) (lf 4228243495)) (node (lf 104576584825608357357961242) (lf 7453367392674450538516) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3375413) (lf 1144008871808516140))))) (node (node (node (node (node (lf 286739) (lf 8412724198492798189612) (lf 286739) (lf 286739)) (node (lf 11215908654132681342992) (lf 1103486373316771876) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 121510733439179) (lf 7969903248337021779988) (lf 121510733439179) (lf 121510733439179)) (lf 3522869)) (node (node (lf 12013707411) (lf 1144016568389828666) (lf 12013707411) (lf 12013707411)) (node (lf 12685107373) (lf 7305604282303086018568) (lf 12685107373) (lf 12685107373)) (node (lf 59930430971973) (lf 828753601639006240) (lf 59930430971973) (lf 59930430971973)) (lf 3359091)) (node (node (lf 86322065875085) (lf 123158724870216) (lf 86322065875085) (lf 86322065875085)) (node (lf 125357748953282) (lf 6051198665889813790732) (lf 125357748953282) (lf 125357748953282)) (node (lf 1704112) (lf 972870984980430890) (lf 1704112) (lf 1704112)) (lf 981890277923356683)) (node (node (lf 125355869642884) (lf 1117012562409111638) (lf 125355869642884) (lf 125355869642884)) (node (lf 59928820162629) (lf 891789699013197836) (lf 59928820162629) (lf 59928820162629)) (lf 14093884496544902529118) (lf 123155772080156))) (node (node (node (lf 11074084997) (lf 864791189785149494) (lf 11074084997) (lf 11074084997)) (node (lf 20669939732) (lf 16443179112) (lf 20669939732) (lf 20669939732)) (node (lf 15101305051) (lf 738672809240461334) (lf 15101305051) (lf 15101305051)) (lf 3473729)) (node (node (lf 5838921751) (lf 8412724206189379584058) (lf 5838921751) (lf 5838921751)) (node (lf 12953575607) (lf 7969732104954111623176) (lf 12953575607) (lf 12953575607)) (node (lf 108203214782563847118798886) (lf 8191327234213792120864) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473789)) (node (node (lf 1564833) (lf 8486529204579442917448) (lf 1564833) (lf 1564833)) (node (lf 15436677319) (lf 7231799293808627335180) (lf 15436677319) (lf 15436677319)) (node (lf 2023603) (lf 936857586492899398) (lf 2023603) (lf 2023603)) (lf 1144034160575987723)) (node (node (lf 7046750217) (lf 9150612001129799385178) (lf 7046750217) (lf 7046750217)) (node (lf 53331750395921) (lf 675621314945531924) (lf 53331750395921) (lf 53331750395921)) (lf 3547567) (lf 9150593952646429409308))) (node (node (node (lf 13422895236) (lf 126456051843126) (lf 13422895236) (lf 13422895236)) (node (lf 135802102669479) (lf 5460866824533992112136) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843297) (lf 891795196571336726) (lf 1843297) (lf 1843297)) (lf 3490125)) (node (node (lf 1261056276323024904) (lf 1026926274868248640) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 106115691389105) (lf 8191147077034557440008) (lf 106115691389105) (lf 106115691389105)) (node (lf 8121032807) (lf 7969876235535350530084) (lf 8121032807) (lf 8121032807)) (lf 1026906483658555403)) (node (node (lf 123708011454621) (lf 139646433149004) (lf 123708011454621) (lf 123708011454621)) (node (lf 57730333745221) (lf 6125039685380314759180) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986798647) (lf 936857581124190278) (lf 7986798647) (lf 7986798647)) (lf 9150404801462079504412)) (node (node (lf 1417261) (lf 1103475376321282056) (lf 1417261) (lf 1417261)) (node (lf 52232641372183) (lf 7969714097152671875092) (lf 52232641372183) (lf 52232641372183)) (lf 3375385) (lf 8412553061706957799468))) (node (node (node (lf 10470137988) (lf 9372062982216054931510) (lf 10470137988) (lf 10470137988)) (node (lf 16644571321) (lf 828743704423596040) (lf 16644571321) (lf 16644571321)) (node (lf 1013431976714764496) (lf 828753601236353050) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3514795)) (node (node (lf 120409073868947) (lf 8486511185782886891584) (lf 120409073868947) (lf 120409073868947)) (node (lf 13356277955) (lf 7969876220142187741192) (lf 13356277955) (lf 13356277955)) (node (lf 7315497005) (lf 882806693175001126) (lf 7315497005) (lf 7315497005)) (lf 100061329932299)) (node (node (lf 15235113123) (lf 125358956118106) (lf 15235113123) (lf 15235113123)) (node (lf 119310502109321) (lf 747674510937079820) (lf 119310502109321) (lf 119310502109321)) (lf 136905708437688) (lf 900805692481929244)) (node (node (lf 97318390243469) (lf 1103472078725873686) (lf 97318390243469) (lf 97318390243469)) (node (lf 8120901705) (lf 747678908983590932) (lf 8120901705) (lf 8120901705)) (lf 3457321) (lf 11543429164)))) (node (node (node (node (lf 1597573) (lf 9371981911925203976236) (lf 1597573) (lf 1597573)) (node (lf 450611) (lf 90168208719908) (lf 450611) (lf 450611)) (node (lf 120410684874907) (lf 972858890352525332) (lf 120410684874907) (lf 120410684874907)) (lf 3522871)) (node (node (lf 12013756563) (lf 125356808634426) (lf 12013756563) (lf 12013756563)) (node (lf 12684992669) (lf 6125039683181291503624) (lf 12684992669) (lf 12684992669)) (node (lf 13134550210374361710628) (lf 7969786161343779700768) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3408249)) (node (node (lf 121506840682645) (lf 139651399532616) (lf 121506840682645) (lf 121506840682645)) (node (lf 125357547602052) (lf 828743704692031500) (lf 125357547602052) (lf 125357547602052)) (node (lf 1007715) (lf 101166881767472) (lf 1007715) (lf 1007715)) (lf 123151745384459)) (node (node (lf 88859811120685952352403462) (lf 1117015860944044118) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465227) (lf 909804097522712588) (lf 5436465227) (lf 5436465227)) (lf 140204310257855) (lf 139648446742556))) (node (node (node (lf 13221601413) (lf 9150449851752004452406) (lf 13221601413) (lf 13221601413)) (node (lf 34638307581975) (lf 1103496271069052996) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826911) (lf 7969741119849947774998) (lf 1826911) (lf 1826911)) (lf 3457347)) (node (node (lf 2214780949) (lf 9371981919621785370682) (lf 2214780949) (lf 2214780949)) (node (lf 140200551866551) (lf 828753600028393480) (lf 140200551866551) (lf 140200551866551)) (node (lf 135805726941351) (lf 828753601907441700) (lf 135805726941351) (lf 135805726941351)) (lf 3383707)) (node (node (lf 1826971) (lf 9371981927318366765128) (lf 1826971) (lf 1826971)) (node (lf 48933166964805) (lf 8781325796003048243212) (lf 48933166964805) (lf 48933166964805)) (node (lf 1108019663920054450) (lf 972891881070067792) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 94568469331996)) (node (node (lf 7046832137) (lf 8486529217773582450784) (lf 7046832137) (lf 7046832137)) (node (lf 15034097864) (lf 7010456383720266088468) (lf 15034097864) (lf 15034097864)) (lf 3244301) (lf 9150620974244193681436))) (node (node (node (lf 13422895236) (lf 1035927976699150390) (lf 13422895236) (lf 13422895236)) (node (lf 105015642742935) (lf 6493884492663606050824) (lf 105015642742935) (lf 105015642742935)) (node (lf 12986944728738600517664) (lf 972859989864153110) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3424599)) (node (node (lf 10404224881745549475850) (lf 125357211287616) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 106115557171361) (lf 891813890416492552) (lf 106115557171361) (lf 106115557171361)) (node (lf 7047258185) (lf 891802893152731172) (lf 7047258185) (lf 7047258185)) (lf 900814488306286603)) (node (node (lf 2886000675) (lf 1026943867054456908) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852041) (lf 7305631306099873546252) (lf 48933703852041) (lf 48933703852041)) (node (lf 16712130743) (lf 8781650087062056714310) (lf 16712130743) (lf 16712130743)) (lf 837755297698627612)) (node (node (lf 59926403915789) (lf 1103489669972656136) (lf 59926403915789) (lf 59926403915789)) (node (lf 103367511405016791359471638) (lf 828752501322055700) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3195163) (lf 8043645201829859950636))) (node (node (node (lf 9961593105863934033926) (lf 8043645209526441345082) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 11585104751532957909018) (lf 666607518621007880) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1013430876934635680) (lf 7453277323980437848090) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3424613)) (node (node (lf 18143888236557) (lf 9150620994035402981440) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624729795) (lf 7969885227341442498568) (lf 13624729795) (lf 13624729795)) (node (lf 1648378493358686254) (lf 972878685722574886) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 1144014369366392843)) (node (node (lf 368677) (lf 125359358771296) (lf 368677) (lf 368677)) (node (lf 972888033719779464) (lf 7453250294686092181516) (lf 972888033719779464) (lf 972888033719779464)) (lf 1007707) (lf 8412616103305648078876)) (node (node (lf 846773498580074636) (lf 134700241584150) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16644833497) (lf 855785094202769428) (lf 16644833497) (lf 16644833497)) (lf 3309867) (lf 126455380754476)))) (node (node (node (node (lf 106663500726404) (lf 837769592020877366) (lf 106663500726404) (lf 106663500726404)) (node (lf 3959840787) (lf 1103500667773452336) (lf 3959840787) (lf 3959840787)) (node (lf 999919527894007962) (lf 828750302432985110) (lf 999919527894007962) (lf 999919527894007962)) (lf 3522875)) (node (node (lf 172037) (lf 981886979388653626) (lf 172037) (lf 172037)) (node (lf 69823350956091) (lf 7305631303900850290696) (lf 69823350956091) (lf 69823350956091)) (node (lf 1099004218327990436) (lf 972878685319921696) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3506553)) (node (node (lf 6936696433977169445004) (lf 1035937872303800392) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 56630687883331) (lf 7453151215494289850380) (lf 56630687883331) (lf 56630687883331)) (node (lf 679987) (lf 8191327243009885143088) (lf 679987) (lf 679987)) (lf 15301640203)) (node (node (lf 126456052375714) (lf 1144039658134208598) (lf 126456052375714) (lf 126456052375714)) (node (lf 5302214727) (lf 1071933684510949388) (lf 5302214727) (lf 5302214727)) (lf 140204243140798) (lf 1035913683047989276))) (node (node (node (lf 73735) (lf 9371846809433940754486) (lf 73735) (lf 73735)) (node (lf 11437512780695877238806) (lf 1103496271203270726) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825498701911) (lf 936849887629803542) (lf 69825498701911) (lf 69825498701911)) (lf 3227975)) (node (node (lf 5972959255) (lf 900825484362317888) (lf 5972959255) (lf 5972959255)) (node (lf 1581121) (lf 7969741112153366380552) (lf 1581121) (lf 1581121)) (node (lf 1071983720075411622) (lf 8191102056431446442020) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3539327)) (node (node (lf 999903581619568790) (lf 15301640268) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 57729796874311) (lf 7010456379322219577356) (lf 57729796874311) (lf 57729796874311)) (node (lf 8523817079) (lf 891817186803892286) (lf 8523817079) (lf 8523817079)) (lf 9150359765465805717532)) (node (node (lf 1333122667527831560) (lf 9150621013826612281444) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 5839151123) (lf 6051252713483388846100) (lf 5839151123) (lf 5839151123)) (lf 3211535) (lf 819749695282135084))) (node (node (node (lf 614411) (lf 8486484158687564480566) (lf 614411) (lf 614411)) (node (lf 9076626847213796245654) (lf 7674476113383164837896) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025212113) (lf 828750302701420570) (lf 123710025212113) (lf 123710025212113)) (lf 3440987)) (node (node (lf 10537361555) (lf 1008911876090413120) (lf 10537361555) (lf 10537361555)) (node (lf 869299194305118368) (lf 101164197412872) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040681643) (lf 999889284209819684) (lf 16040681643) (lf 16040681643)) (lf 981879282806915083)) (node (node (lf 11208532131) (lf 1144050653250650188) (lf 11208532131) (lf 11208532131)) (node (lf 114912455614661) (lf 6125057699778824273932) (lf 114912455614661) (lf 114912455614661)) (lf 1144050661371723958) (lf 8264979100320919928860)) (node (node (lf 11068532859376786243596) (lf 74775045931016) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 66526963769431) (lf 7674584206371291693076) (lf 66526963769431) (lf 66526963769431)) (lf 3391773) (lf 900814489246040108))) (node (node (node (lf 3288604689) (lf 900822185156345914) (lf 3288604689) (lf 3288604689)) (node (lf 105015911276715) (lf 6493929528659879837704) (lf 105015911276715) (lf 105015911276715)) (node (lf 1876195) (lf 972862188887408666) (lf 1876195) (lf 1876195)) (lf 3359079)) (node (node (lf 51129505521677) (lf 109956934762568) (lf 51129505521677) (lf 51129505521677)) (node (lf 15235375299) (lf 7969930263337716285448) (lf 15235375299) (lf 15235375299)) (node (lf 2089199) (lf 855775195645329446) (lf 2089199) (lf 2089199)) (lf 12482723851)) (node (node (lf 6778363941) (lf 126459138850916) (lf 6778363941) (lf 6778363941)) (node (lf 99739700883462732043010058) (lf 792710507210866700) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 893021) (lf 85767678951452)) (node (node (lf 3154468903) (lf 1103472079396962336) (lf 3154468903) (lf 3154468903)) (node (lf 1794139) (lf 972878684514615316) (lf 1794139) (lf 1794139)) (lf 3457325) (lf 1008900880974135340)))) (node (node (node (node (lf 4630618117) (lf 9150422830154240180278) (lf 4630618117) (lf 4630618117)) (node (lf 12550824099) (lf 134703463465030) (lf 12550824099) (lf 12550824099)) (node (lf 6241869853) (lf 828752501456273430) (lf 6241869853) (lf 6241869853)) (lf 3350935)) (node (node (lf 10000416900) (lf 8265123232001670463546) (lf 10000416900) (lf 10000416900)) (node (lf 11732696719070832541742) (lf 6125057697579801018376) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 61029942616103) (lf 891800694129475616) (lf 61029942616103) (lf 61029942616103)) (lf 3375485)) (node (node (lf 8117414155484147122316) (lf 9150566955237920948296) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 127007083520195) (lf 666609717644263436) (lf 127007083520195) (lf 127007083520195)) (node (lf 2007251) (lf 999903583229689918) (lf 2007251) (lf 2007251)) (lf 119852807929867)) (node (node (lf 2617548809) (lf 8412724223781565628506) (lf 2617548809) (lf 2617548809)) (node (lf 7449731143) (lf 6124994653782087483412) (lf 7449731143) (lf 7449731143)) (lf 3227907) (lf 8486484144393913319452))) (node (node (node (lf 1122313) (lf 12214517814) (lf 1122313) (lf 1122313)) (node (lf 101717107957911) (lf 999917872787210328) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101321435) (lf 7453367393773962166294) (lf 15101321435) (lf 15101321435)) (lf 3490121)) (node (node (lf 5972860937) (lf 9371846814931498893376) (lf 5972860937) (lf 5972860937)) (node (lf 1441187619047604256) (lf 828759097586614280) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 66527500755045) (lf 792723701350400036) (lf 66527500755045) (lf 66527500755045)) (lf 85767007469579)) (node (node (lf 53330676293661) (lf 119852807929932) (lf 53330676293661) (lf 53330676293661)) (node (lf 57729259986953) (lf 7969687071156861091852) (lf 57729259986953) (lf 57729259986953)) (node (lf 8523800679) (lf 7969930296323065118788) (lf 8523800679) (lf 8523800679)) (lf 100066027552796)) (node (node (lf 11611234467) (lf 1103466580228128776) (lf 11611234467) (lf 11611234467)) (node (lf 52232775721031) (lf 7010483405318030360596) (lf 52232775721031) (lf 52232775721031)) (lf 3326223) (lf 8412535047308448284716))) (node (node (node (lf 81000833945388945089052676) (lf 8486511180285328752694) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12886417590) (lf 5903624711100845686792) (lf 12886417590) (lf 12886417590)) (node (lf 123709890961617) (lf 7453205266386399789082) (lf 123709890961617) (lf 123709890961617)) (lf 3375457)) (node (node (lf 120407060603027) (lf 8412697187890150195264) (lf 120407060603027) (lf 120407060603027)) (node (lf 4765294659) (lf 855758702970912776) (lf 4765294659) (lf 4765294659)) (node (lf 15973564586) (lf 7969786164642314584102) (lf 15973564586) (lf 15973564586)) (lf 1144008871808172043)) (node (node (lf 11476983971) (lf 15435874390) (lf 11476983971) (lf 11476983971)) (node (lf 114912455614601) (lf 828753600296828940) (lf 114912455614601) (lf 114912455614601)) (lf 206716307161176) (lf 105563585773596)) (node (node (lf 103915460059301) (lf 738671711003901972) (lf 103915460059301) (lf 103915460059301)) (node (lf 8120901719) (lf 8781388850795878055956) (lf 8120901719) (lf 8120901719)) (lf 3227943) (lf 9371846803936382615596))) (node (node (node (lf 1812111379) (lf 8265042167208377647162) (lf 1812111379) (lf 1812111379)) (node (lf 855787295844155546) (lf 7674521149379438624776) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15504007331) (lf 7305649331493499338784) (lf 15504007331) (lf 15504007331)) (lf 3285391)) (node (node (lf 10478164980977407000588) (lf 1035937872303718472) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 97926681079912863791333380) (lf 1071931485487693832) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1949904) (lf 8191327237512327004198) (lf 1949904) (lf 1949904)) (lf 1144016568389681163)) (node (node (lf 125355869642914) (lf 139653412798566) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535388921925) (lf 8191210129628363997196) (lf 44535388921925) (lf 44535388921925)) (lf 1810621) (lf 1116978477548535836)) (node (node (lf 7449468967) (lf 134700912672800) (lf 7449468967) (lf 7449468967)) (node (lf 104576584825608357357895706) (lf 7674728321559367811092) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3391797) (lf 8265123224305089069100))))))
set_option maxRecDepth 524288 in
private def p23608 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17a72bcb8309422e3a6e8c2250bfe188c15d430b802a0c2a6cbc5310b01362e1e380a89acb0b9c19446af884a1a92355c02300cd1aa61d685068d4f0b9c18646a58af218ac15e46a385da0bac297469d805a019a34dc6090bf91a4e018809e8bc3167c6d88dfe84b300b4034425184a2149c12c41ff83fe17820ddc055037517060fe85c08d1715b46b246898a62362a343c0311b2d1a16018817c8d0715b46e84639869e18e2340c031014515ae298856a87ff15bc1ff43fb8ade0fea067c053019d01860288060837b01540de40d180a6034206ac05301a90c6e01e831a80bb014402e4319807a0c6218ec03d0639034e02980d2831f00ec0c740a9807202a21bbc05706ed017e028805e86f3015c1bc45878ada161a136c57104d910062b7840087fb15bc1fe42738ae209ca138c57104e109be2b8826e8b1315b42c4458d8ada163233cc6930d1119be34986788c9f1a4c327460d8d2618322e5c6930b95199e349866e8c831a8c34345f38d4617ca2ebc6a30bad002634580088c5b1a6c320462b8c5a18aa30bc62d0c2d181e31686068bf318b42fc45e98c5a17a22eec62d0bb9199633386648cb3199c32c46478cce191a31fc6670c7d176e33385da85cb1a14172467b8d0a19ea338c6850ce1146635785188cef1abc33b461f8c3e1a0a32ec65d0d0119f632e867c8b3b1a742ce46318d3a18c22bcc6ab0af11a8635485788d0f1a842bc462f8d4e15e22cfc6a50af11466343851885cb18bc17240098b3e00222cec59d001138a62b78e288b1715b42c544958a66125224cc5330931125e29984968acf14c42b345698a6215a272ac54d0ac9394e17783209b0f00a46c34e518902005a727c6030bef1a142fb4119851607a208bc1190afe045a726c465029117b627b85988ba317b42e8461b8cba186a725c5250b2d3926009830e8b77009c024406f8b7601ba723c2d304bd391601380449c87008c022474b801a011239dc73b05321d2a027c029009d39062e786348c8718d434e86428b83014c040822f0b8116f603785bd0cba1a0427945bf8b7e01ba71fc585053d38f617383089c7700c404c467f84120b6230cc67f0c311916004806f0c8a16722f7c65d0bdd18ce34586329c7305640f5463d8c3e18f271bce0b1c6b37846ff4e33805a0784718c15902f916de2db806e9c5f0b4c1334e2d84820b62715c55904cd06ee13581ba9c53106c1d9843107f9389e21889b09c4b01540dd41b19c1606c42f386949c4708141604e21852e0aea70fc6b10c271a8c30945ed8cfe17b270ece0b1c3708446f1464b841205f22dac64b0c3e16d270cc2e70641385e2f7865d0b6501960f380649c2b1a443124e138aba38462bc868f0d461a822f3c6850bcd383e04180ac9c1b369c2274e0b8a6e1572704c6b10cab1a8c32a4e078a7a157411981a50575381627485008d231a4c3484e038b7a01ba700c3ad08dd194632886670d69374e10882268c230aec6e986108b17150421b858a9bff08441124dfd897e35b2356c6af0d5a37922f0c03b0b76178403784eb031d17ae0de806f0c8a17aa2efc68b0bbd170601c806f0b8202a26fdc6af0c2137e61128df79bc215722d6c69d0b5935c628c85791ae21a1a032c02d00c937d60118025023d16e62dc806e8c6f1a2c31b45fb804a01122e0c5c10d1616e22d0c06f0b7a081e10385a10bf537ce33f85d08b9f1a742e746458d3a16da0c3c5d10cfe19120bfc17f001a061a6f8c157032537be6b1855a9bdb003c00a817c9af700a46bd4deb8b1216a635685a90d3f1a7c2bc4d658a6e3592307c4f90b29169e2d3860e9b8b37143084de982c2058c2974de7884604f42274de58a6e37226dbcdb70c21378e1138de18d1e17fe35185fe9bbf370422645a38d22168c31282ba9bbb080c15d4ddb8a9e14c412e85669bb3151418a83ca9baf0e8c2814dd58a9e14c412e85689ba716a43104dd18a86162a6e7c1410579373631086098d5e18226e5c13f057937262b6858a8c03180415e85a30c49371e3568dc58d5e17f26e1c2271b1f15e46c786009b830e8c27f4dbf841e36f60c682328d131a2428c4dbb8a9616522e6c605019216962d285cc8ca71abc3294db98ca636de357868c8acb14c42b24c45814e31126dac5a30c1a08d2326c6af0c9936ce2ec8db18d2618026d7c54907b236b605383cc9b570a342c04da9889a369e34886930cc5124e29984929b4b150c14c82329b47002c00983089b43056c0ac82809b3f05640ef81c49b3b0a9413e4d9b85de0df26cccd9915ee0cdc5774d998c722be419d8aec9b2f026400881829b2b0a1c1404d938516160231cc34d066a2bc22e1c6390cfe170a6c8c5790cde363e34986a482bb056c0ae852e9b1b152c2224d8b8aca15341944d8981120ef26c3c367008d15ae1f4856a9b0b14c42b54d8388ae16026c0c2e906f935fe1ab8d7d85ce0c8a6bdc365008d35e61af83209aef15e415d86a10d46188a6bac28f0b0135ce1fd85790ca635c6357869e9adf057c0e24d6d8aba12346b5c68f0cdb1a8c3364d6983a6359e2bc85f70d0a1a9a6b2c55d0b12358e3468d618d5e1ab26afc53b07be157a6aec5290a4a064c25c4d5b8a7a157a6acc50d0449355e2b88213052a09b21eac15f03350e9620d856f08620ecc1fd435587aa0e941aa4d55831a06c21aac31506a9) (q (ReplayFast.packedGroup 6 0x16c431a863105f93ade1a08389003e01cc1ec82fd1d6e0ea27d6c3d907be25ca7d5c00f0641122e271848a9e9f14e42388f4f0ab935c61078d709f53138c6b64fa78b0e358c2af4fa58b4615827d1c1db04153e8622f8580892f05f424b4f9f8a620faa59fc0f301da2cfa7cec5250a5a096a7cdc34b14593176215858098030cdc62e41539802054c5344f998c0e08aa7cbca6717e60ce45fa4f958a76157a6f1cde30ab9352e19d834715c134f619d8a6e9a77352c69d83531a79352e1a4834b1a9528e67c98a39069228b27c9c333067e0cf46a14f91816a313a7c7c33d067e0ce46a846ad8d5a382a57acaf1065e2ba252bcaf5070a295a7c6c0e1043209f26a3c50d044d35166a2834f06a2352a6a2cd4506a6351a0a9c351180505460a981510a3131761988ae4969f11d424a4ac995922aea25dc5ff045512de25d8523096d2cee59d8c5d01e22d3a59dc0f301da2cea7c5c5370b0d3e2614b8de49f0f1a3c70dc5ff04492a160ba8dfe94bb386c2b04a4b9492297c52380ef14b929265248a4b01e22a12524c0f301da29227c2c6011ba5311e62380b5193d3dae1448f6a965713945954f838516082416d4f81851a32ca7bfc54f0ac937461078dd09efb06740cf8ac49ef73c741124f7998462a9c05a8c809eef068c05f8bcc9eeb29dc0598a649ee730bc05a8c8a9aa72b4c05b8a789a9f02bc53c4d4d9a9a02d405d8ba29a9b2ef40588c169a0b02bc5354c99816a326267ccd4d1a0633e424e8d049a9b354c6a6849f1a9d354e25084a31aa53bc6778865e9ee30a643418f6f85763db631586b6959306745644f6b8852038408d4aa1834a2a827b4ca8f034a2a42642c1a7035e32127b3c28505b132ce214858097db2fb453281a717c12a9665981a715493d960d1819f19753d8e0cf8af89ec311d425c4f5f88120df27aec0451eb700340c94e3f89ae13642594c91843217be143827c8b630b7c19783188047008c02441f19922068c64641bb88fa12ca067c5530b29000e6f48192800309ac0e58003019e000400381f08007174c6f985ef0b6206ec001805c9c2f080471f41f183e2385a7acc0391c053d5e17b852e9eab00cc18745f1837a17c430f84ee9ea70504757ceaf0ac13bd61428ef49ea302543c44f4f8d1e19b42454f4d8a9615927a5c2850b013d2627c85510b253d1e29c855a9e8b0ca41b74f43804a012a7a0c51504513cfe215846a9e7b14dc2ad4e699cd2046a79dcd9f1cb93ce623a84929dc3125424980351dc13cde20d843507f53cd61818305002d39260058e489e6713940b8820503ad3cc614c82bc9e5f00bc0364f2d8c9a0f32620c2930c1f15443074b2b82e21242593cc4116560dfc5934c4187060e146204f2b8a96159a794c54d0acd3c0e781844e9e4f13a42c44f2589ea14025d6cbbd175a03bc5874f23827203ea790c2270c0e1a642af4f1f891a3c7633886029e37083c04a82269e33083c1134f11976e03bc5834db58bfe37fa5cccb99160203bc5cd4bbf846a2ebe78a855c96972ebc7888bbf01e22d2a62ccdb50d652ebe5d78c589e2f08d478ac5a70d31370e1088dc28cf319e43594f138afe0b6a5d7cbaf01e62cda788c0ed01de2c425aac0f116a9144e0af81948797142c28983ca839f17fc32081cf045505960b281670a5d3c3e1d283d708621954330844e9e1b055c0ca4f0b80d20a3c0334f09835e33ca783c53f0b113c165fa834517e138960ec8d6b82b20712356c6ad0d190ff66b5855c87f30e0c1bf8b12847338241fe42318462143411c437787f20dda70bc1cb00ba385c7124f038cca1a82780c07d01022c0a77fc035002d3bf62aa852e9df70e7c24e831a9df30a4c0dc827a9def36c43124ef58542086413d4ef39ac63722778cd610b0d3bbe238848c8cef19dc3354eed886e162c775c44f1dd3199435a40a38a9e159a04ec0a300160272773c2930b153b9617783229dc714c46ba43118ada18ba183c307001e0c42770c2e906113b7e2b2852309293b76107860704493b6e09c84689db310d476bc41b089d3b5614b82709da714cc2c04ed182d20892767c43707ae113a766c20f053208d2175c529092a124c01a82eb06113b2e76086151b62374a764c1c11b293b1e14485809d8b11dc26d4ec38a421602760c05300aa3a5a75fc14705ad3af621480e108250ffe21a83fe9d77145c1394eb98a6e157a75bc6310c913ad60a0845288f311ec23c80169d27108c7494eb3850e1602758c4f70b253abe70a82bc9d5b0a4c15e4eab83821372754c5790a12157a753c47709293a962b8869f042237ec1394ea39c22156a750c1c104f53a7e1528e989d3b08242814e9b85263a6627b85949d2f08441394e959c22157a2c7c58f04f93a4e02980511d2304fc07e4e8f9c52195c746c6910abd3a2e005817c9d130b9c1ac83209d0f00bc0334e8584d60a7a741c03103053a0629981829cff11f426d4e7d8856048273dc49d09dd0186039801f0712018273cc02b013d39de01780689ceb0da40264e5189063942179c2f305e214ba739c6a3061139c616885809cdf0b2c1054e4f9c9e074a736c011013139ae16685809cd300ac0344e6780160112732c4770925398e27b84de9cc300ac03341e7805a079c0344e5f806a0c22186c6a30619397623b84e0821b043408785809cb708441364e598712) (ReplayFast.packedGroup 6 0x3fda882c54f207919462a086510b0d439e87381d690a315042a18850a207153481e42398a8210ec1d982390b0d421e843848c8ca319441e64e8d8b163a34359510187ae1f9a796cf2d0d193a3e1eb8e8ea1ff108449e50fd8406074a87dc5f30c4543e62108936875316d41d4509d82ee4272316c1351e9116ae31685aaa1ef108449d50f58372074a879c64d0d1943c61f68f4ca1df0f4c2b2467384be3caa31fc63f0ce53bae7758dc8a1db02c46194ef19de2113a875cfcd21d3371c81b4fe582ee3f940ea50e78bf219d2872cef7044d438e11590e18bfe1722253c18d094d437e2608eeea1bb1f2c81c8822a14f038485350db823639e408e50d98926435e01a817ca1ab0f8c1ec89029ac7157c6b185889d1f14ec74750d3811a02b2868c6231c45195e32b83a4a19f358479350cd8c82370633086b11b8141260a090490af13c0e0a08f02a1970fb46c24dc18a8210dc6e050c98a2e425a6d7c3b3086236ba863cf3509254316120827aa18714fc48b50c1885e165a85fc141058142f66d4855ea177003400a8308a17342e4210841b126542e649a841d12c93bf629984751df942de47a8421120d42767548607213a089285ac4c709a2242a859c20f0a7a08ca858c205057542be850827aa15742ac1f290ad9f5a2582855c95b12e60f6c48350a98a6e14f429c8864a14f0a2413e812702354296850827ca1470f7c1f38912a143087c1108016a13f14f429d88269d531a64754509d8a22143474a509b9dd2161a84cc2891da53dbe7b78588a12f05bc1125095864212e2849c1691bf142460ae817c9fcb3f942fa508f84320abc13e508d82de40da6f3c4371bcd195e3278656a11714242888f20a113382c70dcd6d0d1e145470d50878a1a3dea842c6991ab5420e0ba822aa1033c7477746a189ca1a82800c435200141fe210841b129541f614c858a857f025409d82be9e8336c47a046a182ee1a824c7c43b086a263a3d3d07d1346107c3d3507d8836108c3d0507b8086032283ccced03462b4283bc94f083a267a83ac5370a762622839c5390a76266a7e2c52b04f503fe10780951f8a03fa838ce53096d41be78f822aa0db41b421084230ef941b64a784250f4941ae09f8f30a0d30a646bb5067840a35da832c96f1f7a1faa831c5310432153c29750619b6240da2d1c5a30ab9417e10c8282a0bb0a646e8505b8766258282cc2051ba1415e27286409b83161c6e0844ca0ab199c31250538876262a828c05b0201413e7bd8eeea09b10dc2c34e4b81ca0ac472584129d5b04e47564dfd82ee11c429c8dfc8a33083c2a385189bbb0a4c6ee504b9e3a08aa824c62b1c45411e2a783ed0ac941161448d96a08705dc7c3cf871ab5410677b822aa07f152c2c947bb82ee1eea81ec3e90ac9405e29c9016a0770e8c2748502a07305dc81bc20f04493f2621482891f913d5e17a8f569f333e642bc503582d22d3a819c2851b2d0bde00a800f05ed40c61058500a05f0eb427f4dd78406375a76ec05b03a91a8676e85788c8f0a1410c82a104f9125e6b381d4871b016c350864707190bde17b82e9092d40b6816877508421e1a816c423084a24d2815c78d084a24ea814c8c1084a1d7a813c3d70f053b461078ed0a04b04fc352502389d240861018500a03f080c0f44f47897e3d1a7f4c1e91d231a740f542bf85323fa202cc5dd0c5604fc1438d9504f6032c1498e91057e016410181ea9b8313a46e0501d8526166280dc3bb01ce104a80cc1751ddd405e25f855ca02b0e8c2835013855e154c2cb5011886e3c0a807c36b00520dc2806c841053225b2805c219055a09ea804cd95025a09ea803cd9109193e1e1078f86a00b35142af4ee99dd21132801c13d0ec1248e1f283e71245400621b89829d1b14dc7464fff8516365a7a9c53b1ea53ff6009800f013d3fee10782289ff3099c5024ff78a2e08927fac543053216226e2cdc51cb5370e2b88dc29fe70a5c7058db71cb53fc617b8fef85d2124a7f6c16702b212527eacfd50d653fae6e385889fd3180478c4fd18ada3f426a3c6410b3e1a3c6d88d470ab917be14980cb0bdd3f9e2a684b29fcb36c41154fe38bfa08927f0c435086e25626a2c4bb0d1d18e66a28638931b10ec4c64fdf886a1ab27eec6530cbd3f6e00781829fb3146c2c04da79b4e158274bce971b8a37fa7ebc437089d3f563488e0a9fa7167c6d88f189fa319043478e0a9bdf12846f74fcf8ada19043478f3c9f27152c2cb4e1f9c3e16227c7c56d0a6e3a527a9c3d71d2900060f980009e9f0f947a94c85897e3d3a0f8cc8503e13a160fc8e849cf70e7c73d4c01867e300269dcf931a7539660398e5887ff106c1ff416182c23e3a7e6c2990d0536761428d9c9f97106c210870c9f9303847e3c4130a5a0a027e2cdb3044d3f0e2b6856f0e4d3f060bb81d49f7f1a442ae4f3f828e3cfa154c2a9019d3ef6261817109ca3bba7ddc4c302e213947dcc1b31dde19b42f24fb78022002c0c14f8f847a065a630c13908a12d5649984e70fd12cfe59f8b5518c126ee2a2853b0a8226ea6ccc55508ea12ca6a2cd451b3118e66a28af90c722bea6a2cf8f1a8906060ac81809bdf14dc6f785869f6b00841a1848905fd3ece0b781750e693ec62158d749f5f055c0cd4eb7838207a22d8ca671c8a2f3a17ec3410712007c1c882df1d6e))) (q (ReplayFast.packedGroup 6 0x9ac13f88929977151c0c691b48c23355c14a861098b7316c6628d0f033a33ca62dcc5b0356068466c4c5b99760694657448b85f6122a5e3cf6d1e612ce659c80f101da2d3259ccb3901e6316a5d8cbb116292f0e5d58b08976b2c6c5da80ef178d2ec65e180ef17612eae5d580ef17712d265a480ed166947ee197876898af03c462b51f982ea05bc3df51f783462d9a6a9d1f71aa530ce8fc80c1016a30ca8fcd1fb14ed47568fc80c123a947ee05b8ac4a3f32a9c05b8a72a3ef030405a8c389bd306640ca82471bd1302e146811c9807302c19c8c0294b702dc52d416582ca0712162c2c50b0147d623b91f389fa13725d3c0b5174d47c61ab8e18a32f1f7c02d890097432e848cb8a64a3df01540298b32a26b00540099134a3db0a3c896415f82be064a8f5c025013d47a61778328a3cf06b453148e9a3ce23a409e8764a3cf050409d87a8a3cb0e841ca844ca10f109c21e84129c37386c28590869c37386c2ae4ed788623b5a746c3d71d19478e7b68ff48cf319e46e451e188fa12d28efc37b082119fe145867ea3bb00d48b34831920220c487588b298b3150c62c86829f6b37a40cb439786fe3ed2171c39705c60c620b3c1c502ce136a5d0c0bb016a2e828edc47709b9476627b8500a3af13dc26e51d5816a308a860c2932181474e23e8eaaa3a30a346cb51cf8a8231642c551cd8a5a09f28e5cf6d1de5163e293852501c23af4144858e84df0a5413751c98a4e1494209857f04f9471e2108640a38b01f41db83cca14f10a485351c381c23266144827c95ab30ec64c8ad4a3830dd426d51bf841e46f2137c21104dd46f61f28f20a377138c7e84def894637ba8dcc4291b2d46de05880af153946d61098295046546ce27b91b184121402750c2871d4146be75581c11f8946b625881949e1f106c7874eb7850e3ada06fc42901bd3dde0cf8f76a35710742cf4ca38066368c04d4ca199460e0c65051a99b4644ca8d3c04d150118b6316860ea34b0844790c0951e4143968728ef2a34704fc211844ea3432fdc56980b11871467e21a8682a33b3bd415081d905b112f626e8d6f09792bbe69d8ae715de2bea8cdc295057546662928527012100060388000a32f02ec0578a76a32b14ac2918254933314dc4cc44af895e14ba73ec28d028e39f28c9c555097146462108f52a31f11ec0bc8494a287450c8ba515ba2b623ca8c6c127022d462e23d8494a24b005c06e90a4937726ec8925181969e00d423a91809fd70a5c7f58dfea3130f9449a516d849214ba76dc42f1db60af284cc4c71179353e8b690989a9b35345498d4f14cd461e81182baa30b08448bb5183851231720b9c1731bfd36d60b78db48bc315c42f051819c6245fe27a84dca2fb05a46ff517b852e42c287bd0f712e543fe87f8974a2f304bc09a827ca2ef0a5c137517588ee3b846b14abf84ce2afa893c4211181037e06f9126a2e711dc5a784f522e3389426e4d6388ee12548b48d62a2df3a9c8b0d1611c6211dc8b44e59803e396286cc52b02b64362745c0111d1545b623b84291d4e45848b5ce3122d300d4249516785d2005a540ca81178e29b405a8ba4a2cb06344b8516389e2187c30e516188ee13848afc2f706f9306e10481ee95032a6c54080bb18352a6e05780b1153545761328f829f2308248a04dbd842236f24d1c28d1da50bd617a837c931f263c4c38437134518063008224933326ec4cc4ca999523e4457d40d781ae046c09280909d9b150c766515b91620a544334ef3852e0af26e3cdc71bfd36d66da90b0993711dc27081591de530f656e8c9b016a30f2577c33115dd456668e8d330b0a34d28abd05b12d5455606d84129b6b36d43114f178a6e3c5c75c482f8aaa3384297481f903e20ba8a9c29710254546263892e9ecb05bc74b4abf957e2a8c7b28caea1470f94851514f82de37fa79ec8d3052e224a779c1c509c1358e23b84e11c621252689c5371e7a0a4c7794ce18436338255fd14f157d338610e8016958f344c56f81a319ed23be4778ce1035e2ae2477c1a5034e2b1a456c5371ac516362c3858d0a7e22b414b88ee9f4f14dc7d3482f90ea0a6c41751379fc244da8a7c1a9033a2aba8a6c363229715948a4cd85228f153c12f4d499a92128467f514595ae343c0d18cf2a28714cc1478c5d22563f1c7538e2522830ebc283513f9bfe225289ec52d04a5387e14b8e1f04e1205e14b8299102d44ee68e8d0d0572325a89cc29704d9324e5658bef0176324a89bc95b0876259255fccd91eca2afa89ac2230d4544ce019809ea26321ac14d8824903f0a6414b881ea25f1834359512d8856365a043c087011214ba428c53710a13fbe7f78cd9034e2afa6e2cdff052e3712895c28f08ee14cc270849305d232cc1be50e9a1d23fd26d2c18d1b4944a66e38586a24f0eec20950738aba382c83951258a72266a891c2951ba13fbe0d281af155d3f1e14781c11fde03842148fc7026a09fa7f7c477038213847f7837c9fab3f547c5512181b209fa4c4c98907ba248288fc96307ba243a88ec8c907ba22d2837c17720dd446e3f383db0fa9446645a83db1191445e4b083dd121944561b8900f008942260bb9088933314fc4cc511384ce09426d6c43b1b5944462ff9038a21f0abc307510d8aaa12d2885c299057536b61d98daca213097c2b351078c0e) (q (ReplayFast.packedGroup 6 0x11562bf85bb1b3e2a047a5911f223a43ac39f41e39e16078c00681c5051201aa1e4c11718fa31fc5a291fa878b0a648a9430d9096225414a88d485bb2274429829511b508e603283af08b636140a5914681df2aac0d581ad03422ab2066c0cd106208ac30185fd0bee35842c387730fbe465c0b040cd819a08ac30185fd0bee1934894885b01de2192066c22b0c0617f42fb8d610c9a161c11c80cd062a03bc4c48c44819b1ec440780cd12a903be0778239928e1e6406687fc82c3139c0ea40ef87660f746ec40cd89ce3b72032c50701de1594094854f0a4e36140329211061a033410482c7026604bc8bc804d02c236348dc809d00d6243c0a8876d21aa2a020b0d12d013a01ac487876902a32d2c43c829b10650336298830d0b02106428384ff09ea03bc6c285650a4a37a42a785350a4e019419384e9040610bc908813502c2109c896812f22f208e40a8892f106e220c3b98921052a03346348c74847322fc45b88690eba22e4066823882c314c4186858101de15942a785350a46149c03284ff09d2141c101842f24223634201917909c20b747128ea702c10c3627f850701de15940948d850a9e14d429185270a4a01942748203085e48442bf82cd08de04d46c6812f082a135c770828305ba05860b086230d62161c41b88bf2336220a16ec56d0ae2220a0b0d0b7116a05444958161120105462c381511b6e1ada0a8c8131ee221a2077c06509fe13d42748507040610bc1e980ef1cca0fb422a8d9705ba07f42c386b10d6e18ac481830d1bb60f140a888bb11020b04144813b0edd05462f9856d040614c443c8eb30512054445e87dd0ee20b0482b80f71e650f1671088b482a319b42988eb302a10e3e27188f6861b10bc2c386b30c9e20cc6d6843f12090b76908890e83fb1504861418f89c61f4a0c3c8f502c3138c32041519f7a1f52077c4ff0a0e019427a84e9085e0fb40b0843f026604d490880ef121d052e146809c81df0f4c101890b120624142a283b30b0e194435b80a70c5620cc6ed854f04b6086445a8e2110f101960c3804f09fe13d4193806502a2052c19b833f01de063c2b18ad0831f13fc27a832700ca04cc09a815102960cfc19b8adb030e058455a84a1045e04a454c884709fe13d40b0825b043a44cc6824151826613fc27a832700ca054419f833714fd054609984ff09ea0c9c03282dd06722a0a0a5c4ff09ea0c9c03282dd0672052c09a8ade829713fc27a832700ca0b7419c8187029608bc0b08aba8297141c27f84f5064e01940c3812905ba0ce454e807913ae0e4410181611576052c0978a8a829707f401e80530b8216e418a83c50792177c0c7814b02a2178c0db42dd82522be46528133016a312a0c3c4ff09ea0c9c032804d1802061c6a0833315f1061e19c832d15d103be31c8049005203bc19d8331066e34fa077c0ef1a820cbc6a840ef865a0cd46a1406580ca013457881330252311a032c04d0a0e04a490885310c720c345768a9706862b8403280ef088a04cc53e8acf1cd6082c8f680af013a29a2077c43f07d9034e770830680cb11540cd8aeb071e11141fb8429080a0c1c5438ea71cba00d40328e250612294c13482dd01de0de40c380d2861b04a41a88c9d026602d4621419b880636020b0cf0d1d4e0584185819a82c314c42a78567032a0584006830c9b6f18ac7104bb59ab636dc6ab4b3f967e2ed25e3cbc71f9938ce0d381af17c132b6211902498e702c45f74c6998e612846344c53842243925d4c0951e222ea25a2cb4518a603c45db4bb19f42141a5a3c1a7035e06b46564af389422bca59dc0f1168d2a8659d8bb0953f2c1c2448b1289f32a8454f41bb8aa213e40dd4e1b802a004c1114df7850e0774687c12d0501338e2bb889f899a338a110c221113e108c3aa4221883e106c3ab40e7802607041108e5d1b2a039c1be49cd83820a1c03381ec938f055c8d649c189c6386a4dfc17512f126f627189308b6714f46fb9036840f05d40b78806812f1454112405da43201741f280bf017a024c04b922d0206489c91041038a6605d44b74097a43201741f280bf017a024c29889cb04ce488480b895a80e30384323405d817e02f40598093243a025c915805d0af615f44e0812080bb0adc298853312f205d42be922d1396270c16482d3139a01740818e33137e343c4e3405d939207cc299853112f205d44e1817f038e03ac4de807100ba081c2d9522d9c8a2832915c53104ce48a64f5812513f5489e298901704ce289a80bc1471cfa270672189c09c23384480b520589ca4812912c14708d1488e0e08ef4a09f05dc8275221812a1e0a353c0290d4d487e1f28970a43b14c490dc0950f19316614c8c58a43314c44b08533099a257290bc55504b5485623e84dca42705d471b44a78a8e129a908c4f72405483e23e84fb09b9407e14a8d57057606e480f520d8ae235da905c087002d4826129813104ad481e149826ca40b05dc70d430b801a0c2a671c1751c3532fe14d853d098e36f478a8e0a9593154427d84b4955732fc5648aaa997f338c0d1819f197d338e65c81a919c5422629b84e52111480e81f9201826a36ea8fec4351f1545fe14d821304d9315e23e917e969347f462b8b48a3ff13d473f51fd81e62d22598c0f301da2cc289ec52522793db64788873053620b2687c1b90196) (ReplayFast.packedGroup 6 0x8cc2af8589031242ac27484b71e720d5c27f46318b86262c2ff90351bfd170e29a85c30d1e13342ae4619846a0f0434145c38b3a134c2e1853512b61fac147861912ca0f7c6af90f31b5918664ad85270a4a13cc446829b0426171605383df1e2d170e888859c8b730a64858459d8aaa210a2cdc069022d13ce8bc8ebc89a715444ba44af83821382255c52b0a46094a1cbc09d1a990e566d5820a87230a3416c431d825a463218cc15706310c6e1eb88c885c7126c8f440a98152170c17142ff895612ba123c5930a46136a122c395040216e20fcc4a30635010610e808d22d900160028b09008218ec5234041963e00140d38b0880430eb42364005800a2c040108a47008a00344c48192804300145808b0f03f209146f84005804208b40028a47008202d40218b21160a07e4091812902ae3c347808b1d235a126c58a8d8b078e0e742e2863d063900860c9800d02ae01140fc8a46800b00840c880a5000907e658381ad163d010658f8b0f034e2c240208b01048a091a0a6c35d1ca5010605a8b05007201040938b11040204a458e85850742048c581805300de16fc30c861f09e6126c0cc8513045a3a14585401989620ca2002c195008a15545808b1f0032009c0148a9f161e0904588839716262c7c58c8343000a2c1403c8039009a134c1b08b1507220b7c0a686350c6e18c40fc82ff161638fc2ef4397800a2c1473a8396848f064c00880ac800b2c3c0928b0112422c5433e859d16222c7c72280450e962c1c54f800d035600145868b191eba13f473a8129032a091c5908b1b163a166c6cc83c30b0a265a490c67d163e2c3c722804d160e0d840d58b0d1eba0b4c123856504cd1d2e6c38b1b005201246bd835b1632272c58a467d961218ee4908b1e8b3b2c3c1208f5c89a72c141cbc0b7163507e602a81f90b710cd61778d7886331a8c77f414d8636126c2508b0900431d2c0ca4005835a291c4e58b1b1b0e2c4c7228b07004200140948b1d05be0cd41c8803d024604945818b0100a602041e383190c6a18c42ce8397029a2c5c26b8b0a800b272c58d8d8716260b7c19a8b21000a127477d8b0d0c76391433e8a9f09a615647178b0e93970c4c1d183d3137e0dac02649bf8052011219ac339066a0cb45238b1b1b0e2c4a4c4c245161d25567ad80488be307ec2f8400583ea01ec1c8803d066e255477d80050b7e187c73d495583ea18ec32e8e7a924306847228b0691b742c477b90968fcb139427187e4917b0f944b748bb96922eb244ecf6d115e0a54432488190c623b414a88aa90b7214c415829b10e1214e14c8297103520c67b68299052e207240fcc97152602e460b480f903e456a3e9cd5b10c5194605c80bf01822e6a327c0950e5d178e214915487f30fe45ff45df8bbe30141c28b188bbf0e241bf8b168b8308243e985df0a6208242f182611eba39143fe85c1034228422f1c5310412099c2f189fb024a178c4fd851b0a42049c12a45e38c9e082432887d30bc600340ca876f89ea13fa328c6510fa608243b785e306ba3eaa3b7c4fd0c9e1f4c28e851b041212cc0ca800d0bc5194609c86510412203c8f5876e902746b425880150651193e3e982090bbe193c09c82090bf6204c3b7c57b0a62099c0268e450f06288c700876f1409204e09c857b0afa04cc4188e751c86361c3c18813144a11ac4ec8a21024203cc1c4844b0ef520c62988266901f1f4c10485de8c9f14c410482670fa6194428d85210412095c32789eb015e47ac4f047d38fa614c41048267035a289a3e9c80f0fa619441048830902714c440948318a62099c3498783016204944f5481384ce2872050c035061d00ce01980a0901f08243fec5311ff11f4e10487d30ca208242988ff901761a4c3c147d38a62099c4fd46518a62082413386510a663edc50287d3010627ac008851b0a4202d44fd812704aa064c0cf8a108fa71944104853104ce1e0c05880bb24511e0e298826713c11dbe081805c8ca3002c10485e28207040c299853107ae26fa327c53104c2272a2f1c0450bbd16d62da83aa8bbf14c413389ca8b8314c41308a268b0f0cac02644f98a9a11be27a91e088bb11746628cf3033e2b5a22ec45d034e0684551445d995e06b455744558332057c62b43c988c60eba197c32f0792293c0d28a4c8793069c0d78b5c865f2ddc8fb8a58813f3fbc8a240658a62019404f8d83075d07c60f88f6915390b3686c817e847305440f1cc79034e2a320a8c1ad03422a3a04fc065013e159422d83ae81df2fb40778a6f03462f9a077ce33034a298a066caab01de2d1c27c409f80ca484429385230a9a153c1d7832708ba116c0998135025e10fc06684e1050636041be8013001e3c2c04f81170092078c5508b3f0092447c23781511a7634f2066c065075e116c6c280cd059a3e8a0f1c3c91501033603283af03c6153c2a683d5025e04d4099845b08ba0c9c28084d70472045c06681691d4e0cbc8d383c98f060f743b4432f967e2a845a58307079202f459c80b3065e3074244890887932e645e180b7078608bc5e28b0517820e1441d40cd80ca48441d7812f047211740f181170a0213a40dc845b087e04cc2a683270a9e14d42bf842f0a620f242dd8d9f03be11545408f4b019a11be05f8a4887933a9c18383c918462f640578c8087930f2405b80bd1739)))) (q (q (ReplayFast.packedGroup 6 0x7e472080d49abf357c22185749abf15d47258d049a7b2c9c8ef801698eb109c21e85290a46104426a88b884eb109c21e84f70b32475c45c82751fb1247e6e591a3052610bc2f6491d88ee475a488c43d18e913ee27d91d2917310f42c945758ade13dc6aa891d1a7a22e42ba85090ae6476427f921104060e8c48f891107ae3aa485e862b085e407415d4d5589ee355422085989aab0ac46824d5389020df269ecd3d1a0a354c293812f1b39354e74f8d049a7b341415285ec9a0b15c443c4c8d8ade35ca528c1912219291e5238a5099070a348964be189c632aa5e6c28b1da529965f08a65033e2f325f5c4270b012a768768bea865f29d40ce8a72847308e46418a9d033e3232079c1f101e60cba681c2891f19340614991c299fb0fdc1be4cd1851e07a2655c56f235520ae107882a994b06a455b4c9f8a5a2c9c4dbc1c3050124b67618ec8925324a44db84cf125924a626484c31251000e29585270a5a000c25c4c9d89863552645c69b046d320623d8157092931fe14a8dbd1e2a2f2263ec2af1d311ea688087ea8f271e6c3c9843b0f512cf688c88d290eb014402b8b3c8817102c17a40a9878e02a2135c26b10e931262978b2787760ee400b4a25964e28945948389189131e66558c9f09463232044c0891c7531d62cb812708d12bb60168182916315b42b888b083ef0f9457641bd89c63a920a7c14f03ee06f2639c483037e1372634c0b9191531866398aca8eb70a1c0e081ea8e7b0eec048473b8e761cf43ad448f88e205d42474c4ba0a626c23d7c4c3099a1eba623c02524152fa62128768839700145f481cb17d531160958116988704b408b4b6d80aa01445b64b499692463c79a4c3f8382476a0f6c4e5040a05c40f644b58a4e14ac25a4c1d89ca138c3f04c1b82ea2a142619080982f0a3c3c6448b898211c42454c058aa610f42cb448f8986123a600c53f086a3722543ca8705792ffe27b903e87c70f8c83d482b8a7a378a411c82b09c6208a5f6c3c511052f2629c84c70ab92f1e14b8ba2978b198431181411b9e43042274bc188ee14ba5d6c0950e992e8e15e8e151c152d265a48492973702543c74b99837248525bbc4e30cdd2d760dc8c56969311e40bd84988ecb463c863473b8e7a1cea000c0f100011cf65a4876505361cf25a4c297052a1d225a3c13f1de52d166b08f0696732f248db8c1c964302543a8423b84760ad2440c0ed1de5216e42d8880963f0a6c2c54b1d90a215244334b1b931e26b258cc54120992c5e2669212962b068c7844ac988fa2b2208cc209023126662c18998937715644dd4b1380a247ba2c6cf8b0b192c461449124961f0a2c8ce4b0d89ca3f02585c4e51fc92a6e0598a9a937714dc4dd4b098516306a54cca99222d2c1e2218e4a8c7f0a1485245bd8b0a16f21aac63f06a92c16306823295c710dc5714b038a8e36f2580c1951e1a462a25bd1f1096d2bb67068f94949f08245278c1a95d70dcc6b2837095c704fc5e34ae19f7a41547114adb9d3a19fc1d18c60957304d431b4ab59e5a156a556c42b24492aae260847109c636442454635851618d2554c05b084a359c0eb4aa589f639fa551c2892371088e0458222953f0fbc1d683f095330f9c1ef8902952f435448383dd12b517ae02a85ea95273a2c71d42f39c360bca061c0a701852a368258eee9517321c61580b5155d2a1e6e6823294ff14f47094a7d8a8e08ca0d9c5e5036519be0ba80968c5f19bc25340978c5e15e43388607012d031e27281770cda17fc04bc097091900de01c8037018d29a671a8eb894b30f5c7ca4a53852e162a527c17f1c72060a526ce5109c1086e295821d0436431a524c0950ebd151625f85391bf10f2e2a283cb0951291e572838315c528965938c3e94430bcc19049fb812a1e2a4f5c477073345ac24a42a989ee0aa21bbc295053622fa08dc39906ed00ae08e802b0235047e018802d023d276614381c12011030e04a80c321c23c62474c8e90292325a413c817104d275e21a8ef09397139c2718800931325342738804930b263c4da4965887e178a0f6d0e70919078e0e0828703d905464b2815103c626142258aa4930b32dc0d38aa882a305440d681a11572112c55a496592ca320c66b844b19a125964b28985033e32342258d02930b2a742258afc92cb3d8c67e4921a3fe315c6cd8e3e922713d48e948d78412141a287c50f1ad9226683a853b0a7218b44c246af82761aba04cc013001e026240fc0950f091fde7d690ad07ca256a3a5cc3717ea02c4568467d930a10dc4d0463ba34218ec5d180bf14f118ee05c80b314cd18de1468ebe8c6b082416a45c38a9e04ac12a459d9aa6207a279c20f1e410e36273838c892f139c02d8425092d03762e1896f01ba1674291849502d20f7c7c344d39b1e42321abc28909e5037606e88d70b86262c2698ea702d20d5c3fb8fc7225622640dc8dc486af05a42ce84d301ba235c14c905881bb0d5c44c828d0b86262c2ce85550a9a149c31a8637052609f413d812b01ba057c31d863d83863cd4732463b922642ac1f584d11a0208bc627463586ae22642e18635131518de1ab88990b86262c2ce84d30a6a162435885ff211a3f1c3fb46358a4a149c14684f30aaa13a476291db0c63057c6cd84b686af170c4c5859d09a6153429a8213053618c4305868f0d62) (q (ReplayFast.packedGroup 6 0x2496104828b0262049416c4771832215641f7847b00720bac7228b01013a131c4fd8a6d034e2f9223dcea700710bae11f83d704a509660ec8e5d01c63602129c4c712e108fe263895e832300e403e8f390aaa2d3c7228475043614cc2ac8191047e099c77e920907de0c64125c087011a18ea11fcf39060a2d3c10d82a7028619fc12c817d1d161a4c6408c45242d064601c8b4f1c8a156404e819104ce05241f787f70c69064601c807d03ba3ce41828b4f1c62315a054c72d09ce1d9a04dc4931cbe125203ec07d0072450c04d8191015214dc2af84d10d2e426433284c7124a245c12587708153134426380a88323064401c83f30ab2450c29982eb2156094c04e847b1502092411f8bc088f70b4c8a0425384ae11ec85d90d708f642ec01c807d092a14ac291825288f700e403e84930a56148c23d8253854e094a474c293058e3814456463595a62fdc05d8c9687e716ec027849884a7065412942579f06049c31a424d9602095a125c4372345026e268915080fb156401c91431e722d3c85183f3049600d423a8555045a034c18482eb1b46012c173809b1ec2366477e84e9047a09344748d291a5a2b4c5fb8c391f4e0cfc03e424b9e722d3c01a855506120bac1738f611dfa092c11e863521b128ce2a982b31465302e6d68d0296f3138c8e34a4f84061aa2493c4c71349183e26388ea8b7b144c78681e88b3b13f4282c12305b112ce2128936807300e4256c4cd098e25da189c4cd06250f3e625899e8627131c4dc40db82860a3421480db06250cd690f84bf11790c7e26684d1124d059e0b384de862739a46054039862600e4323855501ca2482189c0390aaa315c27a846f236235ba127c28b149d077627a91b0832315641f941658aaa02ac12a4039807210bc7198dcd0aaa15640b287f707de0644295824d047a092c09481dd222a08f464b824d18720c7c670859d015e00945fb41dd8c1e077425984e909fa3e9c89d8e3483bb0d7c2ce41918ab200e42aa81351bf105962aa846e80730cd47a48e2f1c6615641f787f71b9a155424d82671446157c34686990c9a18ac62b84f508de141469a81910a5a0864126824b02ca30e468e81dd007208045bc80511a3a34cc69783930a0a34d48ac82030b7a38d403c82c08323288c2aa819110260dac80786a3061d06462aa8a23095a14bc1d8819109660c4c18f83cf049e049c61c8c97015e2fdc0438c4722660dca256c4ad22290cd67a48e2f1c6615641f787f70aaa099c2af868d0c9a11f427a91ff08de248425983351c2a14b412585e322b223a270ac55509660c4c511852f07620f3c12781270b390f3e7a48e2f0aaa09548ac80a5079e385271cc4cd101938ce27a8e329c5f14dc7174e35899a23b2719d02f1b9938be29d8e15899a265a708c12f082921fe3a6813f10fd383661b80b515a137e6133813304a92bb60f48aed03d537662e0820a9b9b133426889089b7b0aec10185069b6f14dc20d8435217926461ef83e5132136b67568f6a9553139c5544911884e24426cfcdff1dee38826c8c12b04b5363e1578d029b1706448c94d8388fa20ba6bdc56d1bd535e621b83d71f4d35ce09f8d6d886e07da6b3ce8d0f29359614391ae9abf083c8494d558406442a682c609216532765f4890c991f04e433f4bed89c623d25f4c90f10f22c5c4844b9987be246a5bbc46b153e11a2487c187121d2ae605391ce955b2e6472d483782be41c2410c14707210f1655c8aac86ef0f1441083c506ee21a21e2cbed052a0f1441b4a5d8bfe453a47ece990bda149c097827c8a8b083c2a247db91fa1f6a493c4c7124d295e2a98c7c948f13dc06746438526396a17ac2f50c8523f627388fc818704f41ec80c281eb297407a8eae8edb1db4212842311f51db63b684210ecd28f65238a5706fe0e2452a4a338882165a28bcc33191d02a649283d7122d01f603e80a8830f061c1e98f4d0a2e24240c390ab121a28f444f4187a422242428b890d16ee1a3c519807f216e061a519c517121224345bb86910d1e01fc47a8a3d0c8232ac5f48a3312092dde6ad8f471066443c4854b0782e23ef410286750bd23272552cb7711ed290e2619018947f13dc75581c10a56148c6ca812f0b2528f60c788b9147707043214a3388562c1a509c43d2025240e09d82c08a2f484428b8909121a23d4271807f1172240c85b8f53120d063e272818e93e713dc2f685930a4a04b420948b989ee10f445c85ed0a4a04b484349e3827602547c2451982ea11c410785191fc524b61ba91fe897b11f425e42f582ce0bd40b24517a422145a321ce631aa6475a28bc51711e915d627b839a8a2f241448484e3083a21e403f890d0af2185c2ba890b1e9247fc3078c57085e0dd414981b9191a145c136457580fe3842123c4f7048e136c09a85231d310e6e2a980cf06f304d42c941bb8376366c55242df850e24b203fc07f0ada243a0fcc1c11f8a12ba06ac06d1e5e00b424c407fa42201fc23b84f71dc23b1203fcd55215601fc049908b121901fe6aa85751a0a15bc6af857f060e01fc202840307d642ac8478a3d14660b8427b91ff1cc6290c19383d5073628ec50983790c8607e203fcd552156357c68290131e9215d41838d550ae215bc27b8593048e0fac2918ee50812278c5198a3f1486475c51d89f307420f5416f807f1426) (ReplayFast.packedGroup 6 0x320222ec04d08b912b675384ad0ab23a9c132809d033233145fd8cf323f206344fd4d919c363d5a6a9c00f1e8935467a881710c9d352e422855d0d1e17fc84687ec892305d42484d439fa225ea04dd1670135350614982031f4934fe10c8d9104f934ee27491c0893311dc6c084e0805f00bc24c4d3383723fca696c2651989347e35580cc9a330a4c33f4d0f850a0a9447e4d07a11a37845e4402f939a00bc0f14cf582de16ca4a8c5091f7d1ede28990c48f031e0427387388be3138c27287b683170a6c705868d0c121a3c309868b0d5a0e8429b8cbf042645fc11981b90316315c2f884e712a1337e2138412997b0f646f34cb59276016c3f84b1b84062c6a652c04508b932064bf8c8112f518c627a8c570c6247fa640cfbd0fe50ace2a982b2956b14ec55a42b3856602ac12d41d383a643ec8584c77a1f60742630c4210fc12efe29e8213177d228e0c688a2988705c48034c3b89ca139c4a04c359902065a0b1c19702be058c8eb4c1d9a5a38fa39ec0e30e79300e2928c02982b2be44864bbb90e2229c09f875885eb1fc449d805b0f19053e123814f05ea148c8eb4ba189ba354c26f4a9197422eec54880b1182930660588004974f02d45ce4aab884a2aaa3f2c7e5174d300e09681350825174629d85391325142e285900685eb071400a837c829f13dc17a4081810203442e8814e97fb04ec07d4ba989c615e25d3c95309ce2032598cc0314dd26b62b6856f13592a564e5894a8f97138c27287ca94f72a5406080b714f52a5654a80b918312c16687827a8bcb17945988a6e8efb139c3be409181c602424c7cba715f121b659384128cef038421483b906f61052252c471094a19dc2464817893e127467a42dd902e0b72413c5430b122c143594817904e0a6c40b886c8cfb19f44c74ba7898a132c4bb4b938ada2ce62b7896c963738146f547db983a2c6a0c7c18f0fb52be657c897896371fb4273893695f725ac20f878c861b0c3489882970532205257cc2fb127526ae45d873a9187251c41d8299118526a621189489337389c4d448ab8ae222aa33ec67d135610c44cd498f8cfa26ca4c2c98f130a2c6c218899c95e7318461a4aef85f61f82574c2fb12692b9e6078d3315f52b965798a4a8c733de40cf8f728bcb2ce405d8ba6869b18e471e834186822b9c1a98347069a2b922efcaef1a76352c2f240019a3231dc6838d39181e00045c940f381e603ba1fcc5df07f22ff21a7ca61033a298a1a0cae7069e0d241a08af8869f2ba41a78d4095ef310c16c4ae795ce2bdc1a1834515f52bde57b834b1aa12cc68db8a82906f13d48ff883718ad12f627a84bc95e72ea40cf8b30957b2bcc559849d15792b9e6a18d3f06a22b9a617cc2f1efa2a9c0d18cbc985f337c6528cb4953b30bc0d18a9c985f2f940588c2e95e7127c5794af59a3e30ec1178cf08bcb34ec57a40c5808603120dbc5e5036d24462a989109ca3108420e84250f35392e39784250fc1075e2bb8e23040a075a3bdc41f083a1dea720c53b07ae3a8a440d1851102374a71fc99f083e1e9271dc421110938d61f389089c6717fc717c175206d075e07b816f03ad325e04a8c97045537e671180bb036d325e0d480c88b3705a42d940d78256383c092859a811702b404580d698eb325c3bc49299bf204ec80188e484eb31d413a431f863e24a263fc53918fd2c7629d8b1c8a1f1424287443d8a4e10f2528c47f14a107e614381f89257061c495487580a621d270ac10f013918662a086188b8709742e146798ada19e202cc42300b10e36212838c93af106c4eb450f8ae6143a279c53d09e537e63b081410f49373681387869b5b0f7c4444daba0fe41da21ec52d087a421a69ac2991a4134ce0588c4e97332e641ed89629a5b106c211879c95a7254c21287ac85e300541788d5c94d72b4c2128a6a9a53181c8464d0d90860f5c41f4c9788361dea62ac3df10992f0e29d853d10990f3e80083ce96770fbc129489d85163a4408c483190622272001c52100052cc65e18b31167631524c6c937083a259a33ec67d086a2632625d0f912dd12ce25987888c1f13343074c479086108441c42d584ca0b5261cc78f084a24f25fbc13f1c452f060b484948b2f1dcc2128900887b10f4096859695b30cec56c4b01990205f2569c79d083a1df2535c41f129516a604e80048aeb210420e8838896f12dc27f447b82de3e1a01cc57500710b0e046825484b300b40188120849b10842d48b1882cb10ac6d5409b964e104203ec2c30b0100e601c807d013611ec5a4801302ca0ca400586a9075a235c10d85330ab20114133836d1f6202740558ea7049a09648cc4165807201f404d847b075a235c5a4821b0a6615645a78e450156099c0b281271f620e5a23dc07d01361aa423d820a93770eb43b7447b807201f404d83ad028a3a9c6b18ded06fa109c23d47719ce211aa23dc43f08d511e626388fe85d70cfc19b8a6a813742d401c8f3908ea026c17384f51b3108fe46084e70f99064679a8479092501f623d87710322156401c807d04360bac732830507de26ec133823f231e3f1c89581951c4a33bc0d28d0c847f399423b8e8b1ac608fc34990a71b0126ee7328533051a160421482a71b02050c33f8d6284a70ca488a423f93760bac2af868f0bfe05a471884dd09d244fc11f8d7904a5))) (q (ReplayFast.packedGroup 6 0x98c13a80390f2a24444c58dcb05263f44523899684eb00e446c88e507ae39047e7857111da295c438426384ea3a9c06d80f5046a062c2ac83df04c6052449489fc87bf46444b742759d4e03d45e1823513161e548df884c846b03d475384b31d4e03d411a818b04ea00e404a850884eb00e47e887950f5a14ec709856f0ae21e745098758846b08d475380f504ea164c212818b07be2f0c2ac8863117221542b788e91c2509d611a84251d4e03d4285818b1f1e15b43e38c54846b3a9c07a850b0e8a1e5411a8a6b04ea22e45694275841e0a642e2423581ea3a9c3a2820f0f2a2f0c0c588070f5a08d43ac827509e61eb213ac0f51d4e29fc2b782750f3908d61078571052a19047e986a50c1602bc11a48078ada3e3c14c882b0d3d142e06d8ea701ea233a279c55911d1062e0c584e701ea036c75388530a1613cc4038219007203d47538d9d1d6e3a8445e8d40900f1f4451f88ec89e73a9c06d80f5007208644538e0b0d3218ac68f857701ea3a9c27988071ae61fe2453c8d90fa2239475083d7086e344a285cea701ea062c42980db0aee00e44c688a70a16164c29d855d0d2e1a64332862b123f25ec45e891f12dd164e07a8ea712b9142e01c87a50f2a1eb42a984f71d32164c149842f0a15229e705868d1ac22c6c2f88bbb114e35b444d4b1b8f4a1e545298758931b1d8446c88e510e214ec10891bc92a30dd40dc84e090a7062c01c895090573584304861890470f5c48f45f18d1e1a642ff86130c56220221ec68d0d32358431591870b11062e75380f510462f0c0c588bd0abe1a3434b86991ac219943158789108a25744b7907d123e25ea0c5cea701ea208c2f88b1b031630142ac843d11d225ea21ec8451786214c21e8e35075a40bc6de84e923c510f62af88ad0d3213a4280862b1aa9062e2f88ea701ea062c4bd882b131a10f46db482b9786157434c862b0d1e184c422888f052a09bc15e80ed1055062e2f8818b180b0a1c4e6418b9d4e03d4422888f01ea3a9c0c54b1b9d4e03d43c4482381b63a9c07a876111b20f7c41148ab8ada22aa4e6ceb7131a17045f5498d9b6e2734295800f1a51254675380f50be237844c68a3312f52446311862512a21902285c5770a760f5c2d18dd7217903d648880f5205a12b428580db0eea24f42a984f70b2610bc4608935027e07dc498491181ea40b4256850b0072036c7538e0b1fa21a643158d471c161a64315868f0c2617fc58d8d2d118103d6256850b0072036c6409029240a392c6f08ddd18721dd420f8933110a3014488829307a603d26f0c2191b6d377670586990c561a3c30985ff0eea34b64408884990312b42858039190234b410c8db7240a1f826dbc1e31d4237dc75b4d9d94ae1f92696c0391a5a22142b88e130a7624c2696ca331a59352e0c38900990312b4285803901b63a9c7e88e0b0d3218ac6408d47843223043ed8d1f9d42377475b4c758406168a58dcb170e9d142e25684cd0a1620e23e3c53d0c82188c14c8b1b22151df633883108e6b0bec48544f38efa1cd21efc3df09e514266a385090a22378a3bdc4850f8d0ace7288c74843b0874159441b88361dea44ec20911392cf61958b3c990b03ac40f4aef95de32122cac64f09ca3d42155cde904b5036e06d814fa3b213dc10482ab0b2a17b4293851b025e110c6ce814e91d313dc316902f063d142e0ba85b281b73a9c06d850b129e352c68f80390ab2095c10491b105aa13d419a88e89a3f036c285803904120464584815f1a3d352e28580db1d4e1564287c50f236213d418f4cf5a1fe34b4256888702ea1782285c50b19ea12b449e4d2d89c624f267ac50b1d4e25ea41ece050d15142e06d8cf50a16352c41e8d2d217246ec61d4d2d81b62c2467a850b1c8608242ac87f71a59352e06d8b091c8633d428582091c161a346b08ea70ab222f44b7882112ce34b67c083ef13a6285c0d48a089a530df42574cf581b63a9c2ac825704ca488c4c68c81895a30ee58b8884931b3d4470e888e929f0774189483d81b6082475b4821a3fa40ec6db450b8412142c15388208f7f13a46b2450f84121aa2285c1470ab2457225ec50f0a16384a256c4e3113d036e06d85f1113d036e75380db12f50f1672984bc81b73a9c06d83c50fd911ee04a822a878b00e4705868f0bfe3a9c1e287db1fa22634038914f111d0f1629b856d09661f6c70940db9d4e0f1425680db0fca133471c886302de423430184f518ae17dc0dc90fd0a01036e06d84cd19ea11ec45e8eb919023e3c34784210bfe1efa23dc4e7187620f44a783d708f533d64dd883681b714dc2b688370c6226ec06d902d0fb61ea474a4c81840e3e1c42e4b5d9a5219d2595cf1d165512b62ac84ad02ea34b2256c4ad1d4e2ba64318cf510191f1e17d890e895b3a9c25690890f8d07565ae81d48f8f382c34785ff211a2112256ce0b0d1e17fc25687ec8f7f423441e44ad895a227a1fec7bf197e1f1a1e2cea7078a0ff418983351d721a3c2ff84cd098e2024846886087fb42a475387db07fa352c0ba8eef12fe42243f742d5851a0b5231bcce3189517c675387da8a8b05d42a244ad9c5e17c2235cae912dd0f168548ea70ab209942568147085618dc0cc83c5063e0eb422ec13508d50f1631b8293078a0f4c753855b0d1e1174640842f075a3cfa640c66d0d5a) (q (ReplayFast.packedGroup 6 0x4de7f88033000214cc2498581080e1dbc77081370492066c0008ff1006a00cc72288d71e1a14cc12983ef049a0a0a166ca9315e50a0e5658ce5034e3482126c563212109263b78ddb1675066e0cd81371dc214cc2c080011fe21dbc2038cb30066056c2748493006a048446b8f0d214a079c0b4820302fa3a2c549815d0aae094c72280ad0ac6072c111cb9b000a1e3c3f9805b1279072e0e58005044620e43a5838b04921d0c02d87bc849315b4126883e84472bd414d888d086e22220e5c56d0c9e072c14d80950e9e1d5c39d8752839715b441c84e7108609345548740826f3fc47708533196600cc0ad8493006a42940f3812104161d9409b80ab024a020c722825f1356324a09bc149026d066e00084fe82b7102c2018ea70002048429984ff02523b4c26a81e50926135c62b8f0d0266056c7c08e6b04a20b3429785571b0a361c1cb415b88063a9c071ced303ca082a048d0a1050500ce00084ff09aa124c6c08507092a10fc2998beb03ca109c3b8820a800311dc7328001075a034a000ce651d4e00d46c0819b0b1a204407180010066477419a86810a4a086c05580908067066c2c68e651d4e360440880e3000214940ac85e306ca055c8ed84fd002200cc0ad836314ed056e124809e8003399475380350a6611dc10d83630aca14bc62483bb081e055c0ac81791f3a476c27e81250d261fdc08b8001167e00e40e5873681c7399417480e312563994753803508ee088c850815a844714cc869852e82b7056c111492b8b1a39941b180e30aca0d9449549579c4a1402495cea71256099431d492b88ee14cc0438692902300d473b869d02f20cd22f6cadd1a7206bc68840e38b1a11dc732836306ca3a9c01a8d81033604842928df101c600440ac817923b601a427e85e3006617b4091812b0ca117b629285e3082647242bf8a7701e7049407940e38a4a0d9401a8d8123ba0cd474380e3082647242f68125102213f48b84811810615fc079c2d901e6255a2f6c68123311636732847701a51036206858d15e20694559458d835e068c67d440d9a2a2b0c0d38cdc852319fc133419b9cca36042068ea7006a066c23b840b085e04842998129026610fc1d7836506c617b428084e909ea135c7698f0b052216342b2852705062044146830d1255255e5638957035e069c66d4957958206945584811813a19422c6c55702ba4774043865085233b4c299821b20be14bc2a78bbb05220e4454986508523417c0b48291022e024c4f98b8721ee224c11585e10bfa35842c6895709ce20425ddc533043614bc2a78ed302d21d940bc867f032a024404989f303e22e1c60b822b0bfa35842c688d5027e26d25c3c0391faa26424f9cca9187a00e479e89808bdb3994753803508ee14cc27e858109ba0bfe0ef8fed02f904862f68e6508863602001cde905fe08f4001411d9cea141a042c121023a02148f5499b97a202bc61042079f6604f410344bd82de1fb21e7c03909790c8e49085550c6107164cd83cf132d060619185de823f047c0c0418589ee06140e291d70a460de61bc8e98838b110c4f985ed08520ac46b580f4830b091c27b837d1742005400782f7038a061415880f5051223f25b3cec90a5612ba58dc6b714a52b1623e84dd03b205fa284c68f0d1a19546b0850895372e644c0499b879e266a540ce67015929c605f8f7714b702e45cf46519502194452d8a9b017a29c252dc65114b6297a53dccd31a2e067467f492b94f630f20e9c20503a524060af80cc8ef7061c495877b120129de0778ad3158a02cc05f8a77034a29d2562ca9d156e06945624ad395ce02cc05f8a8295933d5c1be473b89ce0932079c0f30e752a4654885e501de07c40d781a5015e29d22b4c54f0ad10e76674839d19e129ae01c868a948f2fd45f8832d17e5284e1028aa889e710d427942c3858614ba39cc7330e6210ec39c42af8aa63a6448e82af0389072e90d809d03950be617c8e648b170704750805905261adc2c549fd9b6604024d9ce291fba3b5a4d4c55518ae35bc237441b89ca106a3d8c9b3027e1ec24c6c56d2021170e10c82a10b86191a1aac2fb06aa122a4c5c219055a3a824a7c2191d41247e63087ea8e6b1cd449c48e984320abc75042b39ca20aca20dc56d02ee23a2159c2b3083626a21e2c3c523fd24463328cbc90a720dc18f450f8996481219ac42901be34f212cc2590ab2121419a850f10a50cd612c8235090a214c0a791b109d213d40a1867f05260cd4456894e91d3167c7a0900691cb00547ed48a781c210a475e802b193d142e2858b1084b3121412c82d5a366201a12cc485046a214c104855901b60b541498259114e13a434582a319e9229e146820918e6060c0318031024e2bda12ccfb7051a10ac0a38fb104b2147c7408015037e29344b2837c90a71214403c17f01b51f1e2728c428d4b2d9c2518b868b8b34dc2518cf68b27483c0af8ac88a17070c8574509a3fa34ec79b44f3886e1e421efceef168a19aa13ac53d1abe03d211ac4cd046a03d40b485b3107108d6266823484c713dc817423581ea062e0b489c081eb062c75380f5126d062e75380db01ea08d483682630072062c13a8fd112220f7c29d855d0d2e1994709857109e6247c2a98c7d0eb113ce75380f5046a062c83682630072350a1efcea701ea062c06d823520da) (ReplayFast.packedGroup 6 0x475a1c5c5710af2185c2f081691aee396c1c2c203037233421c1c1c11f910dc621180951e3604f44fe435b89ce167a1a6c56d20d10b8e1ec89b285570e0c1a6835b08ce10ac17180f50d3a0aac2138385071602741b8438b89aa0df424988e4870b0b8c2ac82ab15310e0e1a6835b08ce10ac17180f50d3a0aac2ac84271946360454c8371800a30246078c07070613d423c434d88ce0aac21582e301ea16ec1b8803506990dc6155846708560b8c07a85bb06810d6e233842b05560b9e04a876885c70b8c49d82ab06b60b9c0b484670856486c486904b091613d44be435b88ce10ac4bc921b05ce05a415584670856106423681390f1a243411586050bb6040465a817b0b760d32173cea705c625e41558ea705c6305418384670856027490d817517a50b8e23685070aca36142a78e4685571aa4173846708560aac171836b013a03d41048373007e0114006800f235a1a2490d82670b622fec0d08be285cf11b4354814504150b8e233846d0856027488a82e706b61a240a2812504ce18ea155c467084e15fc23686a9055600d46c08e4506e20b9c0508123024e4294170ce251cb90aae7228372854310dc7748b18823717fc6e0405f85c20e1408d85ab00bd0a760068e6c81330fdc2224029a4460d9c0bf80db1dea191c14282a10052135c282821905c60e2c911836702fe070c2e182b70632026414e809d24362f7a04cca0719821604204812b05a631ec1be809913350a76134822d05560a72171c28522f10aae10083a11c2e16148b1429d840209a41168a0b0b02102414e861d0c3e0aac1cf8d9b19990aae10084ef05c60aaa1c5c0d90c8d0aae10084f109de161424d8ccd032a128c65b40298c8e036477a81c323fe065415080290a460aac255402989b60a148ff922306ce05fc32382a10b8604ac091812f05b213f41c58e430bf6011400780290652036c18c921b17b60fe45ce8bd5078e25121c5c647024604ac1b392230b8605fc04e80db24360c645ce8bb7016a29821b3d2231ac60a84000431982ea05bc405402f9f8e00ba174c543046644bc34142af841e0634645908c83fb37b423a854d1be242520e4d1cb14a504de0e488b703fa04dc154883485570a1418c4137826e48440fe41379232072445b8137122e131c2cd80da84a305a406d41fd83fa1f5c48d81c9116e04dc48b816f04a221ec6ff85fd0c0e182434c82ab106a376c5e4891885570a6c581425183fa1f5c0b782ab0ed6072445b8137122e094448c8ddb106a06640c680950fae1dac47b806b00b600145498b5684a3072445b8251122a14cc7a5841903fa1f5c48d8137122e131c7e884e711ed07f6155876b039222dc12889150a6604dc48b81fd12322f2434785d7055e20d4174887b1d66191c1508419019619fc04a8f2285d3246c0fe891904a2245409b8917098e38dc166c1691d4d0abe48d81fd1232072445b8137122e131c1048cbf0b6621ec0b48eb683fb072445b82ab0ed604dc48d81fd122e376c41a88d7041e063478d85fd1ffe18241e48d1904650aae12891431229088e299828d196645ba0e4c1c9123613dc128891523b606e40e4891b026e245c9018919044621ec1088bc918fe1a3c41a8613240e033a111c251122a480c48c91db026e245c61f81c30fae0abc68388348393094448a81c910f6088c2748c3f13d6476a111c1c910f60aac87488350432094448a82cd0526088c48c914300721dac47b84251fa2139c75087d68447072443d82ab21d220d41668293026e153c05182e906320a24111431984321edc69f42e9840a253c3eb42cd826e07f47b7820513161f5a155c16904a23a9c48a41c9826e07f4108829705563fac2c481690d621adc309862b01c644e4710876b0372080c0e48cd10fad0aae128891509d211dc8ed81b917823712128c17504a221ec09b891708e237fc301867109860e3c246425184a224641c7889e84a304dc48b84c30a62094445b807f05561f5c759841915490aae09b8917098611c403f84e515c207b433780f7083241143b542838526253a128c485030e246c09b89170986094448c82592112488c3eb4251850a12140c3891b026e245c6cb841904a21f5c7de84e50ef9094614281c1041204643ad8aed1f6e23940168da11ebe2932126c8e51a51092601c908884471dac04a90411205079e77c8d68826f13d48ff8c571ca604dc8388d9902bd04de09b81cb88fa47fc7298fe6826f246448a81871236133409b87d70a6e31cc8d888b7162e21ec6b281c1050e066e1498c7515d904de266920481c718ac3038617110102a66ff8882811315747058539125d00ce0548fd10ee500067f8837d0002141c7f88533011204bc2078409026e00cc79c8475006a20bc6f884f522e6315c838901b0c7900ce09b81e702d202242048033024204bc10180010a663c3407188d71f023d2c7358a9309fe04ac27482511c8a088c0e582cc81c704dc044840901c5056e12f854f04cd04de000849509aa13fa048c5230a560aac8ca408988ee125423b84931fe200cc00081210a6604dc01a857f09fe07940ad84d70826024477083bb01120924105408983ca15fc0cd81e702d2082c1ca8e6b1ce2022445d902d049a22543c085e0849b1d4414d873e833714b4292831903ce082c1ca8e6b1ce202242b38b4b0f1a373414183671a39))))) (q (q (q (ReplayFast.packedGroup 6 0x1c44ba8073098625c449a84e30bc2244c44640cf80ea1fac42181fd051609dc4b89165046e25bc26181750412033c0cc8cb8846f210c107827712e2151c8b280750fd611dc16887651d4e256c0738169014e223411b869b1bfd0b46421827722ca30d44b889070992010c1f98aba84ef07f403a81dd0fd507f6030838903fa25bc42182771c66182a13bc8cd108601d43f5897119762234143820f07063694149897504ee3a820fec2d103fa01841c4c54d22110e0e4b8916514f90b4603084950a464422137cf250467033c0fe8233208e0182119c0610a9e25c42b2823304de25ba152c2931a7d09be283825186c63992119c06100e211c426182d1126a138c80341fd90863ebc8b2825f0039033e4b88061019e0b6416d829304ba210c2a39165041e08cc30585ff1ff637fc78d8093111a1e1c1528f6b12ea44dc17440cf819e06ae6ed8060819f210c8b28faf1c8a256c09280a7186230a40d78a7480c301844b78973095a24d2030c061019e25cc03a87eb0356131c4b891ff0002244c0ee82b4835725cc7538169019e16cc421406180c225bc067884312e63a9c0b485b3098e0e0a030c06100ea1fac0d581c109f625c4137891d12dd06ae4b980cf108601c4446857103fa233453f82950bc206ac90641fd911a033c4b9807104b225bc16685e0819f25cc0fe88cd04a2223406784e9060213dc4ba4301852e29aa067c97303fa2334128888d060225d4067896f00c225cc0fe88cd04a222341808975019e227c4b740cfa3b606e475381691bfe17f40678dfb0c850c06128888d00720c044b78d3323b50c0601c825124262232157c68f055317fc542425180ea1fac01c807111d2253c4ba82931fa229ac2748c3f00c225ba0fec38912e600e415489751c161a3c2ff825080eb020c466807100ea25bc272817103fa25cc1e7825883fb01d44b784e5055e25d42b68083119a01c46ed84d3108503c60008d6280eb0c0404188cd038e03c404188cd0602376c421807512e103c66ed854d169e03c40fe4301855e25d404188cd12e60c0401c8e0b0d1e17fc8a7838980522232180c1c706020d368c08f38860325cc4218d0712e10abe04188cd055213dc42182af0c5a480c762897122ca25cc29c84c7175e42cc1498120855f020c46682a91086071c316897116ba4192041c083040a0c044b982af108601c41a689751a0e0e0e31689708603020c16882af108601c426942af81060abc4468a5712ea15b40b78205043201c483386411ad20a4c31181b9120609ec1448786855f0c04102816f1b3e0aba180c973007209a40e389a912e214e42ae82df94ba1a3a137c4c304dd0b462b682afa42225d2137c26f0ada14444ba8a3f209e1faa137c0710cdd074e21482de822331a4547410d85323dba078c565169e3ce423a830506b22c0425c408389ce24d203ac95b0a92029c15740738ada01c4337806189c624d202fceef0cea181c1128511012d009621580f4803f3844222401d803a321c012801f19da39d403a8cef003a321c05981251855007e00f8e43003a321c0928c2b00be2abc058809d17c5017e00f801d190e04440898a110b01007e00e8c87003e00960128c2b155e02c45f18a11021a027200fc01f137e339a012c01d024a321a00fc01f06560d140268aae803f2d7c00f801d190e017c1c48073004a071c2da8060804b0074643805f071201cc1d586490b5a396400e8c8704160b44508812318ce03c45f18e150b01007e1378b5f008a009c0128caf17c633cc2448389003e020c31983008107007464385af1cb203c40918c6680bf0e4c0948cf0803b0074557805f185602bc03ac5fb17c5017e095801d155e017c5f180bd19de361c6738c6717c603b40998cf1009a0cac1b4836119da0e7403c844b0706390c5af405f803a17ec557401d807e04e40e980bb17c62a2c1d4809d026203ac6338cf1010601d48998ce7003a02b489e85e31ffa39e45af805f06fa33aa1d4c03f027204ac545438387120ea472c426f955e2c5466c41d382662a2a040c9e50b0101c6038808121ee05bc1c18c47007209ba040c07102de01c4040846d040a42e481685770706311c2a781d308ce367c6da8e9b21fd074e144821901c2340c14082930372074a1c1c071010211b410290b9205a15dc84691231ba2180c23382930bee0a2407090f504fd09be040846d217201c48168559240a1624625868f0d323a9c2ff862b02d208ac6ff80931816119a040c26f00e240b420c89a31896020412c426f883240b41468d9721ed020601c920480e3020448f8419205a3b8c87b826f0072162434785ff00e2119c128c2511bfd09be816841904b2268c6254071a17240b403882591f8e312a040d02d0792247c27890f7217202041378d8f1a0643fc14986ad085e0e0a137c4670792247c278858904de1a3a2c4d0f70aba158429d91890842256a137c5ff21ee37fc0b48ea70c6d020685c83f708da0f2487b891f09e240b40758419188e14f42ae868f0d1a184c30482df08ce0a545df8d5704de02048da42df81c20b7a278d0f708da00e48168c47099a312c7538fc702d2119c81b9123052a17f40d28d04895700e4356446da24e2332233ce3b11190f2648f902d07771064771439f8a9a0fc20cfcbdd14de067c5f34395819632421c7c9eb123909de29588fd04ee) (q (ReplayFast.packedGroup 6 0x4462618a8c816f08bc2fd818d1b0a3754025822f053a065c35186490c7e02dc3528110816f47541678ab7016e29d2167c03f03520b3c61782d30b510b3e05c80c118260b4c614422f9baa361402586a30c9218fc34182c9045e0b3c169832f0f2a250404a800500b607bc3fc432f82ea130c39887410eee06342718737065e3352398c4c302ea02545ee422f8f2e213c4c9809502ea2e745e8822f03322f2a341cdd500961a8c324863f0e621e5c4c9809502ea1a0a39bc4c31f711cc66ea804b0d46192431f8651007e1cdc32b8095031a1e547dd8b090e611cde3418175033221340c68bb917ca02dc5cf463f826204ac70780ad024a04cc54080110016004c7c981970c7e2b943a987410f2e1e543cc818d02ea0a6c65846498aca148c24a8dd50e6e3a2c0568ded1f5e19242b285230096094c722844b1c6247d404e8a768e6f19242b28527009602741458ed3124a01245a4873d08591a8e6ea819900961a7435142ed8ca20b4c17646a380963a1c6c28e430c92012c6ea86a30d4b0b4c06646a39cc23d1400980ad0ca11a6e5308bd901822eda17ec00502fe1a6c5ec8bd717a60bf45ea469b9f6647e40c68baa817f02fc54e4689812a1cfa341cbb717b202dc5ce4649826e257c264804b1baa010c3248657031a01340498dd50d02065c00880ad15a51a0655b80bd01662a3c0928a748caf02543a04649809a04dc021895f0096375404e883f031a066453143e3827a0f8a025c04b1caa257a197c0b9017e2e72176c32f185d07c67458692814323940508f448097126c1468dd50aca4744214842b033236340258209124a06040f8811514ed07c61048d851baa126c0cc828d030224942158143072207c418e8ffd065201cc20682ed094212640d78c3285db32a422480c115f906067218e4503dd012e2b2854b23a210ac2148d8d1baa148c0258a811c8a17ec24a818112ba130c0ba8cd683030714261817519aa2f740598c268097012c24d81811cee354c034418189360bb46c282d30aca37540cc85230302125411c864923aa05d44ae46499c1e3112176cdd5033203340c0c22302fd012e0c0804b09360c9a025c137001e012c2ef830705da170c6f684948303013424d81370c923b7c72f81808c93126c09b8325060e177a321c4e909b918f67db86928837106c3da424f9c86009c1274639932e226c14b88d888c310c43d1434f88c22f32197c34f14e218e4059832e869f29941a781a903462f2a31cca711ee918de4778c5082230444609437f969a2d4c1bf8b508c6b083c87582991ee20674174463388e21f1a286c50d0c3b00e42ae445f9b62117a2f6c4711c5e05d42618f1e81d3118407445c380923e422dac4e3084219ba2d8c0950ee916be14182bc8b5b05040e44075851e01d22d5ce45169d0d56260835488ff11fc6c545a9807e18e22cdc28d15ed16368c4893a847b08f43db4589917a25e22b5cdfb02411526166905c8a0700e470544fb8a42276227cc61315590ea61d48ea689e311dc25780e723b912661648199151e2adc05b813114e90e76489839c892f2d24005918f0aca14c475384771cca31241b1849903b2141a10ec21d16910e3624b8951071912e61818f3888db457c64d412189ee247476281b90c860482119c233005d119e0b480f4836f05d410280c7036d118e22a84f888bf0b3481b445d8d4a2e5a22cd21b046a3d421f9c175134d0f6e32b8dae879f15b486641cb89ea072a1e4d03d02b615aa19ec02904b10bfe07185788557116c2834291855613fa0a2c53f1edd012623b844b009103ce212835a81d3118c22c82ab0a0501261f986a908ee14cc75384930a0e01240b28145079203a42bf82d9194616ec098845f0ca103a675385330b02117479d404987e6140428384e908ee124c753816923b21aa4792832705fe15fc20c842b084e117c2318e871b02012478685bb01d203cc651865102620a44257827d041a08641e78b4b0bda1da42338353067a34da1e7c3cf153626641ed8a4b15420cf409b83bf225208921edc769167a0a641ed8746879f2cfc1e787491f0e1eca1e7c3cf0ec643a43a343cf9f4e3e3c1e7873909ce230a148cea70522326a079c5650a4e153c651865123b204c413e80f281d311dc2498da301d212bc6b1404987e6141c17f845f08ee1aa46c284930856118c0248ca3153218d21edc3db0e810bfe23b8ea70a66160422e82ff09c1119e56c8ade88bb0fcc23b84930d52034a1f9c47707e6119c24983ad00023604093842708b9119e2c683f2889745a475343f39d4e11dc27081d91ac50f3e7d38f8f08762d521e4c2a31ecd0eae8be8ea68753255c8ed439da2e63c921c9c17502de20321c1c31914090b4647989b5027e1eca13bc4291d66148415891c28117383c869808a84df486c2d440238046021211bc15f005235ba119c477095e05e40bd80e706f6005a0fec18d0039033e21d88de80eb018c0f54073846e07f4067888d03562334039896f00ea1fac4f18787051e3a9c895816903b208ca11bc1fd019e22340d588cd00ea1fac039896f169e05a431689751b3e278c1018787051e09ba0fec0cf111a06ac466829712ea484403040cf80ea1fac0e0806100ea1fac143807312de3b4c06782190a9e14c46ca84771cca12bc3518f5e835706ac067407380c248440ba80750fd6) (ReplayFast.packedGroup 6 0x15c11d805103c209dc5c882ed049a0c741b98b8c84ef078402880570476093443a812d16fa0bb40958b29063a2e3413b83c707822e0c5c58e8917020d841b78f3903890d8643a805100ae0a3c1938d9706c2042460c8a5486df014402b805516de12c45b18b8f09122d6471281a516e908ee18e824d05da078411d8b1306de0e460968f9286df2c4c0288055025a2dac02a8051162604ac5918b711b362db41e3827684770c7412682ed03c2014426b903f0476153c2a682b50e3247a41ea83bf06de04ac1c843bf863a40fc12682ed03c2014c0288b4116860dcc59b423b89ae08ea1c8c3db077d08ee18e903f049a0bb40f0853100a2366c564823b025604b41df827707b611840398fcb0722197c6ef43db84ee01441b98b89078e2cba1dfc05116fe2dec59283c70e421c8c21a871e84770c7481f824d05da0784029805116822d0c1b98b3704762cd21b9c58504ee1ca42188726863b0bb40f0805300a20154097813510ea2ccc26b8dbb088909361b981e1063a078417683bf03c63f1c6b284d504990efe0f0805100ae01540e08b6e86e70bb40f081e3037e3f1c74142778e0a1c8c14b86f883c309dc0f08071037b014c02a870b037a1bda0f0c71706e6078448e427786e609dc51d437386e60a3c8dc83bf0e3a01cc38a805300ae0ffc21a86590d6a1c0c7e68ec904321b921dfc71d051e46e47e1807100e60e441df870d0d3e138c392912b03c3078475343bf80a6015c1ff865b0c2e0efc76086f0877f014c02b83ff0cb6185c02a8ed50ded0e4602980551bf60e4438387271daa1bea1c8cdfb0ca6014c02b805507fe100475d86fe86e7042c771432fa3da0cba1b7cb65172a128c5c2429187d238041d6812905210d7e2458718865f44b4144805300aa1b4c7b286f6800b0cbc38d8c83000a1c6a197c073065e1c6c38a80570e26376c1ed86e4865f0cbc38d434188521b02197c5311f0200166ed84630e32066404e805700a20cbc1a0800516c6063434443418d5601ac34e820901990cbe8f4832f00d6227426b91b0865f1c640288055065e0d045ad8b6109ae12745b4432f8e320cbc028805516e6135c22e434180a2127c2508b8909ae2db2197c05700a2395c5b1432580a20dc217ecec1042218546d8909681ff1c3c21280fe85db10a477142db82823b62140ce8f05020e9214ec4cd095a20e48c485611c661a3a140c0cb06ea2d9a13ed0a10501094e129807109ca09f44c8909c84fb15b403884e504921a846868f8e84a7071c0c2424f830606fe00a8483037e07c61be84e0832f11c426187c682fb050c1c8414b9c5a0b6a089c9e10b0102fe0898f1280db214458e899c80970994010ce5500da01346ea806d02fa052c7a68045001a065c007804b00420a74721824f16122a042fd80bf0a62094c1af81f109863d447c08445038a35220f8cd851baa01b4022800d032e012c010829d1c8605f41278b09150217ec05f8f4d0a6227ec7c084450cfa0cbc1698a7a82fb05f4036414b8096008414e8dd500da2a040a580a7189d05f67228ede829701b4127804b00420a740368e431baa2c248fc8cd480db01b42b28edf0a46112c249814b2176170c0be414b9baa3614025806d1dbe159429184930606094c13e82ef03320bb40a5809d03e23b4c08782090cfe32a428b81a5035e126213ec27d05df02b44928e8a84fb124c6bf844b033209f417782091c6247ca177c40d077e0f0c31b81350cfe03c213ec2d3025210341df83c30c6d01b66ea806d1c9202b489982ef002a09f2177c06d1c9244cc6ea80ad061e003413ec19705d901b6010806d075e375403685650a4602847a2836f05de09f406684fd09b501b60258dd506e6106c0958e0f015a049406b892506820044005801308ae01b41738197064a0bf220dc3730042012c6ea8a970682235c484817f02ea106c66384c30e69106e54b8071121205d46118cc7154e029c3bd80b10835118659683c317090bb61768d84859f1e4c21b846084fb39540cc4021990600846ea809d04fa04c409580ad024a2a0416780110016004c6d1857f0326019c19082d9009224943258ae50bbe3ecc173869a84fb395413e4457813a27ec485804307ba29b213ecd850042013404e8dd50ca20b4c13e8faf14ed0bb632882d314ed09f66c2809d1baa09f40cc82ec84fb0134010c4690042440c13e8457137e0114007832906d509f61d6829081d30a8c13e40219b0a11a401082d301d1008623480212206115c575446988d2380231fc1a123cd16a653181a114c111a60248469075a4452234cd8505a6440c6ea819908d2003c4728045019911a68818328865f303462680af194d0b3e092813308d10a761ec81aa845f05bc0ba87ec8223030c03940d7815a249400580d6817f05fc5d28bd9014e47e205bcb2b2071012e72a822f1baa36140258649016e05a4088818d049e3edc0568faf0d0e0a74328868105a602fa14ec22f1baa012c32480b702d204440c6824f1f6e02b47d7868714c6296c5f241118cae20ec42684e30221093e127817e845f192405b817f049e36140258649016e1a1c3cb80951baa3edc0568faf0ca20b4c07740b78c921a8c0258dd50c7e08bc04980b70f2e213c4a189931e3210940ba86050bb62c243fd85fb00b6475408040b7845e024c3248dd5016e20ec42684e302ea))) (q (ReplayFast.packedGroup 6 0x222c06a895881f325646ed88cb220a01cc0a0807307b201c452b896d0a823f844c68eeb05062d5206ac8cb00e601c42a7821102820f640e4896d178a17fc5428225059a259a02bc4770412235c12b8b49236214cc6c9828b1d4e112c06a8f0d04ca0a9c055867f02fa00047ce859d0252105c02b40d598ae077471840558ad617f2029c28901c219dc23b844b073209f2028c56d1425004e21c84eb1fa9001600280510d1e004c30e853b0a060154391401380a21a3c002805501aa14f46ad855d099a004c39580491321004e002801300a21a3c06a853d0aba13446ad8bc90e3211f402986b10c463fd42dc84e91d561b3c4dd87a881ab015400280510d1e2f2438c86ef01aa26ec3738a590dd5015600280510d1e2f24316871880a7014434786230c16001400980f900a61bfc370820f1792381c620871880a70144347860b000a004c02a80530a7a46d430881a50ab9014e3778ec100aa014c74b81690c2e15c40028ea70dda1b8c14e8ba9117215d207cc6f700a6015400980050a6e387c27480510c46408471040b1809201ca028c05101fa001405880f911d2140c0b0861c81f303fc0b4805101623adc00280f503a603e451d80130406041427486e5021a1c7207fc5ff01fe40dc37240ff81fa17fc0028d590c3901462f981cb037a03fc08380511d4d072e0b786d2837b03f42ff8005206e089428686c882c314ec391410b805e05a4112820d13b103f607e870a80a305a42f9801300a2015410281d0820f1c442f9805100aa2c3436840fd81fa184c2ff85f30e2e3a9c0b480ff0da640dc76086e513161bda07fc05100aa058207ec68d1ac21a4430985f300260014028805509c603f411a829d0dca03fc6ab8ff50dee13a40828fc10da504160e081d3174103f62718691000a00e407e871d01fe481403881bd11d21b4a07ec0050072138c34c862b0c26004c029805100aa3b5437b80fd1fa2109436081d318161b4c0498b0a81fb138c34880fc81ff1c7445c80fd99561c5206ac0050a06035207cc0050a7a14ec37340d5800a2f2441b871880270014381801301b62f2438c81dd18ae13d423e817f046e12dc24940138e06004c3478005016200a412c87168163184c76086f680af0124216401380260d9c05882330d1e14cc7a584191d4e05a432a85ff00a6015c81b86e91fee1002058c477044614cc7a5805300a2015406a8d6305ee02c40f88409166502c66b18ea703863a2c8ee8e6480271bdc126868e800b0014058810b00261c6c02880f90db23a4c09f85d90bb636c42e5862906e242fc364854f21de325a07cc0b10026012436e810b00a6014409d809501f217646d89082816305bc102810b00a201540e8813b0bee189c711401381fa004c05886c1083e1c52058c05300ae02c42ea8653020a03fa058c0b1000b001438140b18026014c02880b10d81041620083b30e2503fe38a80fd800a1c0c08580ff0e3603f4082853100a6015c749813f0bb618a415e82931f261bdc7598405080604a462f40ff81fa22e40e5810b00a6014407f40fd8396042c07e8325020e1ca20e5c0fd03961c72083c10501fa1bfc14381070e35072e08286f70e3614c41438eb30dca423c20290128217004c360410580261b0404a8eca81fb001438181050ada1c6c029805501fa108c74985d50bba35846fd8ed503962ea4085823b0df9042e08280fd0466042a11dc56d0a623acc48987190a7e078429582191d5613a42bc8ff509c61bb20f0c1c103c1072e29886f503823acc48987190a7e072c29581e19d923a8420482931e4e137a0e5ceab095e13a42038ff520c61b8a07ec0fd0e3614c41a08eb281fb004c08286b901fa1b0c30b8b1a8217014c02a8e930baa17746fd86691daa32f437c4105800a1c0c38d8105050e01cc083c4271b2d04162b6871b0026041435c8073084e012414886fd0de6072c37a8aab0e3104160298055052e3b5430a86670e36004c4f186c50092109c14886c703961af41af86be81fb004c002805300aa1ae476a86ba816304ec07e40138e360014197921100261c0c0f080b10e521b643758299020d02c60f0870304ee004c05886e5020a1c72058c6d70dd202c4083c20f11b5041614c805300ae0ffc704919e81631ba414c8726802709dc11d85310a9e0864176801301623d5c17e40b185da08ec05882790e060784144805700a2041c5be810b16a204146cb410b80ae014415c820b16e9041e11d80b10512042a058c10704760864029805719320c745d9887518e2090c7218c1101622a2218ec0130a6208ec10c854f1eae09dc17682fd89b20ef4831401384760a240058013055a142a083c1e104760bb40e182fd0d0a0a2408388750212365a083c05300ae041c1058e4318de2a240d48c6285fb08ec17682190a9e09dc2988f5709b2418c04383bc85db08ec144900a84ef2a8c11dc27704760784029805505da0bf476a82970c26188c15d8ef3040a050436c42fd80a601547b286de85db078403986cb00a201540a0820502de31dc711427783c21b3417e86f0849b184c760410b8216365a11dcbff0a963a6411d824d04ee164402a805318da1374029805508fa120c38c91e918d6128c0ca8c6484ef135c900424d825e0e4211dc1e109ee059a0f0c1e1063a08ec43a839103c208ec43a805100ae09340968b7c849b) (q (ReplayFast.packedGroup 6 0x1e4c2798798811f023c010914a81370ad40008c9a811f141c1289175011b11dc8c785330926112c029808d0afe039c0b6814f01362c9c04784111892300c000414f829e12520b6c0e7092a0234249857f00a6112c8c7886d029f360479d40e780ca125404681e50a0e124c025914c811b112c8c78049011a039c2a7856507da14cc10d8c4881cf014c02584950ce60ad400080e70096124c029814f22120d8c8a4414f892a012477083af01cf0b84283408d811a01242168d96811b3f1c24a80490096124c046825f1b0a432c1b185071c4a44aa046c0490119015e29f8feb0372190a025c04b1bb6015c2e1404b8b86235c12b8e6506c6012a052c16912be0294416881d1bfe17f43038d610d32012442f8a5314b205ec43240a582d2257c05288731bfe17f43038d610d3201244738b1f14b205ec47840a592be05a481b85fd0bfe35846fd8623014a355c14a81b9057a012423b891d09ba44ac2748ff50f6102960b490370bfa3584052897d009201cc83e8673115d029681b86070d322964058408da08e086c2a7849680a711dc07381c11cba1d94770404180e2002200dc8170b8900260bb81b2800b001400486730012209413e88cf008223441308c3503f9002613e88cf000a092c02088d1071e053c126800511a609f4467823b0d1e17fc47483ab10d5001646a824b00e60024465823f11a6001413c84770f9a01044688bc90d1e14242ff90c8801308fc46980050f9a0104468800910d60b7c5e44009847e234c002827908ee1f3446a856d00a62304753875f02d20be41c64005849601cc46a8283047e234c46a804111a2131c35682931faa13a46b2830d04962f2434a85e709da01cc00981c70a7e01c438088c9063607dc85e8079000a02340528def062e06c40da816900363a9c05a88cf156a05b41db8008814b234c5e4868d0c9a1a5433d84c702f20f2c0528189222508fe11f88cf04fb05d413e423f847e092c46a8073050710dc464423f85062094464854f0aca0f4c46a856d049601cc03890470436125c6e0823f0c810a0e753816908ee23542b6824b00e20104468822d041e063481b82e90c0e0a4c1868579000212bc11f427d80822344261804111a211c4125807104fa209414e88d3242223542b6900709ca1f3481b86030bfa19ec30485471b7e129c14987bf061909f612580710082234413e87cd09ca3ef433a86710c0e453c188886b14ae235213ec04111a209f446984c30a6211c412580731182138c246866b0cea35843038dff10d6086452b894f1d662354149853f18020784465427d808223442388539097e3ea4460424b8092233c0ba827d11a60a0c412823b0d1e19b402488cf0082234425f847104961232141c27d11a6012446780410a8a234213ec049119e05d41e488c90092233c02088d1098622d41938043062a333c2dd8af084f3233c3e684e5008237f44684041808226ec0a688d30082012446782790f9a09f446a8b17122621aa13ec4411e9109e60a688d30082012446788b50996422431688d4808318b4039814d11a609e448987cd04a6233c5a7816900820c6c7c38824829b11f48ff84f51caa3f9c0a6876e84f321ac46a807111a62c5c4678b4f02d20e7411f85e0849b01cc12688cf116a23241aa88c084ef16ec665424d809243c2125c4e3118105ee339897c82f314ec1e8408780820ab48e18236808308ec34785ff1d4e05a411280410aaa083423a85331e72112c7394041869a00e42d5847509723a9c0bc817b049608ec34785ff02d237fc04385330ab2262c6c18765164e3624020886b1b5a2b9c2f2834f07dd092e15b8e2b010d091611d868f007219047e88b3882f705ec7534191853e186c0c8423b848a08ec02480390c3a14ec7058997113e138c4a34245946608ee30e85390a7608ec316895e847700e42b08e0b132108de0bf80f4800b00141224233800a191210ec0051eb107fe00285be80df001403741f1800a16da0c8c0051c050026002800882b300140ff408d800a1682043c475092615545a7815908ea0c0c1828ce11dfa11fc0c8808d0a660b0c0438e450307049c6a641598aaa2d3c7228303060a338477e84750a660d641258f3509ea2942044c1750112009401c920502b2140c71b868f09760b9c3ea88791aea00a43fe4159890a243a044c159007202240c192050fa907460548e370f81060e7d885c10b763c3450d8a1503462752044c15902d200e41738485030e35140444159890a315c8ff815911ca05fc0c181df03b200c41be8beb087e147c2f18cdf05ce04b428287828397013404f40cf819e23b20dec4c3094906ce272809680ab25b402a921112d506163388a42829f463c0ca821c8243343c0dd4055829e0614090818700aa21f2090c1b3024222840ddc4f70751048613181b3037a04840b48ea701ea252c4cf907f0376269426389a50a7213dc2b8855d1c261a3c34c89cb0c2618ac147901f07362152090c1b31bfe17f46fd81cb0242267a0e5cdff0c0e1a642fe8dfb036629640908982837b237c02acea702d201546ff41b3911606cc44c82af0ab906ce01c82630539061651d818482c3157434781118bfe37fc445410b90821e140888958820f17fc0854105831a13247198175036503fe86d809c81fb2aec57884a315fd03e64d7818d10b903568828ddb01f2) (ReplayFast.packedGroup 6 0x14cc2988319024202aa042c08513aa038c07f89c4810b0214081801f06ba053c03f8107017227a2083c07f0a0206bc0bc40e380fe204c28040ab9faa0e4a042c1330181007e089801f13a6030403f82ab1f3d007e081812101820214055857b0a3e394c22d801e810b00cc060842f0a6614c418380851472038c1a2833315f228dc22d8071031211aa071c0330a660c1c51c80c10a62041c22d83ea818304dc060812b015714cc183803301c602aa0bcc1a3035228544e38a0c8183040c2988a9f0181053e03f814e82af01fc28041138226040a060c12b0182055c52080b913dd055e081812b0182055c1d6807f0a6614c40bc89e9142e0f042c4896100720a720bcc1af0255055e03f8a19035e2912060c12b0182055c09289fe82af04ac03f81af024a27e2060c07f0182053e50b81af148104de0818531153d04ae081853102262a7c4e941138a621fdc1d68a98820f28b45178339139d040e03f850681cf01fc299857d02ae039a07fc07f034e06944e440e795da05fa071c353069228d2055ca3106962902042c0851f362742042c331067e273a040c5330a62040c0ba88bd132901fe04281210a6215ec2be851f1bb202ac03f8265007227fc071809d010203fc095813313ea104c52280ed16ee039a071c53104ca00e44ff857b0afa038c86d812b01ff041c4f740e39bb214cc0bc407f8af614cc2be8a2705ae00e4096807f02f2436a055c51b0a4202aa042c51b0a42376404280ab85a60b2c092814304aa01fa042c5310af614cc2be85c102fe038c18c80ab1386390c2fd808524362772055c9f70a6209942bd857d0176044c4ee812b015603fa089c533017602d44ed863d13cd041e2bd857d016a02bc4ea85fb0101038e299853102fe0e0a03fc57b0a6615f4298809d00fd02a618c89dc80ff1164089405182e20142019c03300fd023e48886048113367c8118fea80ff01fc4854033829a00ca03fc033011a2424261808900fe2fb43374089811215dc019808f011a242407180a9148605d433a860704562eb41dd8032815300cc0468909042215dc05440e380660234484857718361f02054c1751ef6290a047c089083200cc2988eb30fa90226019808d12123ef433a860702e210648a7822b0112023c4348d97051a2eb2047c4c3011d0226019808d12123ef433a860702e208ac2fc862b098610648198d97051202243ae808f836e02ec5704089883200cc819842503ae22ca019c033121224340448c9d053a08d411f851f09f623d44b287d500fe20cc482841d0d4102260198909121a01fc11d86910152041c2cf84e30ece00cc4868089011e08ec348807f020e167c48484e30d3204dc45980e310ed04de486803312120224047823b0d2201fc083859f09c614dc0c7894f052610f44594107921a338c484408f815200cc0c385970066243403f890904761a44083859e81132434019823b0d22242403f808900e2167c047810789c6352a047c90d00662424044823b0d2201fc2cf84e311f6243404781371d1a10dc1498c8f03ed023e4868033030e2424047833d04761a3c2ff803902ea0742054c90d006602a4047823b0d1a3584348890900fe01c43ea859f09c6352c47d810710f2253c48981d3052623fc60088f8820f2c5c48640a981122422047c23b0d1e00e406389088067243403f808f007208ec34786990d2217fc31580a9038e05b40249143229e1db41ad803311f621dc1b38bf7116502a60b6914300922434047823b0d1e17fc01c80a90fb21f7c39684231d4e05a40e883670f9235cc09b40a982da450c024890d011e08ec34785ff08ee012c24a81691bfe04dc08380a910d1041e047890d0476041c34740a9815201cc3a6887f086e108c0fb408f921a05b402491431066092c7538169011e0adc107845f206e18942fe8607029e182434c805306ee381a047c90d1d4e05a4125816d106614f422f85b30d66023c0258053117e0ddc79383a8811f20dc047424b921a450c419804900fe3a9c0b4876d08be16cc1ad883708f108fe4848be9053a460c11a415396620bac0a9421f804214c4104828b1761086e046895c83cb119c6ff4163843e26da090c12109ee0de2090c1210092048445c854b0aa615440b1897d22ae21240d9897882c7048445c85530a6a146c10d855f0d1e1a442ff8163108a259c49b903703ca32aa0b1c5530a6a086c2af868f0242154428d823502c610ac6ba81870fb6132c0638aef0fdd086e2a981210a36086c11a842b1aea058c88d850f030d086e0b18e3483cb05a43ed80251aea03d20b1c263024304840b181b10a6a157c34785ff0aa6001414e816d108a40dc0b4895d0caa01cc29180f509ee475c26d81b906ea2ed41d2888f0b1e259a0dac0f51da21d120b1c1630376058c51f838e82c7152c4bc81630a9615444be85ed09c624ea0d9c5190ae617b20b1c54b0aa62122090c5530a46048414e91d7117a125424981bb071e3fb427841218a96154c03988490aa225f40b181fd04c2048468789791126130c2b885b50b1906c616a804b071e0b520c4cda90ac105ee6d3844e82f33edc06d416d871e28fc0dd414f8f6a1cb43ef906b0fb1023e26384d10fb902360a78ddb011a0bbc753408d829e02347538e8b0d26023c7228d630002049c1638d4c81fb2af407e414f811e023410540e7859e)))) (q (q (ReplayFast.packedGroup 6 0x3b6c7e64009801211c457080f703d9011e0558047046a00e405480f503161de2054c047046a08ec34785ff012a119c1154047808e00cc06080e301520f22071c0c101c601244d340e3929a2bec02380550152238c3d080950276314c45282bf10b215b45d484e30bba1abc07180fb05260e5440240e395f641444a640c7803e3aca023c04712d6007c3c28c85018222641f3812112da3ae48d290050d1e05a401280ab0996031c4458eb30fd102ae060804912cd011e07180ab008e038c3c883dd0656039c193879f062a1304021817504ee2bc2073c0471ca9038e023808d1caa259c4b4921117262aac49940478152011c3c2813b0009011e021801f0152027440f80470ac60f4c19580c90b9217fc113820d0b0e297c7268a2102a5011e1958bbd1c9a038c5338d87008e3eac52340e3865600fc7828e191f2d030615980c1011a03cc3ce810b02ea1e6c071814101ce25b42b6881f18a63e64115875509ca17fc39986230b5d03ce03980c1018a03cc019809502ea438c1f140f38182035408540e7a4220302071c0a901820534470808d11be48444b6856d11ba130c2da88c4818303040548004818301cc4b580c101ce03cc090896d01c608ec3468d6101fe1e741298733129e3b9c3c840ff84761a6431586970cca108c09f8dcb0526253c767898304a61fd2079c0e304761a6431586970cca1d54110813f112e0f5c4118fd712d9039e060888b00e21e140b6896d0ada039c029900d16aa32b2073c24513162d52060c21101ce05a46ff85ff0c4603046ff85ff0c46181c34c85fd1ac209a411d80e3037625b45348ef308923e22073c0f501ce37fc2ff8623042203063d0813f168e18044b68293052a030474c40e781ea0fcc3d080e702da25b2073c13f0392261a060c55310b102a607380ff015203044b5823b0d221e6c0d8896d0ada041c3ff80f3129103fe08380c112d602a40d8896d009200a407f823b0d1e17fc124810da29e2282083c0a9020e191c060896b01ea048c5874107818225ac07a8169036225b429b80a900720582081c29309d22b6a073c0e7015203044b5823b0d1e06c44b6856d020610dc025898316f224fa081c0e7015203044b5823b0d2e19940d8896d007212ac7ea829309d219fc74e813907460f9422840e7815203044b5802901ce11b407a40e7818225ac0d8896d01ce03fe40080ed962e1f12073c447015203044b5823b0d2e19943478613036225b401c8249183a22843ce8983048a084470e8e3707ae3f5c07681cd04e503066ed80a9815225ac06080e3846a215413a8631124d030606080a900921e9c42c804b100a26241c789ad09a5030600f8049009603d42168f4b08d902a64ac8021015200cc1e98785108232140538f1b01821812062c08d12cd03062d280c4815702343ce40a980420fa40854081803e160203fc29b0426185430b86910c1a1adc75c86191305016e54a89cb09ca1f8a01dc121045a08d407a805b02d200ec81b8db1118e1d8447685b30ada03cc3e889130c1d016e116823501ea05a401d90370bfa21c402d812111d9016e109829b14d220ac46c403b8242016c01d80f502d2126c18985b280b700ec03f80f500b6315c27a81d90a01016e07a8169045a08d401d80810f5a254c03f880d0fca016c83085f480b7016c0ea4081845a00ec2c9807f845a08d43d589b9048e13dc1bc91d906ea148c10191d7132606e430888a9056216642218441134a26bc09f8f0e8077020401d80ab0406140411682350532020401d80a900fe41ac05582030ab213d418f86a9135d01fe14c853d0c42433c03f40ab8a7a442c08684e900ff08b414c80a9046a1564055831f205e01fa055c22d106e18943488d5b045a08d481788bc815308d43d588371376359c3d2403b81020a6429e855d0d161ab434686990c1218ac15d81f507420a64798807709de187c32e81ff043a00ec1184081853208b404080ab040602a441e40ab845a020414c853d0b4602a624d8559063e40bc27484c500660a6429e8a4f1edd02062638080810b083c14c853d150e0ba485984490b4e4212040c2350a7a157434786990bfe18ac040906b0369020629e855d0d3218ac3d2813b1e6101fe4d78ae31325017685988270c1613a427c401f82ae007c72280c1003e01fc05580810152024c042805d0a62486c3fb801f0a62390c73e82668153021400f807f0a6615f42988a090632390c0f74081803e17ec03f857d010207bc04285330a6202a2060c04d003d021602e801f00fe14cc2be85310302201c13340819c86007a02ec01f00fe0174042808101570da42834081803e288c0408e4514090216513805d0a6200cc0428a1f067602aa042c05d0a6200cc0428a1d068e02ae1f58a22810b007c29986a680bb14cc2988103075a00cc5138307143a13d44c7401f8a36021474c8521010a040c060805d0a3604cc12d801e810b04d4060405d8a3a02ac02e862d07aa475a02ec0ab0206007e00f83ad0182021403f85210afa14c48bc8129026a04cc16c80e3145227b402e8a9f1455017603885330a620f0c02e85890b1a0a742718dc31125038e2998531101e0a7442d40ab80fe140405584f50a2502ae060813509d210bc03f85330a4215f429880e704f607a40558039025204bc18c814b13ee27c45018a01140e0ae413540ab941a) (q (ReplayFast.packedGroup 6 0x1ec4bd4079827208ec23e8555010a0ec4090807100f622f40a386970cca126c8ff840f1d9213d4039844d07463a744bd86970cca113c22680790d1a19346b0807b0a6e3e2c6f2820123ca13bc31c865d043a0f320a3c68f0caa01ec00381c5125a0fea09cc47d169e315c225839d1c6104de2f8888e825f3404003412b80f6453c3e8407b80f604ac14e80d3046904ae11d868f025605a42ff81371bfe04bc442413780722702091c23b0d1e17fc091412b8256048411d868f0bfe1a440038be1025e04dc5428886826f08ec3488be1187504be4c5807a825701ec07a80e7851e039a091cdff1109044e07b800680f712143ed889e806f0f9475a8f4f217e050416d807b03e605ec01b84330321024629480908203175c3c4897b020215b40e7411187d20082085c0eb0215043614680808217305c0734107811a05fa082c1db0101007e00f8d9081ff007c17940fb803e35d2001c01f0005024600f809081ef007c7c040ed803e2faa073c01f196501f600f807c81ab007c0b240d3803e3ec2068c01f0589031600f91348153007c7da409f803e3172045c01f1b25022600f815c810b007c29740838f76213203bca591b720a0201ac02508ee15647538077006a0c240698e5d23fe3ebc6f6804b03b209840e540779cca009600f803300aa132c14e8235004a3ec404140258066015426580851c161a34304868f0bfe009414c8076810b015409080250066132c11a8b990ac21a3c34c86910c2618ac425893d240a27042718cab0fe605a4003828f03a6407c44a40838242212c84487b880ef3b3478c80af1745009602a80330996009404183e7213e01da041c01f00aa08d47d8829c80ef156c3e5868f0cda17fc86e82fb092101be858880c80ab009401983e7008e048402186990c561a34304868f0bfe00144228ecd1e6202bc78c4047824225ea021ceb90fa5009640382590066009402380f502d201541f0885d008616ca02ac0f502d206c412c80551f0e218a02ac0f502d2096475c868f0bfe40dc422404784b2011c0d8897a808f009412c855904ca248c75c868d1ac21564019830707ea3494023846a804b007c1458581004a05a412c8559108a214c2d94047803e0a3410488211966001a021c4d1006500f6732850702620d8c1b2863a804711dc2258ea71cca37b41848f0d0416141c1b2809e800f001c0468023007a237c01e802300aa00cc021806f1052001c12f81051e522382011c007004201541f68055000e011c215828d00de022c0a38023006621044ac8043014e2a0c26780c480bb010c019405580ba001c02a83e91b0a015400383e90042441412f405580de210403b806f12ce0cac02a8959226e160c22281ab041e011c0538ab90526035c0ba8c2502fe01fe104817c80ef00f4002406f807a00146ed8006807b01bc03f8077007a1394223856d00e2412203fc06f00fe001c0a68007008e10ac03b817709ca021404183e90066437c4b44083807a01dc023842b0106001c7bf8840810b007c02386750c0e37fc763888a810702a481c407f810601de03b808500fe0fb406a800680ef01fc03b408580fe021403bc03d00ee2102042cf7f000d01fe3f4800723da011a03bc0730532001c6e786230bfe0234717896680df259c02ec08d000d016e0b7820503ce35da003c007007b04844b6400792d6001c01e805b038e45bc42a805d114201bc65f89a480df25ac01e80e7000e016c0e3916f00ba2154450821311be0a6462b81b900fe09b202ec01f01ce00f4023896b000e016c0e3916f11be215414c91830109016e00f803d12d6039c003804700ba3ec402d88df10aa267c14c807680b7016c02e80e7000e011c7e3912b1fda09841ce8819032a228c00e405b80ba016c0374085933e01de746898280df00f44b580e7000e237c414839d197e238202ec03d22de200202dc29712d614dc023805b1c6e3fcc2d181690709016e07380070b0609a415a805b00ba131c4b5405d803e00f44b580e7000e011c40189a510ae3ec42a489a104c202140d28d3480b70a5c108803d12d6001c62b81b92272371430981690c463a9c7108855033a017201ec01f12d6001c023829d1f62460c076801f007a001c4b5848501ce011c14e8fb100b614dc90281771bfa132c04480331376238201ec01f12d6039c0038047053a10ac8c1881910de410c81c83d30151001e4b5823b0d3218ac3468d610d2a19ec3478613007208b429b80e7008e03ac03780fb01ee1f3c36a87c5178e38841808f8903ea01dc1d0803d03e217ac2e7800702aa03448bb40f792d608ec03780fb22de092407b40fb803e011c037896b04761a3c2b6918300e245bc02d864081ef1a3c2ff810d100101be073800500de03dc44581bf008e0a3c4b580390a6e07040cd894e80df25ac11d86990c561a346b086950cf61a3c30985ff007208b429b804701d601bc5e38e2106023e2403b820303ea0e8401e81b922fa3342037c0e7000900f614b913904e2145410b821501a2174c6f9865d02b201bc277803d095103de4b5823b0d1e011c75381691f8e0442079ce0b0d3218ac3468d611fe62f1c7c48e21060207ec03b83a10bd5039e4b580e7067a096401c81b112da036c0b48e371115039e4b38ea700964582071c01f2305030610c82ad0157036464c40a9853217f42ff8d610c46) (ReplayFast.packedGroup 6 0x153c73a856480970bec01940438472179402180bb015e29cc0d08a74808716a40d68ba6802b0054006830e806f05fc11c819f040e00d653081a7179500be02c802f000228fc04f8059005e00040258293005a00d40ba8036806b012c01682930142074c0e08c57010a0164017800108e20a1c0258293160a01ec038820d0432010c01a806d1ae1016651f81c100960a4c029802d02d200dc000809f00b100de2b6851100f200dc30081d3010d01660188001005a001462b80850a7e11c40b480710d3e401c2bc8d7b1ac201842748c011d56001c29581d300b21eba021c00700ee010c0368678814301cc0028cad0045012e0968b67050e03b4071804906fa23944e6402d8412012c0be82a7051602040168b0904ca02fa025c02d16120a2c35581dd041216f4066402da366012c0ee828b010210640b4802d010a0704000807508e2130c803809f89c600f2016c28b0412012c0f581e9005a3fa404f824e800300044bc409f8002042a04dc00105e901b6000806c81130004137408780020b42042c00112f901f6000831880f700048ab4079800226b203bc001130901d600088b080df000481540638002486a02ac0011e79010e000905a807b000449d403b80021dfa01cc0010fe100de00088f2806b0004433403180022602014c0011125009e0008762804b00043d9402380021e32009c0df000d000600980b1004e048403c800120e61a3c2ff80131d4e05a471b80250079000600980010072131c0258022804f004c75381690242009401d40238002004c03c80271d4e3c342ac8261003a048489581d9004a0ad44188d09034a3482009c0270002004c10480f701b6093c03180310286166a009c04300f201ec0148007006a01cc21a80130072131c307863510c1004e0148007006a010c039843500f636ac29b8025024222ac03c90731fbe384c7ea868f0d2a1a3442d82010bfe1934116803710e223ac38488c71c6e38740b9801302d6008c31c4037824201e483986990c561a5c33285a51fbe0a5c01b40438002034c0134035800200a403d8121004e254c06989b1038a001c20e812100f623b44cb814103ed00a601380e70001008e21083d7238a42f41c08387074e08cc1da8473062e0b92000c0230002048403c807b00520c4c57440298052008c012807900f600d402188a904220a6c46d880711d5010e01a8d07005100d60118001004a01e403d881b23f221842638e368053008c0008121004a01e403d880d07fa2022011c0270446008c000c121004a08ec34785ff005211dc24a839909c21374000816909d20a4c535913e8053009403d888f024208ec3478807029617fc095823b0d3218ac34785ff007201ec8bd86db010900960908025004e3f1c6a74025804a00a403c8559006a201c0bf82610086144c62d4043804a00d440385590052009c130817f00f2010c29685270152316a021c289160900d60128807041600960148025004e0a2403c807b0ab207040cc80d3006a0824582826103a614ac00e8007095e3aac07c8d811b3613a427e80d900ee0dac13f83d3052622b44cb403583823adc03a81d3049d00a60138289013e009c1448219005201e42ac803500aa144c0e1806f085203848e1811f0526010c2178335114e37d47378abe80df01ec0138035043200a40e28043052602aa021c23b0d3218ac03d84ab0085015611d86990c5601ec0148219004e0a2413d82930fda42c40024035851207048054025804e00d40608024808701bc4764035a286009e013803501ea05a40248053008601542638bc91c6e1a3c03985ff007b03c401e8ec509d235e444440558086009c01a805301ea01e40b48055007238dc448405580960292021c035004e014c0b680f502d200ee03c913f0c0e1a645e4897e804f048403c807b00fa009c4c9884d098e09d2013c07b00fa015401a803b051601e402180ed01ea093c013808707a60282043c0f502d201ec7c38844808700d401d807d00f615642c4897b008606ac34b84371af23a34332810280fb00ec11d868f0bfe00a403d81e5111d00ee03d803b010e01f44bd4087810e08ea042cdff02d603ca03ec03b006a253c14982870432070411d86990c561a346b0807b00f2174453584ab09d231cc57682030576236406781e1010100ee03d803b108900f6000829314d613a41d44035846e03d402480dd010a05bc5498071006a08ec34786910bfe0894288835b024500d62368c9b08ee01e4745816d0ab200d42ab849300023cd404d8089080e01f4068803c81e340dc6ff881481bb02140b780dd026e08ec34786990d2217fc31582250a220124038835b118242c414980f0826f0374011c55904c201e401140dd9ac60a8c000408580f2021426387ee810b03d40b4807902da41cc34785ff0c9e08aa03cc07b027201e402a89bb010a04e40bf813900f6048403c85590b12010c34c862b01b603d462b84f50646057c23784b50a4a03741ab885b1b9e233a043c07b12f6001409b878880f301e410c89a9010b04e462b815309ea02047928ac501ea10a4191407980f2155409c808513760f140bf80e301e902162aa847d010a47fc2058eb1076208ec0388147010e26a203cc0790aaa24840a78c5682a7077c14780f4829f034c07681df01e901e603c8073027201ec0a7843712b9053e09081390297))) (q (ReplayFast.packedGroup 6 0x40078019002a001c088807100420f4c08d400f80020044104808d045e003c00a856d000e0444038803904ba257441f87e7090e134a00cc001000e044403940118002008408e8010802b00040908007022201cc001803904ba212c3c780c312c5004600880010072097422a40118002001c08880710072000c04e802107a6004416980730242023410480370b2a2e6c1e7922080230004003811100e2000c04e802107a603bc03981210a022e6c28384e907460a8491040078002001c010807b07d9001e000808d045e0004003817f00060274010800f0062038406e8a611cea2f5a007c17f000602745078bdd00963d44020864e800f000401c817f0006027412e8021045e001c6c3830b001e2f743448f51016e193a007c0010072000c04e825d0062064c0194007800602745e980311991000e06a8001000600e4046805102fe008412e8463021a044c27f8e75000e14040cc8035058e3ff40848cfd09b6059c2958c98800f000401c8021000613fc73a808d00a205fc12e8093000e0b4c22a8043000200e412e80d6800f1404001c00100720234028817f051a0974001801104060b4c163800f08c6115406c827f00f206e410680730fb6001c04981171c8605440998042800f08bc11480070c061fbc0c287ec801f01cc000800f051a00e4008808105a60234028817f04ba005408a8069001a064c06b8042802b000401c80110226007c00782d300060234028817f024200f400a8018803f0004010803904ba158c00f4015800200e4046805102fe008412e8563002a03147aa8193188a010a00cc001004200e412e8563147a01741b6809901fe00640a8400f8002008401c801102260b4c0018121007a097472185fb1b0e2a040228099001e33f451283f9015e0dfc01d8ca08023141c001c00100720234028817f0042097473a84fd019a044c0cc84b100060bc40088d5c80a30004046803911ae018410480490c7a014403f82c902622a42028c001007209746f840498002082401c88d700c209744808118807b00f408980490ade000404680710fb6134c3f04049800200e412e8838807b048446b91b101160e8c27480a1000201c401c825d00420f4c0398839127a150c21a909a807300046ed8029007200f44fd868903fa00a40cc403d8002014401c809d024200f408880731bb601245fc84370f1e030c42540498002376c0148039013a00f40888073025206645de813d0091014612b800100a200e404e87e702de041c5e740518072488201ec04d0079012601480390e7e07f43c5403d80ba299a01dc03b00e610d44b1403b886201ca01cc0011bb6159c06b85350002095c794808d033205fc01c895f03fa020c0818cc4807300047948199003a095c046817f007247e466287db108e2114250849f037900e60bf80a7045e307a01ac19f006718fc01a4031800203940468f50804b35f40198acf00660094695402d81523262014cf29000100960768d2680470f640394017811a0002003ce4f045100060008025005a005c0388023000e014c0144023800200b40358001005a026c0444017800200b409080250092012c03e8017000e00c42b6811e802f005c06a8000802f0124000802d00fa012c0908075004a047a000c0050242000400380290062084414b801711b600e200bc12100620a5c012838b01a601c2000c01700de00e4011803d00e6048401880490076000201ec025024200c42b686410c462fda00bc06f0242009400b8075006200a417f8022807700f401c800500a2008a013c18d104d0096012803d09ce00e2012c06700ae00ec0b48027004a04840248211044a17fc3118031168e01ca013c02d000900960168055004a01b40134025804a015e753803b813e0002012c12102d2021c01d802509c6000423b839d1b8a015c042408780aa01b605080fa80ab00b400b8029024200c400b803d00aa138c0008049073a3a9c039808502d2371c6004067802e00a2029c1230bc100ce01980e901ea2b42019c0f915ad00be0178acd01e6348a017c03301e22b3a015c087018d005e017805300da0a1c0e081f904fe005c09580c0802f0a1c0f180810162019c0078cfc80272d142fe401180220342003c06d0072001c2b780e31a9e004c0388001032e0212009c121006201b401c80070ade038c6a791ff00e201cc0008375086a13940bb8579220e3232003c0a9014202941448163000e00ac5888017026a004a003c0a1051204a409391cd000d029605280bf019d01b614481c1005e4482031c47100da18ca027cbfb00c62fc46be8bf301d2013c533406381be0c9c5f9404b81aa018c03d80d500923d440728d5102fe3d441838cc9009616c2095c8e519f9018e0888062824705bc01c411f80de3e62085c437041e029c62c41038986213207cc0f31a6103de1f8839f0acd007e00f8cfc80670cb401940f5866e00ca079c339006503c61a2803281db0d4401940e9867e00ca073c4c900650396267803281c30d0c01940df866200ca06ec34b0065036e1ee803281a30fdc1de40078826001a067c415000d03060728006817f0dec00340b18812001a055c403000d02a60708006814b0ee400340a18852001a043c427000d01ee10f802c80f30a140744015811a005203bc5471b7d01b62bb906e80c3018473a802080c301341b4914a80b3) (q (ReplayFast.packedGroup 6 0x15b44bb800302ea039402e81b70fde001c04b84e31271001e0368001083a24e2001c0010062014a000c005000e002c0018025002e002402381c70a7e000403981410022275c0154009802e002409080070016000c0698f510f5a00044c58759052e004c6e9400781d6001a005c00b0006005c010400b8006002c00b804680170004002800b041e0a64013400b8006002c00c800d002e1f6a00cc003002e12f2006c005000214fc2b68feb002e1fb4422888f040a0a2410c81450066016a005c017126d000e2428005003a15b429f8001098605d47f5800b0fb6000c01680e30019002e002801d000214fc0ba8feb098600a424d801f000e006400d877500720a1c00584e3054a0f7a00fc005003a000429f81751fd6130c014802f09c6007c4c58884805f05d4261802e8067107409740038986001400187c2803b05d4261801d000a121401981210fb61fcc2f6802d036e212c01c803d00b900ce2618175024224f4271802f81a600b6038805e803b048400e40298002063414c8ff5104e1acc28a862e803b001c3c7400f8432003a006c00d0039006e0038750800706dc57080bb00c500060048005093613a427f8001005a00d4019800318e6065407e802f003600a40938037093e127461680b5191100de274803318f20504039402d801213a427f800109360c9c073803f00ba03f457e802d0b0a2b7a01ad1e909b61204194402f89d2140424d85830526161467c81330132024426d84dd01560412001c4e90005002e11e800a805b090400540298486002a012c03900110076003872e80130024005400d8016071c00b817f0092007401e800d013a01740128171097900960268a60803b003404e8071006a005c01281c7040e0072012c1c702fe05bc5db401d806a071c0bf89df176e01042728f98802b0144005400d808600c44fd8017040a071c7a88d5109863ef433a862b0bd237e2005c015002e00340568fb7001600a40cc8ca4801f326401680cb05c500360148005001a00940398071001e00744af810b006d003e00783d3005e15b400f8f02804b00340398025005e00de025801d12fd00be090884a804b10dc4af883f003b06340cc801c801b00a4012802f001a02741cb812715e500be007800d005e1a244fd803b12aa07f2017c00f00760134006809d004a060c5f74025801e003404e803b0242013c5cd86890532010a006c00f00760134071800f00760484006845b08ca0094017804500ba353456a8a791ffa0f1c1908ace805f048401b800f00762b2c68d80dd1a410096007846500aa3532006c00d001e00ec07b8024801b0034007803b005e03dc1934055801e00ec8d44053800e1e2a028c0490079000602c80008007000c818404b9e560002024c00302b5011600182dc8087000c5244041800624a201fc065000100f681e800080770fa400040398a9e000201bc003056900d60018148806744140004031829a0002015c001011a1e243f680a11dc5007e000808d003e2112010c0070f110066003873e80230f4c2b28000800b000c002400d8002003456880a300210036006801581460002006ce45008a330c0068d310326068400e4011800600fc00c8c950022052401080151a150086001800104163b8c092810f0e95004600881250e95006601f80bb1c1a383c5fa4015807e41e40d48df119850046000801107d23d0c02e8ad080230004697856900222fd47078c37017217ec5684011817a02cc64a8125186d003e6c280008013000c12f40078022001c004801500e601c40018001000a2b8c09f81c9102a15b404688452212003c293858b0f71005609080071096002403980c3002100260008003000e4844004884b0022001400a830d011a0e24023897f03662c1c1d9802b0fe5005600080032422212c00a8077071225fa00ac0010c1617fc717808d008d00260048003057e0012004c00100060014003808d0712211442384c300121ee400c8015003f138c41c40198002023442285770832306c06388148013130c2b68008800f000c000802100e6484400f8011000a0234882813b01b601740038019008e3d44019843b019200ac2e481010fd900660018001220a001409d8011012a0062003c001004201cc882808d24220044018803300322e6c0038b208067000c00280471ea2314c4474031800600040108073220a0234908801f0022001410c8031008e3d4406d805d019215042e485c70bae04046b08bfd0fda17bc6e44031804201cc000910501ca02344c5817502fe019466b40218062000c0008005040604fc00f854f004219842b283d3202a114a010c0030002001409f85ff0a9e02342b2802107a6198c2e58c968063000c002813f0582188c31486650bfe005c010c011004232f4023402182ea11ea00fc0030002005c0388011000a04ec04a84b3220a00660ba80db00ba173411540118022109449840118022086c00040158ada19ba008c0012422258c2b68175012a26f47cc400fa0ae4342003c003000a3bcc15486228007000401083d300720974003811100e2003c001820f011a00441128073002a180c2ff86711b822574247846312bd000e0018011800205a40468049045d000e000803904ba000c3448007022208ac03980150e7e023c41f400f8002000c01c825d00220234104822f001e08ac81b8688801f) (ReplayFast.packedGroup 1 0x310002000c00a800712be008c038800500a601cc0a085ad02163bb444888470526003a003c001024225fa001c01700620014000812112fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23608 : (runProg 6 (evenMask 217) (s23608,get4 s23608 0) p23608).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h26 h28 h30 h42 h64 h76 h79 h84 h90 h102 h106 h107 h116 h117 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s23608 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5286,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1149 7),Z6354,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2320,Z7153,Z2320,Z2320⟩,Z3566⟩,⟨⟨(R u1 Z398 1),Z5526,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1498 u125 125),Z6760,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7407,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3824⟩,⟨⟨(R Z678 u30 30),(R Z5662 u102 102),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R Z1738 u42 42),Z6884,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R Z7628 u116 116),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩,(R (R Z4429 u42 42) u106 106)⟩,⟨⟨(R Z913 u84 84),(R (R Z5788 u42 42) u106 106),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1927,Z7010,Z1927,Z1927⟩,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z5011 u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5431,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u121 Z1280 121),(R Z6550 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 Z2362 62),Z7206,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3614⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z5560,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1580,Z6795,Z1580,Z1580⟩,⟨Z2623,Z7476,Z2623,Z2623⟩,Z3874⟩,⟨⟨Z704,Z5686,Z704,Z704⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),Z6900,(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,⟨(R u121 Z2953 121),(R (R Z7739 u28 28) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4595 u107 107)⟩,⟨⟨(R u20 Z974 20),Z5818,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u7 Z1997 7),Z7042,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3326,Z5034⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R (R Z5465 u42 42) u106 106),(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1372,(R Z6694 u116 116),Z1372,Z1372⟩,⟨(R u79 Z2437 79),Z7267,(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3661⟩,⟨⟨(R u12 Z564 12),(R (R (R Z5598 u42 42) u102 102) u106 106),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6830,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2669,(R Z7522 u28 28),Z2669,Z2669⟩,(R (R Z4083 u42 42) u106 106)⟩,⟨⟨(R u12 Z777 12),(R (R Z5719 u102 102) u107 107),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1829,Z6929,Z1829,Z1829⟩,⟨(R u57 Z3030 57),(R Z7810 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4957 u107 107)⟩,⟨⟨(R u117 Z1058 117),Z5970,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2196,Z7074,Z2196,Z2196⟩,Z3425,Z5223⟩⟩,⟨⟨⟨Z270,Z5494,Z270,Z270⟩,⟨(R (R Z1442 u84 84) u90 90),Z6734,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2493,Z7303,Z2493,Z2493⟩,Z3759⟩,⟨⟨Z635,Z5627,Z635,Z635⟩,⟨(R u1 Z1666 1),Z6856,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7585,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z4315⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5759 u42 42) u106 106) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1853,Z6964,Z1853,Z1853⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),Z4985⟩,⟨⟨Z1108,(R Z6130 u28 28),Z1108,Z1108⟩,⟨Z2259,Z7096,Z2259,Z2259⟩,Z3503,(R (R (R Z5258 u42 42) u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5298,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u120 Z1223 120),Z6386,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2330,Z7163,Z2330,Z2330⟩,Z3572⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5542 u42 42) u106 106) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1536 126),Z6773,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2576,Z7416,Z2576,Z2576⟩,Z3837⟩,⟨⟨Z685,(R (R Z5666 u42 42) u106 106),Z685,Z685⟩,⟨(R (R Z1760 u102 102) u106 106),Z6888,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u57 Z2938 57),(R Z7688 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4445⟩,⟨⟨Z917,(R Z5795 u107 107),Z917,Z917⟩,⟨Z1937,Z7021,Z1937,Z1937⟩,(R Z3233 u64 64),(R (R Z5015 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5435,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z6574,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u126 Z2384 126),Z7216,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3618⟩,⟨⟨(R Z519 u15 15),Z5572,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1586,Z6803,Z1586,Z1586⟩,⟨Z2637,(R Z7484 u116 116),Z2637,Z2637⟩,Z3878⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5696,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),Z6911,(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨(R u121 Z2961 121),(R Z7750 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4671⟩,⟨⟨(R u20 Z982 20),Z5827,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2052,Z7054,Z2052,Z2052⟩,Z3341,Z5041⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R Z5471 u42 42) u106 106),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1377,Z6715,Z1377,Z1377⟩,⟨Z2461,Z7278,Z2461,Z2461⟩,Z3690⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R (R Z5608 u42 42) u106 106) u107 107),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1638,(R Z6837 u116 116),Z1638,Z1638⟩,⟨(R u20 Z2676 20),(R Z7544 u116 116),(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z4195⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R Z5725 u102 102),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨Z1833,(R Z6936 u28 28),Z1833,Z1833⟩,⟨(R u57 Z3034 57),Z7827,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4965⟩,⟨⟨Z1077,Z5986,Z1077,Z1077⟩,⟨Z2209,(R Z7080 u116 116),Z2209,Z2209⟩,Z3433,Z5235⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z5509,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1447,Z6741,Z1447,Z1447⟩,⟨(R Z2503 u128 128),Z7323,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3764⟩,⟨⟨(R Z650 u69 69),Z5637,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u65 Z1692 65),(R Z6861 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2825,(R Z7590 u28 28),Z2825,Z2825⟩,Z4339⟩,⟨⟨Z864,(R (R Z5763 u42 42) u106 106),Z864,Z864⟩,⟨Z1862,Z6970,Z1862,Z1862⟩,(R Z3120 u128 128),(R (R Z4992 u42 42) u106 106)⟩,⟨⟨(R Z1124 u118 118),Z6190,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2285,Z7114,Z2285,Z2285⟩,Z3515,(R (R Z5269 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5312,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z6410 u28 28),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R Z2342 u125 125),Z7182,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3589⟩,⟨⟨Z436,(R (R Z5546 u42 42) u106 106),Z436,Z436⟩,⟨(R Z1547 u90 90),Z6782,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2586 u58 58),(R Z7442 u116 116),(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3860⟩,⟨⟨Z692,(R Z5672 u107 107),Z692,Z692⟩,⟨(R (R Z1764 u102 102) u106 106),Z6892,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u57 Z2944 57),Z7701,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4531 u102 102)⟩,⟨⟨Z958,(R Z5801 u107 107),Z958,Z958⟩,⟨(R u7 Z1984 7),Z7026,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3257,(R Z5021 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5443 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1362 u28 28),Z6614,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2402,(R Z7225 u116 116),Z2402,Z2402⟩,Z3633⟩,⟨⟨(R u12 Z548 12),Z5586,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u79 Z1595 79),Z6809,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2658,Z7492,Z2658,Z2658⟩,Z3882⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R (R (R (R Z5708 u42 42) u102 102) u106 106) u107 107),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1821,Z6919,Z1821,Z1821⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7761 u28 28) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4928 u107 107)⟩,⟨⟨(R (R u20 Z992 20) u28 28),Z5842,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z2083,Z7061,Z2083,Z2083⟩,Z3376,Z5050⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5479 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1388,Z6723,Z1388,Z1388⟩,⟨(R Z2479 u64 64),(R Z7290 u116 116),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3722⟩,⟨⟨(R Z621 u15 15),(R (R Z5612 u42 42) u106 106),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1646,(R Z6843 u28 28),Z1646,Z1646⟩,⟨(R u20 Z2686 20),(R Z7559 u116 116),(R u20 Z2686 20),(R u20 Z2686 20)⟩,(R Z4211 u102 102)⟩,⟨⟨(R u1 Z825 1),(R Z5738 u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1837,Z6940,Z1837,Z1837⟩,⟨(R u121 Z3055 121),(R Z7844 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R Z4969 u42 42) u106 106)⟩,⟨⟨(R Z1097 u30 30),Z6002,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2214,Z7086,Z2214,Z2214⟩,Z3446,Z5241⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5515,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1471 u30 30),Z6749,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u57 Z2509 57),(R Z7356 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3780⟩,⟨⟨Z657,Z5646,Z657,Z657⟩,⟨(R u65 Z1700 65),(R Z6867 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z7594 u28 28),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩,Z4371⟩,⟨⟨(R u20 Z877 20),(R (R Z5769 u42 42) u106 106),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1869 u116 116),Z6979,(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R u62 (R u57 Z3131 57) 62),Z4997⟩,⟨⟨(R u7 Z1132 7),Z6238,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z7129 u28 28),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,Z3525,(R (R Z5275 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5423,Z35,Z35⟩,⟨(R u121 Z1274 121),Z6522,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2348,Z7193,Z2348,Z2348⟩,Z3610⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5552 u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1560,Z6788,Z1560,Z1560⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z7450 u28 28),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3864⟩,⟨⟨Z700,(R Z5678 u107 107),Z700,Z700⟩,⟨Z1787,Z6896,Z1787,Z1787⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7728 u116 116),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,(R (R Z4571 u42 42) u106 106)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z5809 u107 107),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R u7 Z1992 7),Z7037,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z3261 u125 125) u128 128),(R Z5028 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5454 u42 42) u102 102) u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1366 u28 28),Z6638,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2409,(R Z7253 u28 28),Z2409,Z2409⟩,Z3647⟩,⟨⟨(R u12 Z555 12),Z5590,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1614,Z6815,Z1614,Z1614⟩,⟨(R Z2663 u116 116),(R Z7499 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4067⟩,⟨⟨Z758,(R (R (R Z5712 u42 42) u102 102) u106 106),Z758,Z758⟩,⟨Z1825,Z6924,Z1825,Z1825⟩,⟨(R u57 Z3020 57),(R Z7792 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4936⟩,⟨⟨Z1023,Z5856,Z1023,Z1023⟩,⟨(R u121 Z2126 121),Z7069,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3385,(R (R Z5212 u42 42) u106 106)⟩⟩,⟨⟨⟨Z247,Z5486,Z247,Z247⟩,⟨Z1392,(R Z6729 u116 116),Z1392,Z1392⟩,⟨Z2484,Z7298,Z2484,Z2484⟩,Z3739⟩,⟨⟨(R u79 Z628 79),(R Z5619 u107 107),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R Z1656 u128 128),Z6849,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u117 Z2764 117),(R Z7578 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z4227⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5753 u42 42) u106 106) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1846,Z6953,Z1846,Z1846⟩,Z3071,Z4973⟩,⟨⟨Z1103,(R Z6062 u28 28),Z1103,Z1103⟩,⟨(R u12 Z2249 12),Z7091,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3454,Z5251⟩⟩,⟨⟨⟨(R u7 Z343 7),(R (R Z5522 u42 42) u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1487,(R Z6754 u28 28),Z1487,Z1487⟩,⟨(R u121 Z2541 121),Z7398,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3787⟩,⟨⟨(R Z673 u30 30),(R Z5655 u102 102),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1712,(R Z6876 u116 116),Z1712,Z1712⟩,⟨(R u120 Z2856 120),Z7615,(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R Z4387 u107 107)⟩,⟨⟨Z897,(R (R Z5777 u42 42) u106 106),Z897,Z897⟩,⟨(R Z1897 u53 53),(R Z6997 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z5004 u102 102)⟩,⟨⟨(R u7 Z1143 7),Z6306,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2310,(R Z7134 u28 28),Z2310,Z2310⟩,Z3534,(R Z5279 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5287,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1182,Z6358,Z1182,Z1182⟩,⟨Z2323,(R Z7156 u116 116),Z2323,Z2323⟩,Z3568⟩,⟨⟨(R u65 Z415 65),Z5531,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1499 u125 125),(R Z6762 u116 116),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7409 u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3825⟩,⟨⟨Z680,(R (R (R Z5663 u42 42) u106 106) u107 107),Z680,Z680⟩,⟨Z1741,Z6885,Z1741,Z1741⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z7630 u116 116),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩,(R (R Z4431 u42 42) u106 106)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5790 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1928,Z7016,Z1928,Z1928⟩,Z3211,(R (R (R Z5012 u42 42) u106 106) u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5432 u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1282 u90 90),(R Z6554 u28 28),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u62 Z2364 62),Z7211,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3615⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),Z5561,(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R u79 Z1582 79),(R Z6796 u28 28),(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨Z2632,Z7480,Z2632,Z2632⟩,Z3875⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5687,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R (R Z1814 u67 67) u103 103),Z6905,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u121 Z2955 121),(R Z7741 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4619 u107 107)⟩,⟨⟨(R u20 Z976 20),Z5821,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2030,(R Z7043 u28 28),Z2030,Z2030⟩,Z3333,Z5035⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R (R Z5466 u42 42) u106 106),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1373,Z6699,Z1373,Z1373⟩,⟨(R u79 Z2443 79),Z7273,(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3663⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R Z5599 u102 102) u107 107),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1633,Z6832,Z1633,Z1633⟩,⟨(R u20 Z2670 20),(R Z7526 u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩,(R Z4087 u107 107)⟩,⟨⟨(R u79 Z787 79),(R (R Z5720 u102 102) u107 107),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1830,Z6931,Z1830,Z1830⟩,⟨(R u57 Z3031 57),(R Z7813 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4959⟩,⟨⟨(R u117 Z1067 117),Z5974,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2198,Z7075,Z2198,Z2198⟩,Z3427,(R (R Z5225 u42 42) u106 106)⟩⟩,⟨⟨⟨Z290,Z5498,Z290,Z290⟩,⟨(R (R Z1443 u76 76) u90 90),Z6735,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2495,Z7314,Z2495,Z2495⟩,Z3760⟩,⟨⟨(R u79 Z638 79),Z5630,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u1 Z1672 1),Z6857,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2789 62),(R Z7586 u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z4327 u102 102)⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5760 u42 42) u106 106) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1855,Z6965,Z1855,Z1855⟩,Z3107,Z4989⟩,⟨⟨Z1110,Z6155,Z1110,Z1110⟩,⟨(R u12 Z2260 12),(R Z7097 u28 28),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3508,(R Z5260 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5301,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1229 u72 72) u84 84) u87 87),Z6390,(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨Z2332,(R Z7165 u116 116),Z2332,Z2332⟩,Z3574⟩,⟨⟨(R u65 Z427 65),(R (R Z5543 u42 42) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 Z1541 126),(R Z6777 u116 116),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2581 u58 58),Z7419,(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3854⟩,⟨⟨Z687,(R (R Z5667 u42 42) u106 106),Z687,Z687⟩,⟨(R Z1761 u102 102),Z6889,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u57 Z2939 57),(R Z7692 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z4515 u42 42) u102 102) u106 106)⟩,⟨⟨(R u20 Z919 20),(R Z5796 u107 107),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1940,Z7023,Z1940,Z1940⟩,(R Z3234 u64 64),(R (R Z5016 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5437,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z6586,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2390 126),(R Z7217 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3619⟩,⟨⟨(R u79 Z531 79),Z5576,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u79 Z1589 79),(R Z6804 u116 116),(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨Z2652,(R Z7488 u116 116),Z2652,Z2652⟩,Z3879⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5697,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1818,Z6912,Z1818,Z1818⟩,⟨(R u121 Z2962 121),(R (R Z7752 u28 28) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4691⟩,⟨⟨(R u20 Z983 20),Z5831,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z2053 u56 56),Z7055,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3372,Z5042⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z5472 u42 42) u106 106),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1378,Z6716,Z1378,Z1378⟩,⟨Z2463,(R Z7285 u116 116),Z2463,Z2463⟩,Z3696⟩,⟨⟨Z599,(R (R Z5609 u42 42) u106 106),Z599,Z599⟩,⟨Z1640,(R Z6839 u28 28),Z1640,Z1640⟩,⟨Z2680,Z7548,Z2680,Z2680⟩,Z4199⟩,⟨⟨(R u1 Z814 1),(R Z5726 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1834,Z6937,Z1834,Z1834⟩,⟨(R u121 Z3045 121),(R Z7828 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4966⟩,⟨⟨Z1079,(R Z5990 u28 28),Z1079,Z1079⟩,⟨Z2210,Z7082,Z2210,Z2210⟩,Z3434,(R Z5236 u102 102)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z5511 u42 42) u106 106),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1461,Z6743,Z1461,Z1461⟩,⟨(R Z2504 u128 128),Z7336,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3775⟩,⟨⟨Z652,Z5638,Z652,Z652⟩,⟨(R u65 Z1694 65),Z6863,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2842,(R Z7591 u28 28),Z2842,Z2842⟩,Z4343⟩,⟨⟨(R u26 (R u20 Z866 20) 26),(R (R Z5766 u42 42) u106 106),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨(R Z1865 u116 116),Z6973,(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R (R Z3123 u116 116) u128 128),(R Z4993 u107 107)⟩,⟨⟨(R Z1126 u118 118),(R Z6194 u28 28),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R Z2289 u106 106) u107 107),Z7124,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,Z3519,(R (R Z5270 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5419,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1248 57),Z6435,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2344 u125 125),Z7189,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3591⟩,⟨⟨Z440,(R (R Z5549 u42 42) u106 106),Z440,Z440⟩,⟨Z1553,(R Z6783 u28 28),Z1553,Z1553⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z7444 u28 28),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3861⟩,⟨⟨Z693,(R Z5673 u107 107),Z693,Z693⟩,⟨Z1765,Z6893,Z1765,Z1765⟩,⟨(R u57 Z2945 57),(R Z7703 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4555 u42 42) u106 106) u107 107)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z5802 u107 107),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u7 Z1986 7),(R Z7032 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z3258 u125 125) u128 128),(R Z5022 u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5444 u42 42) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1363 u28 28),Z6615,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2403,Z7244,Z2403,Z2403⟩,Z3635⟩,⟨⟨(R u12 Z550 12),(R Z5587 u102 102),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u79 Z1598 79),Z6811,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R Z2660 u116 116),Z7496,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3883⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R (R (R Z5709 u42 42) u102 102) u106 106),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1822,Z6920,Z1822,Z1822⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7763 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4929⟩,⟨⟨(R (R u20 Z994 20) u28 28),Z5846,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u57 Z2095 57),Z7062,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3378,Z5056⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5480 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1389,Z6724,Z1389,Z1389⟩,⟨(R Z2480 u64 64),Z7293,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3733⟩,⟨⟨(R Z623 u15 15),(R (R Z5615 u42 42) u106 106),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1649,(R Z6844 u28 28),Z1649,Z1649⟩,⟨(R Z2687 u56 56),Z7561,(R Z2687 u56 56),(R Z2687 u56 56)⟩,(R (R Z4215 u42 42) u106 106)⟩,⟨⟨(R u1 Z827 1),(R Z5742 u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1838,Z6941,Z1838,Z1838⟩,⟨(R u121 Z3057 121),(R Z7852 u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4970 u107 107)⟩,⟨⟨(R Z1098 u30 30),Z6014,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2242,Z7087,Z2242,Z2242⟩,Z3447,(R Z5247 u102 102)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5516,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1472 u30 30),Z6750,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 Z2521 57),Z7363,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3782⟩,⟨⟨Z663,Z5652,Z663,Z663⟩,⟨(R u65 Z1701 65),Z6868,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2850 u56 56),(R (R Z7595 u28 28) u116 116),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z4375⟩,⟨⟨(R u26 (R u20 Z878 20) 26),(R (R Z5772 u42 42) u106 106),(R u26 (R u20 Z878 20) 26),(R u26 (R u20 Z878 20) 26)⟩,⟨(R Z1870 u116 116),(R Z6980 u116 116),(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R u62 Z3181 62),Z5001⟩,⟨⟨(R u7 Z1137 7),Z6279,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z7130 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3528,(R (R Z5276 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5425,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 Z1276 121),(R Z6526 u116 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2351 62),Z7198,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3611⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z5553 u107 107),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1566,Z6789,Z1566,Z1566⟩,⟨Z2613,Z7457,Z2613,Z2613⟩,Z3866⟩,⟨⟨Z701,(R Z5679 u107 107),Z701,Z701⟩,⟨Z1788,Z6897,Z1788,Z1788⟩,⟨(R u121 Z2949 121),(R Z7733 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4583 u42 42) u106 106)⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z5810 u107 107),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u7 Z1993 7),Z7038,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z3263 u125 125),Z5029⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5455 u102 102) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1368,Z6639,Z1368,Z1368⟩,⟨Z2413,(R Z7254 u28 28),Z2413,Z2413⟩,Z3649⟩,⟨⟨(R u12 Z557 12),Z5592,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6816 u116 116),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2664 u116 116),(R Z7512 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4071⟩,⟨⟨(R u12 Z770 12),(R (R (R Z5715 u42 42) u102 102) u106 106),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1826,Z6925,Z1826,Z1826⟩,⟨(R u57 Z3021 57),Z7799,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4952⟩,⟨⟨Z1044,Z5868,Z1044,Z1044⟩,⟨(R u121 Z2128 121),Z7071,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3386,(R Z5213 u107 107)⟩⟩,⟨⟨⟨Z267,Z5487,Z267,Z267⟩,⟨Z1393,Z6731,Z1393,Z1393⟩,⟨Z2485,Z7299,Z2485,Z2485⟩,Z3741⟩,⟨⟨(R u79 Z629 79),(R Z5624 u107 107),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R Z1658 u128 128),Z6851,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7579,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z4229⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5754 u42 42) u106 106) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1848,Z6959,Z1848,Z1848⟩,(R (R Z3092 u58 58) u64 64),Z4978⟩,⟨⟨Z1104,Z6102,Z1104,Z1104⟩,⟨Z2250,Z7092,Z2250,Z2250⟩,Z3456,Z5252⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z5523 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1495 u125 125),Z6755,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u121 Z2542 121),Z7402,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3789⟩,⟨⟨(R Z675 u30 30),(R Z5656 u102 102),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1724,(R Z6879 u116 116),Z1724,Z1724⟩,⟨(R u117 Z2862 117),(R Z7616 u116 116),(R u117 Z2862 117),(R u117 Z2862 117)⟩,Z4391⟩,⟨⟨Z909,(R (R Z5778 u42 42) u106 106),Z909,Z909⟩,⟨(R u117 Z1914 117),Z7002,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u126 Z3205 126),(R Z5005 u102 102)⟩,⟨⟨(R u7 Z1145 7),(R Z6310 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2316,(R (R Z7135 u28 28) u116 116),Z2316,Z2316⟩,Z3550,(R Z5280 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z5290,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z1193 20),(R Z6362 u28 28),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2325,Z7158,Z2325,Z2325⟩,Z3569⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5532 u42 42) u102 102) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1530 126),Z6764,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2560,Z7412,Z2560,Z2560⟩,Z3830⟩,⟨⟨Z682,(R (R Z5664 u42 42) u106 106),Z682,Z682⟩,⟨Z1754,Z6886,Z1754,Z1754⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),Z7631,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩,(R Z4435 u107 107)⟩,⟨⟨(R Z915 u90 90),(R Z5791 u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1931,Z7019,Z1931,Z1931⟩,Z3231,(R (R Z5013 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5433 u42 42) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z6558 u28 28),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2368 62),Z7212,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3616⟩,⟨⟨Z493,Z5564,Z493,Z493⟩,⟨Z1583,Z6801,Z1583,Z1583⟩,⟨Z2634,(R Z7481 u116 116),Z2634,Z2634⟩,Z3876⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z5688,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R (R Z1815 u67 67) u107 107),Z6908,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u121 Z2956 121),(R Z7744 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4627⟩,⟨⟨(R u20 Z977 20),Z5823,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2041,Z7049,Z2041,Z2041⟩,Z3337,Z5036⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R Z5467 u42 42) u106 106),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1375,(R Z6702 u116 116),Z1375,Z1375⟩,⟨(R (R Z2448 u103 103) u107 107),Z7274,(R (R Z2448 u103 103) u107 107),(R (R Z2448 u103 103) u107 107)⟩,Z3666⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z5600 u102 102),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1634,Z6835,Z1634,Z1634⟩,⟨Z2674,(R (R Z7529 u28 28) u116 116),Z2674,Z2674⟩,Z4095⟩,⟨⟨(R u79 Z794 79),(R (R Z5723 u102 102) u107 107),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1831,Z6932,Z1831,Z1831⟩,⟨(R u57 Z3032 57),Z7823,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4960⟩,⟨⟨(R (R Z1070 u69 69) u87 87),Z5978,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2204,Z7076,Z2204,Z2204⟩,Z3430,Z5227⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5502,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6737,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2498,Z7320,Z2498,Z2498⟩,Z3762⟩,⟨⟨(R u79 Z641 79),Z5632,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1680,Z6858,Z1680,Z1680⟩,⟨(R u62 Z2790 62),(R Z7588 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4331 u42 42) u106 106)⟩,⟨⟨(R u65 Z854 65),(R (R Z5761 u42 42) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1857,Z6968,Z1857,Z1857⟩,(R (R Z3118 u116 116) u128 128),Z4990⟩,⟨⟨Z1113,(R Z6162 u116 116),Z1113,Z1113⟩,⟨(R u12 Z2261 12),Z7103,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3509,(R Z5267 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5302,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1235,(R Z6394 u116 116),Z1235,Z1235⟩,⟨Z2336,Z7167,Z2336,Z2336⟩,Z3575⟩,⟨⟨(R u65 Z428 65),(R (R Z5544 u42 42) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1542 126),Z6779,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2582 u58 58),(R Z7421 u116 116),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3858⟩,⟨⟨Z690,(R (R Z5670 u42 42) u106 106),Z690,Z690⟩,⟨(R Z1762 u106 106),Z6890,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u57 Z2941 57),(R Z7693 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4523 u102 102)⟩,⟨⟨(R u20 Z926 20),(R Z5797 u107 107),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1949,Z7024,Z1949,Z1949⟩,(R Z3235 u64 64),(R (R Z5019 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5438,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1341,Z6602,Z1341,Z1341⟩,⟨(R (R Z2396 u102 102) u106 106),Z7220,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,Z3620⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z5579,(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R u79 Z1591 79),Z6807,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2655,Z7490,Z2655,Z2655⟩,Z3880⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5700,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1819,Z6914,Z1819,Z1819⟩,⟨(R u121 Z2963 121),(R Z7755 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4925⟩,⟨⟨(R u20 Z986 20),Z5837,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u120 Z2073 120),(R Z7058 u28 28),(R u120 Z2073 120),(R u120 Z2073 120)⟩,Z3373,Z5046⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R Z5475 u107 107),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1381,Z6718,Z1381,Z1381⟩,⟨(R Z2475 u64 64),Z7287,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3716⟩,⟨⟨Z609,(R (R Z5610 u42 42) u106 106),Z609,Z609⟩,⟨Z1643,(R Z6840 u28 28),Z1643,Z1643⟩,⟨(R u20 Z2681 20),Z7549,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z4203⟩,⟨⟨(R u1 Z817 1),(R Z5730 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1835,Z6938,Z1835,Z1835⟩,⟨(R u121 Z3046 121),(R Z7830 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4967⟩,⟨⟨Z1083,Z5994,Z1083,Z1083⟩,⟨Z2212,Z7084,Z2212,Z2212⟩,Z3437,(R (R Z5237 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R Z5512 u107 107),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R Z1469 u30 30),Z6744,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2505 u128 128),Z7342,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3776⟩,⟨⟨Z653,Z5642,Z653,Z653⟩,⟨(R u65 Z1695 65),Z6864,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2843,(R Z7592 u28 28),Z2843,Z2843⟩,Z4347⟩,⟨⟨(R u20 Z868 20),(R (R Z5767 u42 42) u106 106),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R Z1867 u116 116),Z6975,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u62 (R u57 Z3125 57) 62),Z4995⟩,⟨⟨(R Z1127 u118 118),Z6198,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R Z7126 u116 116),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,Z3522,(R (R Z5271 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5421 u42 42) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1253 57),(R Z6442 u116 116),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2346 u125 125),Z7191,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3593⟩,⟨⟨(R u26 (R u12 Z452 12) 26),(R (R Z5550 u42 42) u106 106),(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨Z1554,Z6784,Z1554,Z1554⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z7448 u28 28),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3862⟩,⟨⟨Z696,(R Z5674 u107 107),Z696,Z696⟩,⟨Z1773,Z6894,Z1773,Z1773⟩,⟨(R u57 Z2946 57),(R Z7716 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4559 u42 42) u106 106)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5805 u107 107),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u7 Z1987 7),Z7035,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z3259 u125 125) u128 128),(R Z5023 u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5445 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1364 u28 28),(R Z6622 u116 116),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2404,(R Z7248 u28 28),Z2404,Z2404⟩,Z3644⟩,⟨⟨(R u12 Z551 12),(R (R Z5588 u42 42) u106 106),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1601 u87 87),Z6813,(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨(R Z2661 u116 116),Z7497,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3885⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R (R (R Z5710 u42 42) u102 102) u106 106),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1823,(R Z6922 u28 28),Z1823,Z1823⟩,⟨Z3018,(R Z7765 u28 28),Z3018,Z3018⟩,Z4931⟩,⟨⟨(R (R u20 Z995 20) u28 28),Z5852,(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R u57 Z2097 57),Z7064,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3380,Z5210⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5482,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1390,Z6725,Z1390,Z1390⟩,⟨Z2481,Z7294,Z2481,Z2481⟩,Z3735⟩,⟨⟨(R Z625 u15 15),(R (R Z5616 u42 42) u106 106),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R Z1654 u128 128),(R Z6845 u28 28),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u117 Z2757 117),(R Z7562 u116 116),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z4221⟩,⟨⟨(R u1 Z828 1),(R Z5746 u102 102),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1839,Z6942,Z1839,Z1839⟩,(R u121 Z3059 121),Z4971⟩,⟨⟨(R Z1101 u30 30),(R Z6022 u116 116),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2247,Z7088,Z2247,Z2247⟩,Z3451,(R (R Z5248 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5519,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1475,Z6751,Z1475,Z1475⟩,⟨(R u121 Z2535 121),(R Z7368 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3783⟩,⟨⟨Z665,(R (R (R Z5653 u42 42) u102 102) u106 106),Z665,Z665⟩,⟨(R u65 Z1703 65),Z6869,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 (R u117 Z2852 117) 120),Z7598,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩,(R Z4379 u102 102)⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R (R Z5773 u42 42) u106 106),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1871,Z6986,Z1871,Z1871⟩,(R u62 Z3182 62),(R (R (R Z5002 u42 42) u102 102) u106 106)⟩,⟨⟨(R u7 Z1139 7),(R Z6286 u116 116),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z7132 u28 28),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3530,(R Z5277 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5426,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 Z1277 121),(R Z6538 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2356 62),(R Z7200 u116 116),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3612⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z5558 u107 107),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R Z1574 u15 15),(R Z6791 u116 116),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2619,Z7469,Z2619,Z2619⟩,Z3868⟩,⟨⟨Z702,Z5680,Z702,Z702⟩,⟨Z1790,Z6898,Z1790,Z1790⟩,⟨(R u121 Z2951 121),(R Z7737 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4587 u42 42) u106 106)⟩,⟨⟨(R u20 Z971 20),(R Z5816 u107 107),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1995 7),Z7039,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3319,Z5030⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5458 u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1369,Z6659,Z1369,Z1369⟩,⟨Z2430,Z7261,Z2430,Z2430⟩,Z3651⟩,⟨⟨(R u12 Z559 12),Z5593,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6817,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2665,Z7518,Z2665,Z2665⟩,Z4075⟩,⟨⟨(R u12 Z771 12),(R (R (R Z5716 u42 42) u102 102) u106 106),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1827,Z6926,Z1827,Z1827⟩,⟨(R u57 Z3022 57),(R Z7801 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4953⟩,⟨⟨(R Z1046 u53 53),Z5954,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z7072 u28 28),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3388,Z5215⟩⟩,⟨⟨⟨Z268,Z5488,Z268,Z268⟩,⟨Z1427,Z6732,Z1427,Z1427⟩,⟨Z2489,Z7300,Z2489,Z2489⟩,Z3756⟩,⟨⟨Z631,Z5625,Z631,Z631⟩,⟨Z1659,Z6852,Z1659,Z1659⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7581,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z4231⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5755 u42 42) u106 106) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1849,Z6960,Z1849,Z1849⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),Z4979⟩,⟨⟨Z1105,Z6114,Z1105,Z1105⟩,⟨(R u12 Z2251 12),(R Z7093 u116 116),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3458,Z5253⟩⟩,⟨⟨⟨(R u1 Z389 1),Z5524,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1496 u125 125),Z6757,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7403,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3799⟩,⟨⟨(R Z676 u30 30),(R Z5657 u102 102),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1734 u42 42),(R Z6881 u116 116),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u120 Z2914 120),(R Z7625 u116 116),(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z4399⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5781 u42 42) u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),Z7003,(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,(R u126 Z3206 126),(R Z5006 u102 102)⟩,⟨⟨(R u7 Z1146 7),(R Z6311 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2318,Z7146,Z2318,Z2318⟩,Z3563,(R Z5284 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5292,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1206 u56 56),Z6366,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2326,Z7159,Z2326,Z2326⟩,Z3570⟩,⟨⟨(R u65 Z421 65),(R Z5541 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1535 126),Z6772,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2572,(R Z7413 u28 28),Z2572,Z2572⟩,Z3833⟩,⟨⟨Z683,(R (R Z5665 u42 42) u106 106),Z683,Z683⟩,⟨(R (R Z1759 u102 102) u106 106),Z6887,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R Z7683 u116 116),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩,Z4439⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5794 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1936,(R Z7020 u116 116),Z1936,Z1936⟩,(R Z3232 u64 64),(R (R Z5014 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5434 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z6562 u28 28) u116 116),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2377 126),(R Z7213 u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3617⟩,⟨⟨(R u12 Z503 12),Z5566,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u79 Z1585 79),Z6802,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨Z2635,Z7483,Z2635,Z2635⟩,Z3877⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5693,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),Z6909,(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,⟨(R u121 Z2957 121),(R Z7749 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4647⟩,⟨⟨(R u20 Z980 20),Z5826,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2045,(R Z7051 u116 116),Z2045,Z2045⟩,Z3339,Z5040⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R (R Z5468 u42 42) u106 106),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨Z1376,Z6713,Z1376,Z1376⟩,⟨Z2454,(R Z7276 u116 116),Z2454,Z2454⟩,Z3677⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z5602 u102 102),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1637,Z6836,Z1637,Z1637⟩,⟨(R u20 Z2675 20),Z7542,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z4099⟩,⟨⟨Z800,(R (R Z5724 u102 102) u107 107),Z800,Z800⟩,⟨Z1832,Z6933,Z1832,Z1832⟩,⟨(R u57 Z3033 57),(R Z7825 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4964⟩,⟨⟨Z1076,Z5982,Z1076,Z1076⟩,⟨Z2207,Z7078,Z2207,Z2207⟩,Z3432,Z5229⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z5508,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z6738 u28 28),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2501 u128 128),(R Z7322 u28 28),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3763⟩,⟨⟨Z644,Z5633,Z644,Z644⟩,⟨(R u65 Z1689 65),Z6859,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2792 62),(R Z7589 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z4335 u107 107)⟩,⟨⟨(R u65 Z856 65),(R (R Z5762 u42 42) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1859,(R Z6969 u116 116),Z1859,Z1859⟩,(R (R Z3119 u116 116) u128 128),(R Z4991 u102 102)⟩,⟨⟨Z1114,Z6178,Z1114,Z1114⟩,⟨(R u12 Z2262 12),(R Z7105 u116 116),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3512,(R (R (R Z5268 u42 42) u106 106) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5306,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z6395 u116 116),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2339,(R Z7168 u116 116),Z2339,Z2339⟩,Z3579⟩,⟨⟨(R u65 Z430 65),(R (R Z5545 u42 42) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1546 126),Z6780,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2584 u58 58),Z7440,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3859⟩,⟨⟨Z691,(R (R Z5671 u42 42) u106 106),Z691,Z691⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z6891 u28 28),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u57 Z2942 57),(R (R Z7695 u28 28) u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4527 u102 102)⟩,⟨⟨Z943,(R Z5800 u107 107),Z943,Z943⟩,⟨(R u7 Z1981 7),(R Z7025 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3256,(R (R Z5020 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5441,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1358,Z6610,Z1358,Z1358⟩,⟨Z2401,Z7223,Z2401,Z2401⟩,Z3627⟩,⟨⟨(R u12 Z547 12),Z5580,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1592,(R Z6808 u28 28),Z1592,Z1592⟩,⟨Z2657,(R Z7491 u28 28),Z2657,Z2657⟩,Z3881⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5701,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1820,Z6916,Z1820,Z1820⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7759 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R (R Z4927 u42 42) u106 106)⟩,⟨⟨(R u20 Z989 20),Z5838,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),Z7059,(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,Z3375,Z5049⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z5476 u107 107),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1384,Z6720,Z1384,Z1384⟩,⟨(R Z2477 u64 64),(R Z7288 u116 116),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3719⟩,⟨⟨(R Z620 u15 15),(R (R Z5611 u42 42) u106 106),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1644,(R Z6841 u28 28),Z1644,Z1644⟩,⟨(R u20 Z2682 20),(R Z7550 u116 116),(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z4207⟩,⟨⟨(R u1 Z823 1),(R Z5732 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1836,Z6939,Z1836,Z1836⟩,⟨(R u121 Z3048 121),Z7831,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4968 u102 102)⟩,⟨⟨Z1095,Z5998,Z1095,Z1095⟩,⟨Z2213,(R Z7085 u28 28),Z2213,Z2213⟩,Z3443,Z5239⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),Z5513,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R Z1470 u30 30),(R Z6746 u116 116),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2506 u128 128),Z7347,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3778⟩,⟨⟨Z654,Z5645,Z654,Z654⟩,⟨(R u65 Z1698 65),Z6865,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z7593 u28 28),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,Z4367⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R (R Z5768 u42 42) u106 106),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R Z1868 u116 116),Z6976,(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u62 (R u57 Z3130 57) 62),Z4996⟩,⟨⟨(R Z1128 u118 118),(R Z6226 u116 116),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z7128 u28 28),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,Z3524,(R (R Z5272 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5422 u107 107),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u57 Z1254 57),Z6518,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2347 u125 125),(R Z7192 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3596⟩,⟨⟨(R u26 (R u12 Z454 12) 26),(R Z5551 u107 107),(R u26 (R u12 Z454 12) 26),(R u26 (R u12 Z454 12) 26)⟩,⟨Z1557,Z6786,Z1557,Z1557⟩,⟨(R Z2611 u118 118),(R Z7449 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3863⟩,⟨⟨Z699,(R Z5675 u107 107),Z699,Z699⟩,⟨Z1779,Z6895,Z1779,Z1779⟩,⟨(R u57 Z2947 57),Z7727,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4567 u42 42) u106 106)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5806 u107 107),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u7 Z1990 7),(R Z7036 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z3260 u125 125) u128 128),(R Z5024 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5453,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1365 u28 28),Z6634,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2407,(R Z7252 u28 28),Z2407,Z2407⟩,Z3645⟩,⟨⟨(R u12 Z553 12),(R Z5589 u107 107),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1606,Z6814,Z1606,Z1606⟩,⟨(R Z2662 u116 116),Z7498,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3886⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5711 u42 42) u102 102) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1824,Z6923,Z1824,Z1824⟩,⟨(R u57 Z3019 57),(R Z7780 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4935⟩,⟨⟨(R (R u20 Z996 20) u28 28),Z5855,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u57 Z2099 57),Z7068,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3384,(R Z5211 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5483,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1391,Z6726,Z1391,Z1391⟩,⟨Z2482,(R Z7297 u28 28),Z2482,Z2482⟩,Z3737⟩,⟨⟨(R u79 Z626 79),(R Z5618 u107 107),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R Z1655 u128 128),(R (R Z6846 u28 28) u116 116),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u117 Z2761 117),(R Z7564 u116 116),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z4223⟩,⟨⟨(R u65 Z840 65),(R Z5752 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1845,Z6946,Z1845,Z1845⟩,(R Z3069 u107 107),Z4972⟩,⟨⟨(R Z1102 u30 30),(R Z6023 u116 116),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2248,Z7090,Z2248,Z2248⟩,Z3452,(R Z5249 u107 107)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z5521 u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1484,Z6753,Z1484,Z1484⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7393 u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3784⟩,⟨⟨Z667,(R (R Z5654 u102 102) u107 107),Z667,Z667⟩,⟨(R u65 Z1704 65),Z6874,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 (R u117 Z2853 117) 120),(R Z7603 u116 116),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩,(R (R Z4383 u42 42) u106 106)⟩,⟨⟨(R u26 Z882 26),(R (R Z5774 u42 42) u106 106),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1893,(R Z6990 u116 116),Z1893,Z1893⟩,(R u62 Z3191 62),(R (R Z5003 u102 102) u107 107)⟩,⟨⟨(R u7 Z1141 7),Z6294,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2295,(R Z7133 u28 28),Z2295,Z2295⟩,Z3531,(R Z5278 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5429,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 Z1279 121),(R Z6542 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 Z2358 62),(R Z7205 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3613⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z5559,(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R Z1579 u15 15),Z6793,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2620,(R Z7472 u116 116),Z2620,Z2620⟩,Z3873⟩,⟨⟨Z703,Z5685,Z703,Z703⟩,⟨Z1794,(R Z6899 u116 116),Z1794,Z1794⟩,⟨(R u121 Z2952 121),(R Z7738 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4591 u107 107)⟩,⟨⟨(R u20 Z973 20),Z5817,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1996 7),Z7040,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3321,Z5031⟩⟩,⟨⟨⟨Z141,(R (R (R Z5464 u42 42) u106 106) u107 107),Z141,Z141⟩,⟨Z1370,Z6691,Z1370,Z1370⟩,⟨(R u79 Z2431 79),Z7266,(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3658⟩,⟨⟨(R u12 Z561 12),Z5597,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z6829 u28 28),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2668,(R Z7520 u116 116),Z2668,Z2668⟩,(R Z4079 u102 102)⟩,⟨⟨Z774,(R (R Z5717 u102 102) u107 107),Z774,Z774⟩,⟨Z1828,Z6928,Z1828,Z1828⟩,⟨(R u57 Z3029 57),Z7808,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4956 u42 42) u106 106)⟩,⟨⟨(R u117 Z1056 117),Z5966,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2194,Z7073,Z2194,Z2194⟩,Z3390,Z5216⟩⟩,⟨⟨⟨Z269,Z5489,Z269,Z269⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6733,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2491,Z7301,Z2491,Z2491⟩,Z3758⟩,⟨⟨Z632,Z5626,Z632,Z632⟩,⟨(R u1 Z1663 1),(R Z6854 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7584,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z4251⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5756 u42 42) u106 106) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1851,(R Z6961 u28 28),Z1851,Z1851⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z4981 u42 42) u106 106)⟩,⟨⟨Z1107,Z6115,Z1107,Z1107⟩,⟨(R u12 Z2252 12),Z7094,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3501,Z5257⟩⟩,⟨⟨⟨(R u1 Z392 1),Z5525,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1497 u125 125),Z6759,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u121 Z2548 121),Z7404,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3823⟩,⟨⟨(R Z677 u30 30),(R Z5658 u102 102),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1735,(R Z6883 u116 116),Z1735,Z1735⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),Z7627,(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩,Z4419⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5782 u42 42) u106 106),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1925,Z7006,Z1925,Z1925⟩,(R u126 Z3209 126),(R Z5010 u102 102)⟩,⟨⟨(R u7 Z1148 7),(R Z6342 u116 116),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2319,Z7147,Z2319,Z2319⟩,Z3564,Z5285⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23608 ok23608)
