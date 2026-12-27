import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s42203 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195205) (lf 828753600296828940) (lf 90117)) (node (lf 14966579355) (lf 1008922873824018516) (lf 14966579355) (lf 14966579355)) (node (lf 34638576148511) (lf 1026915279752052780) (lf 34638576148511) (lf 34638576148511)) (node (lf 55531981545509) (lf 1103472078054785036) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 13490004101) (lf 3449251) (lf 999900282413105174) (lf 13490004101)) (node (lf 88858040197222780681601030) (lf 819740897712603164) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125907571876035) (lf 126450951569460) (lf 125907571876035) (lf 125907571876035)) (node (lf 15906676909) (lf 1103475378200330276) (lf 15906676909) (lf 15906676909))) (node (node (lf 1319057) (lf 126453166161960) (lf 8781442902787499622436) (lf 1319057)) (node (lf 130304007577765) (lf 9150620974244193681436) (lf 130304007577765) (lf 130304007577765)) (node (lf 6375989319) (lf 1008908578226700346) (lf 6375989319) (lf 6375989319)) (node (lf 1693419988264583272) (lf 6272523563778688778248) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 85232590831888008332066826) (lf 1035927979182309430) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1387172460461703188) (lf 125351037157416) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1794139) (lf 8486511196778003169364) (lf 1794139) (lf 1794139)) (node (lf 3277083) (lf 7453277314084833198088) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1138823) (lf 3490133) (lf 909804097522712588) (lf 1138823)) (node (lf 15100813471) (lf 125353386082390) (lf 15100813471) (lf 15100813471)) (node (lf 12819325111) (lf 954863182198259764) (lf 12819325111) (lf 12819325111)) (node (lf 61029942616135) (lf 1103469879568367636) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 3020005381) (lf 123154362793995) (lf 6494001596149522546714) (lf 3020005381)) (node (lf 57727649128487) (lf 900805692213329948) (lf 57727649128487) (lf 57727649128487)) (node (lf 98531217821732469624815622) (lf 9150485880549023481910) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15973843120) (lf 1103486373450989606) (lf 15973843120) (lf 15973843120))) (node (node (lf 7748434236364146507923) (lf 94567060389932) (lf 7305703377987562766374) (lf 7748434236364146507923)) (node (lf 4228243499) (lf 109955995041832) (lf 4228243499) (lf 4228243499)) (node (lf 1843401) (lf 105560230510656) (lf 1843401) (lf 1843401)) (node (lf 134156258083004) (lf 5682272789415183171592) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 8043618171440365453450) (lf 981886982677020730) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 101717107859607) (lf 1117019159478976552) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410684874907) (lf 123152416637014) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309863) (lf 8781541966586139164680) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409392645) (lf 3490145) (lf 7010483405318030360596) (lf 1409392645)) (node (lf 2886000675) (lf 1117012563415990362) (lf 2886000675) (lf 2886000675)) (node (lf 106115691389105) (lf 954873077803057204) (lf 106115691389105) (lf 106115691389105)) (node (lf 1071983720075411622) (lf 1103473178237517846) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 647215) (lf 1008892087498440732) (lf 909828290133966874) (lf 647215)) (node (lf 90068884532267569981440010) (lf 837755298369716252) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7047028805) (lf 9150566945342316298294) (lf 7047028805) (lf 7047028805)) (node (lf 2007251) (lf 1103492971191943216) (lf 2007251) (lf 2007251))) (node (node (lf 1237015) (lf 105562176487476) (lf 7453277332776530870314) (lf 1237015)) (node (lf 1450033) (lf 864793387331960872) (lf 1450033) (lf 1450033)) (node (lf 981901281160872082) (lf 954873079279550536) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3449251) (lf 6125039683181291503624) (lf 3449251) (lf 3449251))) (node (node (lf 103914386186381) (lf 981890281211904064) (lf 103914386186381) (lf 103914386186381)) (node (lf 136902151184567) (lf 8264961094718503436332) (lf 136902151184567) (lf 136902151184567)) (node (lf 12913153249393488019486) (lf 1026943867457142880) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3211569) (lf 666609717644263436) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1105927) (lf 3506539) (lf 5903651740395191353366) (lf 1105927)) (node (lf 55528894308389) (lf 1035953267949748324) (lf 55528894308389) (lf 55528894308389)) (node (lf 13624713411) (lf 123151745466420) (lf 13624713411) (lf 13624713411)) (node (lf 59930564976683) (lf 1103486372645683226) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 7600842271574581133446) (lf 100064886702120) (lf 6494001601647080685604) (lf 7600842271574581133446)) (node (lf 26941055082509) (lf 954848890023739420) (lf 26941055082509) (lf 26941055082509)) (node (lf 981897982089117834) (lf 8486403096093294919738) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007253) (lf 1103503967650562116) (lf 2007253) (lf 2007253))) (node (node (lf 12416376969) (lf 125353654517812) (lf 122058139566174) (lf 12416376969)) (node (lf 11879686289) (lf 109956934729768) (lf 11879686289) (lf 11879686289)) (node (lf 5839052823) (lf 8486529204579442917448) (lf 5839052823) (lf 5839052823)) (node (lf 3244303) (lf 828753600028393480) (lf 3244303) (lf 3244303))) (node (node (lf 2214846491) (lf 981894679258415176) (lf 2214846491) (lf 2214846491)) (node (lf 102816351084699) (lf 900814489246040108) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101304993) (lf 1103478674856214536) (lf 15101304993) (lf 15101304993)) (node (lf 3473723) (lf 6272613637970259607564) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 155659) (lf 3260743) (lf 747674510937079820) (lf 155659)) (node (lf 8191210140627843104918) (lf 1026937272601968724) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11732412989545260630046) (lf 8265123224305089069100) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 107598678058756990325784612) (lf 1103475376589717516) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 106507) (lf 3219847) (lf 6272613645666841002010) (lf 106507)) (node (lf 88859811120685952352403462) (lf 981870486713860124) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907571875973) (lf 8264979114614571089974) (lf 125907571875973) (lf 125907571875973)) (node (lf 1648378493358686254) (lf 1103486373316771876) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1812111379) (lf 136348770959400) (lf 101166076461092) (lf 1812111379)) (node (lf 6936768500368374268044) (lf 837764092583575592) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1695943) (lf 9150611983537613340730) (lf 1695943) (lf 1695943)) (node (lf 136905708437688) (lf 7305541231908302716936) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 102815008792731) (lf 1116992772475125814) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638307680295) (lf 1008926169741606952) (lf 34638307680295) (lf 34638307680295)) (node (lf 12765696389844703002650) (lf 1026937270387376212) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3473693) (lf 909828288926007304) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1204363) (lf 3277145) (lf 6051225691885624573972) (lf 1204363)) (node (lf 15100813469) (lf 126453166162006) (lf 15100813469) (lf 15100813469)) (node (lf 12819292319) (lf 1116992771199516724) (lf 12819292319) (lf 12819292319)) (node (lf 108203214782563847118798918) (lf 1103478675661520916) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 95118293049477) (lf 85771235426332) (lf 7453232287984164061210) (lf 95118293049477)) (node (lf 57727112224777) (lf 1026906483658752028) (lf 57727112224777) (lf 57727112224777)) (node (lf 927851487757353094) (lf 8412670160794827784246) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 974947) (lf 134701315325990) (lf 974947) (lf 974947))) (node (node (lf 46732801187861) (lf 1008900883591462956) (lf 891813892429758502) (lf 46732801187861)) (node (lf 7449600047) (lf 125351036878888) (lf 7449600047) (lf 7449600047)) (node (lf 123159128375440) (lf 8412724209487914467392) (lf 123159128375440) (lf 123159128375440)) (node (lf 16510730462) (lf 6272568599774962565128) (lf 16510730462) (lf 16510730462))) (node (node (lf 18143888236557) (lf 1026922978950807610) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015642841239) (lf 900814488306352172) (lf 105015642841239) (lf 105015642841239)) (node (lf 990912328639266970) (lf 1117018059967332438) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195179) (lf 5682263784414951669772) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630683653) (lf 3424613) (lf 6125057704176870785044) (lf 4630683653)) (node (lf 15235063971) (lf 1026943869403299936) (lf 15235063971) (lf 15235063971)) (node (lf 106115557171361) (lf 1026930672914726964) (lf 106115557171361) (lf 106115557171361)) (node (lf 57731273498697) (lf 1103486372377247766) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1302673) (lf 1035913683047514123) (lf 6272631663363885400096) (lf 1302673)) (node (lf 102816082649251) (lf 9150449837458353291292) (lf 102816082649251) (lf 102816082649251)) (node (lf 13490512069) (lf 9150593966940080570422) (lf 13490512069) (lf 13490512069)) (node (lf 2023603) (lf 134702926594110) (lf 2023603) (lf 2023603))) (node (node (lf 10256777044239291965446) (lf 109955995041803) (lf 7453340383171314171946) (lf 10256777044239291965446)) (node (lf 26941055115281) (lf 1008908577555300392) (lf 26941055115281) (lf 26941055115281)) (node (lf 12544308434414017740820) (lf 1026930672914841672) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3211529) (lf 720650714149552136) (lf 3211529) (lf 3211529))) (node (node (lf 121506840682645) (lf 1035933476472012864) (lf 121506840682645) (lf 121506840682645)) (node (lf 1531963) (lf 837764094462738476) (lf 1531963) (lf 1531963)) (node (lf 123710025195679) (lf 9150621013826612281444) (lf 123710025195679) (lf 123710025195679)) (node (lf 3375413) (lf 6272568601973985820684) (lf 3375413) (lf 3375413)))) (node (node (node (lf 581639) (lf 3285391) (lf 6125057705276382412822) (lf 581639)) (node (lf 88255274378863047984037892) (lf 1117018059967332363) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161600707) (lf 136347495612468) (lf 14161600707) (lf 14161600707)) (node (lf 109412288176133265261412394) (lf 1103472079396962336) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 3288473613) (lf 105562444922920) (lf 7453232293481722200100) (lf 3288473613)) (node (lf 11068262641749675245580) (lf 1035913683047989276) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 981897982089117834) (lf 954865382698156090) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121147447) (lf 134703462809670) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416458889) (lf 7113965579) (lf 8191246189211708604484) (lf 12416458889)) (node (lf 3691421747) (lf 1035937872303685672) (lf 3691421747) (lf 3691421747)) (node (lf 5839167561) (lf 9150620998433449492552) (lf 5839167561) (lf 5839167561)) (node (lf 3178773) (lf 7453232278088559411208) (lf 3178773) (lf 3178773))) (node (node (lf 2080595991) (lf 1026930675532202056) (lf 2080595991) (lf 2080595991)) (node (lf 846779546229620890) (lf 8486403088396713525292) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 7181475939) (lf 891787500862357512) (lf 7181475939) (lf 7181475939)) (node (lf 3211583) (lf 7305631306099873546252) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 548883) (lf 3195211) (lf 765688909446594572) (lf 548883)) (node (lf 53330676293649) (lf 116557561544788) (lf 53330676293649) (lf 53330676293649)) (node (lf 12953575611) (lf 1008900881645305900) (lf 12953575611) (lf 12953575611)) (node (lf 130307497435301) (lf 1103489670241091596) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1155211) (lf 3441021) (lf 7305631313796454940698) (lf 1155211)) (node (lf 1035923583015338118) (lf 1116978477548240924) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1026930679425286276) (lf 9150449851752004452406) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1958095) (lf 1103503965503078436) (lf 1958095) (lf 1958095))) (node (node (lf 10403094675) (lf 819749699509993516) (lf 1071946878650482724) (lf 10403094675)) (node (lf 8707709974640019669132) (lf 1008900880973791272) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966972619) (lf 8412616123096857378880) (lf 14966972619) (lf 14966972619)) (node (lf 1007725) (lf 5903624711100845686792) (lf 1007725) (lf 1007725))) (node (node (lf 120409073885339) (lf 900822184887795723) (lf 120409073885339) (lf 120409073885339)) (node (lf 11437512784544503578646) (lf 1117012562409111592) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610379350227) (lf 1117009263874359380) (lf 122610379350227) (lf 122610379350227)) (node (lf 3211553) (lf 7305766411889671651336) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597587) (lf 3473755) (lf 7010456383720266088468) (lf 1597587)) (node (lf 12953329809) (lf 136348770959446) (lf 12953329809) (lf 12953329809)) (node (lf 175926223028272) (lf 1026922976333217844) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407143526567) (lf 1103490770289606676) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 774704907479523466) (lf 819740903416971292) (lf 7010528444612839030810) (lf 774704907479523466)) (node (lf 25841543503907) (lf 7379517370382741323804) (lf 25841543503907) (lf 25841543503907)) (node (lf 1035941177349128326) (lf 981884780365398070) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1007699) (lf 1103489672254357546) (lf 1007699) (lf 1007699))) (node (node (lf 10537312403) (lf 1035922479140667403) (lf 1071957877524906022) (lf 10537312403)) (node (lf 16040468655) (lf 900819985864507432) (lf 16040468655) (lf 16040468655)) (node (lf 6107619411) (lf 9150611986836148224064) (lf 6107619411) (lf 6107619411)) (node (lf 3162371) (lf 675614717875765256) (lf 3162371) (lf 3162371))) (node (node (lf 1279039888305635340) (lf 102263641948218) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 135801968320663) (lf 1026915279751774252) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832853149) (lf 8412724223781565628506) (lf 14832853149) (lf 14832853149)) (node (lf 3326251) (lf 6272559594774731063308) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11074084997) (lf 3359079) (lf 828753600833699860) (lf 11074084997)) (node (lf 12013887651) (lf 123154362876000) (lf 12013887651) (lf 12013887651)) (node (lf 869299194305052832) (lf 116554004594740) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 57731273269289) (lf 134700241584150) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1433739) (lf 1116978477548142603) (lf 7305658338692754096160) (lf 1433739)) (node (lf 837764100167843978) (lf 8412616103305648078876) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 110514207752328) (lf 9150620988537844842550) (lf 110514207752328) (lf 110514207752328)) (node (lf 1108019663920054450) (lf 134705074077790) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12282224791) (lf 116557561364532) (lf 1071953475720249392) (lf 12282224791)) (node (lf 11215841098488869093392) (lf 1116994970222805032) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1098999269653364932) (lf 8412697192288196706376) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3326217) (lf 828752500516749320) (lf 3326217) (lf 3326217))) (node (node (lf 121506572181645) (lf 1116998269764829248) (lf 121506572181645) (lf 121506572181645)) (node (lf 11585104751532957909018) (lf 9150422824656682041388) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14967070879) (lf 1103463281693196296) (lf 14967070879) (lf 14967070879)) (node (lf 3506485) (lf 6493947545257412608012) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1630343) (lf 3359091) (lf 828753600967917590) (lf 1630343)) (node (lf 125355869642914) (lf 126453166194790) (lf 125355869642914) (lf 125355869642914)) (node (lf 8338874188302428700867) (lf 1117012562409111604) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7315742821) (lf 134702523744288) (lf 7315742821) (lf 7315742821))) (node (node (lf 9731940489) (lf 9060401192) (lf 7010528450110397169700) (lf 9731940489)) (node (lf 11068532859376786243596) (lf 9150566931048665137180) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 182526178574404) (lf 1026922976333447226) (lf 182526178574404) (lf 182526178574404)) (node (lf 2040055) (lf 134703731245130) (lf 2040055) (lf 2040055))) (node (node (lf 101165137297544) (lf 136348770959412) (lf 8781560015069509140550) (lf 101165137297544)) (node (lf 3959840787) (lf 981901273039798312) (lf 3959840787) (lf 3959840787)) (node (lf 8120885321) (lf 1026937269984608340) (lf 8120885321) (lf 8120885321)) (node (lf 3211543) (lf 6494019600652427411464) (lf 3211543) (lf 3211543))) (node (node (lf 6375596055) (lf 109960223342664) (lf 6375596055) (lf 6375596055)) (node (lf 12685107357) (lf 8043735273822407524396) (lf 12685107357) (lf 12685107357)) (node (lf 15504023779) (lf 134699302060040) (lf 15504023779) (lf 15504023779)) (node (lf 3350935) (lf 6272631652368769122316) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3490125) (lf 999900281742016524) (lf 1138821)) (node (lf 10805829789) (lf 119855827861590) (lf 10805829789) (lf 10805829789)) (node (lf 12953575599) (lf 9150611975841031946284) (lf 12953575599) (lf 12953575599)) (node (lf 9003074083391570215076) (lf 134699570495500) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1155085) (lf 3383707) (lf 6272631660065350516762) (lf 1155085)) (node (lf 26940786663461) (lf 8412490002516081475612) (lf 26940786663461) (lf 26940786663461)) (node (lf 1630279) (lf 8265042165009354391606) (lf 1630279) (lf 1630279)) (node (lf 1958125) (lf 1103478676869480486) (lf 1958125) (lf 1958125))) (node (node (lf 12013723795) (lf 900814492534374444) (lf 7305676356389798494246) (lf 12013723795)) (node (lf 3288719399) (lf 1116987273641295912) (lf 3288719399) (lf 3288719399)) (node (lf 16040845519) (lf 8412670166292385923136) (lf 16040845519) (lf 16040845519)) (node (lf 2007229) (lf 7231790284410349322248) (lf 2007229) (lf 2007229))) (node (node (lf 120409073868947) (lf 102263641784378) (lf 120409073868947) (lf 120409073868947)) (node (lf 101717107957911) (lf 1035953265466703912) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733373595) (lf 119853881704534) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162407) (lf 882780300735184904) (lf 3162407) (lf 3162407)))) (node (node (node (lf 872488965) (lf 3277151) (lf 6051252713483388846100) (lf 872488965)) (node (lf 8265006124671624773776) (lf 1026940571136852058) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 175926222913568) (lf 954868679756480564) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407143297191) (lf 1103512760522489876) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 385041) (lf 954848892238331932) (lf 792718203792261146) (lf 385041)) (node (lf 58827831861283) (lf 8412535038512355262492) (lf 58827831861283) (lf 58827831861283)) (node (lf 40136939708425) (lf 100062672371766) (lf 40136939708425) (lf 40136939708425)) (node (lf 679987) (lf 1103512761998884906) (lf 679987) (lf 679987))) (node (node (lf 14295474325) (lf 1116987273641295883) (lf 891803992664358950) (lf 14295474325)) (node (lf 12819226791) (lf 1026920777309929512) (lf 12819226791) (lf 12819226791)) (node (lf 14295916739) (lf 8043735289215570313288) (lf 14295916739) (lf 14295916739)) (node (lf 3260675) (lf 6272586614173472079880) (lf 3260675) (lf 3260675))) (node (node (lf 88521223397517) (lf 1116994971498381370) (lf 88521223397517) (lf 88521223397517)) (node (lf 9076626847213796245654) (lf 7084369473998944649260) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008927827197329564) (lf 9150612001129799385178) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3457325) (lf 7231790286609372577804) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221601413) (lf 3359083) (lf 792714905257377812) (lf 13221601413)) (node (lf 29139809902627) (lf 1117015860944044043) (lf 29139809902627) (lf 29139809902627)) (node (lf 4765294659) (lf 1035944469373550644) (lf 4765294659) (lf 4765294659)) (node (lf 66527500509225) (lf 765696606900404250) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1695879) (lf 9060122664) (lf 792721502327144480) (lf 1695879)) (node (lf 26941055131661) (lf 954848888681562140) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107521091) (lf 900822185827434554) (lf 6107521091) (lf 6107521091)) (node (lf 958549) (lf 1103490773108179006) (lf 958549) (lf 958549))) (node (node (lf 10134659209) (lf 119856096297012) (lf 108864000032838) (lf 10134659209)) (node (lf 11879702701) (lf 1035933474257109032) (lf 11879702701) (lf 11879702701)) (node (lf 1098999269653250196) (lf 8412724213885960978504) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3260685) (lf 738665112659066888) (lf 3260685) (lf 3260685))) (node (node (lf 8117414157133615939724) (lf 954873081225707592) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 105016045559963) (lf 8486367059599694495788) (lf 105016045559963) (lf 105016045559963)) (node (lf 193520556818464) (lf 1103472077786349576) (lf 193520556818464) (lf 193520556818464)) (node (lf 3522871) (lf 7305604284502109274124) (lf 3522871) (lf 3522871)))) (node (node (node (lf 79791760605864921497911300) (lf 3252619) (lf 8781397859094644441110) (lf 79791760605864921497911300)) (node (lf 125355869642884) (lf 136348502524010) (lf 125355869642884) (lf 125355869642884)) (node (lf 55531042054213) (lf 1117015860944044084) (lf 55531042054213) (lf 55531042054213)) (node (lf 7315693613) (lf 1103492970118201376) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805715081) (lf 125353386082344) (lf 7010555471708161441828) (lf 10805715081)) (node (lf 130303739125925) (lf 8486529180390187106332) (lf 130303739125925) (lf 130303739125925)) (node (lf 1695823) (lf 981886980462428218) (lf 1695823) (lf 1695823)) (node (lf 2023607) (lf 5460866824533992112136) (lf 2023607) (lf 2023607))) (node (node (lf 32437673631771) (lf 100064886964278) (lf 32437673631771) (lf 32437673631771)) (node (lf 12550824099) (lf 116555346772008) (lf 12550824099) (lf 12550824099)) (node (lf 8120967241) (lf 8265123246295321624660) (lf 8120967241) (lf 8120967241)) (node (lf 3326231) (lf 765686710423339016) (lf 3326231) (lf 3326231))) (node (node (lf 12819112095) (lf 116557292945492) (lf 12819112095) (lf 12819112095)) (node (lf 864795044787617948) (lf 954857686116761644) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15504007331) (lf 666609718919331852) (lf 15504007331) (lf 15504007331)) (node (lf 3506497) (lf 8191093036038052151308) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 7010510422517748121612) (lf 155653)) (node (lf 12819095703) (lf 1008922871206674443) (lf 12819095703) (lf 12819095703)) (node (lf 96111964126363120197550110) (lf 1035922479141011500) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 57731139018789) (lf 738667312957390860) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 13490069641) (lf 3473785) (lf 891795196571336726) (lf 13490069641)) (node (lf 88859811084653856798556166) (lf 837755296490520604) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125908377182403) (lf 1117019159478976564) (lf 125908377182403) (lf 125908377182403)) (node (lf 1957999) (lf 1103478676735262756) (lf 1957999) (lf 1957999))) (node (node (lf 1450129) (lf 9329000488) (lf 891813892295540772) (lf 1450129)) (node (lf 130304007577741) (lf 1116978477548781596) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731143) (lf 9150593969139103825978) (lf 7449731143) (lf 7449731143)) (node (lf 16712122612) (lf 6493884492663606050824) (lf 16712122612) (lf 16712122612))) (node (node (lf 85232590957989897477251082) (lf 100064887128118) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11363716796102272647188) (lf 126450683002920) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 52232909840411) (lf 1008922871877861460) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293467) (lf 792708308187611144) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1204359) (lf 3539285) (lf 8781559983183671934988) (lf 1204359)) (node (lf 123708011454623) (lf 125353654517846) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819325103) (lf 100061329932340) (lf 12819325103) (lf 12819325103)) (node (lf 61029942616103) (lf 1103472078591655956) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 3020136461) (lf 126452897726475) (lf 828753601236353050) (lf 3020136461)) (node (lf 57727112241161) (lf 954848888547082268) (lf 57727112241161) (lf 57727112241161)) (node (lf 98531217821735768226848774) (lf 954863182332723254) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 958563) (lf 1103489671985922086) (lf 958563) (lf 958563))) (node (node (lf 1220629) (lf 94567328825388) (lf 792724800862027814) (lf 1220629)) (node (lf 7449468971) (lf 5771788328) (lf 7449468971) (lf 7449468971)) (node (lf 15101141137) (lf 1116998268757917760) (lf 15101141137) (lf 15101141137)) (node (lf 16577847519) (lf 5903633718300100444168) (lf 16577847519) (lf 16577847519))) (node (node (lf 8043618172539877081226) (lf 1008908580172857402) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 135802102669479) (lf 136347495776296) (lf 135802102669479) (lf 135802102669479)) (node (lf 999920078253867210) (lf 1117015860944044118) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326247) (lf 999873891047030792) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 7231844334202947633172) (lf 2483134469)) (node (lf 11208532131) (lf 1117012562409111563) (lf 11208532131) (lf 11208532131)) (node (lf 106115691389089) (lf 109956934729780) (lf 106115691389089) (lf 106115691389089)) (node (lf 1108012517094375590) (lf 1103475377260806166) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 81605370723245044590002182) (lf 1008892087766876188) (lf 999900282681540634) (lf 81605370723245044590002182)) (node (lf 96218878664867) (lf 9150422815860589019164) (lf 96218878664867) (lf 96218878664867)) (node (lf 4899512329) (lf 8412724203990356328502) (lf 4899512329) (lf 4899512329)) (node (lf 2007219) (lf 1103503966308384816) (lf 2007219) (lf 2007219))) (node (node (lf 10256632915856606773254) (lf 105557411659787) (lf 792726999885283370) (lf 10256632915856606773254)) (node (lf 35737416622125) (lf 900822184887795752) (lf 35737416622125) (lf 35737416622125)) (node (lf 1744981) (lf 9150539933640156676168) (lf 1744981) (lf 1744981)) (node (lf 3547567) (lf 6272613635771236352008) (lf 3547567) (lf 3547567))) (node (node (lf 121506572230797) (lf 1008911878707740736) (lf 121506572230797) (lf 121506572230797)) (node (lf 16711622839) (lf 8412535047308448284716) (lf 16711622839) (lf 16711622839)) (node (lf 12913148743045081579550) (lf 9150612004428334268512) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3244337) (lf 8781316788803793485836) (lf 3244337) (lf 3244337)))) (node (node (node (lf 73735) (lf 3539307) (lf 6051225692985136201750) (lf 73735)) (node (lf 29140078338053) (lf 125351439925259) (lf 29140078338053) (lf 29140078338053)) (node (lf 14161584323) (lf 125351037157428) (lf 14161584323) (lf 14161584323)) (node (lf 61030076604459) (lf 1103489671180615706) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187857) (lf 102263641554984) (lf 828753601907441700) (lf 1187857)) (node (lf 59926672416805) (lf 9150539909450900865052) (lf 59926672416805) (lf 59926672416805)) (node (lf 113263322349706) (lf 900822187169611834) (lf 113263322349706) (lf 113263322349706)) (node (lf 2023543) (lf 134703328591940) (lf 2023543) (lf 2023543))) (node (node (lf 10805747849) (lf 126452897726516) (lf 1071978769453793374) (lf 10805747849)) (node (lf 12953460881) (lf 981894675969933352) (lf 12953460881) (lf 12953460881)) (node (lf 47834326425623) (lf 1026930673317609544) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260687) (lf 7010510420318724866056) (lf 3260687) (lf 3260687))) (node (node (lf 2214846487) (lf 1008916277022687304) (lf 2214846487) (lf 2214846487)) (node (lf 855787295844221098) (lf 8043681230626878980140) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 123709958095008) (lf 134702523547656) (lf 123709958095008) (lf 123709958095008)) (node (lf 3506491) (lf 828750301761896460) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 286731) (lf 3293511) (lf 828755799320117260) (lf 286731)) (node (lf 1318945) (lf 1035944471588290644) (lf 1318945) (lf 1318945)) (node (lf 106115691405495) (lf 981879283881033772) (lf 106115691405495) (lf 106115691405495)) (node (lf 107598678076771388835266596) (lf 1103478675124649996) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 221195) (lf 3375485) (lf 828750302701420570) (lf 221195)) (node (lf 127005875298467) (lf 1026906483658653724) (lf 127005875298467) (lf 127005875298467)) (node (lf 125908377182341) (lf 8412553067204515938358) (lf 125908377182341) (lf 125908377182341)) (node (lf 13503516619794991923246) (lf 1103489671851704356) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1812127763) (lf 94561490010123) (lf 1071957877390688292) (lf 1812127763)) (node (lf 8707709976289488486564) (lf 954857684640038952) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1827023) (lf 9150620990736868098106) (lf 1827023) (lf 1827023)) (node (lf 1007723) (lf 630578721601978376) (lf 1007723) (lf 1007723))) (node (node (lf 120407194837147) (lf 864793392096739386) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638307581975) (lf 1026940568519524392) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696389844702937114) (lf 9150611997831264501844) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3490077) (lf 999900281473581064) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335435) (lf 3342681) (lf 6125012668180596998164) (lf 1335435)) (node (lf 106113677893777) (lf 9329000534) (lf 106113677893777) (lf 106113677893777)) (node (lf 7084410014100092207262) (lf 900822184887795764) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 108203214782563847118798886) (lf 134702523645972) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 6346382602072256233604) (lf 774704907143184412) (lf 8781397861293667696666) (lf 6346382602072256233604)) (node (lf 57727649128457) (lf 1035913683047710748) (lf 57727649128457) (lf 57727649128457)) (node (lf 8486430125394151096454) (lf 8486457137089800208438) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 974931) (lf 1103512761730449446) (lf 974931) (lf 974931))) (node (node (lf 10182836931262867980292) (lf 1008900883859898412) (lf 909828290939273254) (lf 10182836931262867980292)) (node (lf 11879702699) (lf 126450682724392) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 1008911876761583680) (lf 1728595) (lf 1728595)) (node (lf 16510730430) (lf 6493929528659879837704) (lf 16510730430) (lf 16510730430))) (node (node (lf 15944730714125) (lf 1035930177937129530) (lf 15944730714125) (lf 15944730714125)) (node (lf 100617327796375) (lf 954857684640104492) (lf 100617327796375) (lf 100617327796375)) (node (lf 999919527894007962) (lf 126450951569494) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244331) (lf 5903624713299868942348) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630814725) (lf 3457381) (lf 6493992585651732906004) (lf 4630814725)) (node (lf 11476983971) (lf 1026943867054456843) (lf 11476983971) (lf 11476983971)) (node (lf 106115288670369) (lf 1035937872303685684) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731273498665) (lf 1103489670912180246) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1433745) (lf 1035913685531148316) (lf 6272640670563140157472) (lf 1433745)) (node (lf 6862972516324592599178) (lf 7822320292945868685340) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 110514274869385) (lf 8486529194683838267446) (lf 110514274869385) (lf 110514274869385)) (node (lf 1859795) (lf 134703329247300) (lf 1859795) (lf 1859795))) (node (node (lf 84023517546408279781031942) (lf 109960491499572) (lf 101166881767472) (lf 84023517546408279781031942)) (node (lf 35737416605713) (lf 1026922976333217832) (lf 35737416605713) (lf 35737416605713)) (node (lf 121510330785989) (lf 1035937872303800392) (lf 121510330785989) (lf 121510330785989)) (node (lf 3227913) (lf 6125057697579801018376) (lf 3227913) (lf 3227913))) (node (node (lf 103914654638221) (lf 1035933474257109003) (lf 103914654638221) (lf 103914654638221)) (node (lf 34638576050203) (lf 8264979109117012951084) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321423) (lf 1117018059967381604) (lf 15101321423) (lf 15101321423)) (node (lf 3391797) (lf 6051225687487578062860) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1122439) (lf 3309935) (lf 6272631657866327261206) (lf 1122439)) (node (lf 125905692565667) (lf 1117018061242564708) (lf 125905692565667) (lf 125905692565667)) (node (lf 15235342531) (lf 1008926169741606964) (lf 15235342531) (lf 15235342531)) (node (lf 109412288167125515646877738) (lf 1103473178908606496) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 2214731785) (lf 109960223064104) (lf 747687705076613156) (lf 2214731785)) (node (lf 11068532859376786292772) (lf 85769021210652) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5033730061) (lf 9150539925943575281722) (lf 5033730061) (lf 5033730061)) (node (lf 7986798679) (lf 1103512763877933126) (lf 7986798679) (lf 7986798679))) (node (node (lf 828750302433935496) (lf 9329000500) (lf 891820485338775620) (lf 828750302433935496)) (node (lf 3959857203) (lf 109958276907048) (lf 3959857203) (lf 3959857203)) (node (lf 8120885333) (lf 1117002666804592712) (lf 8120885333) (lf 8120885333)) (node (lf 3195157) (lf 8191102041038283653128) (lf 3195157) (lf 3195157))) (node (node (lf 4228112411) (lf 1035937874518523976) (lf 4228112411) (lf 4228112411)) (node (lf 855786745484361882) (lf 900814490588217388) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7181492323) (lf 1103490769484300296) (lf 7181492323) (lf 7181492323)) (node (lf 3244351) (lf 7453205258689818394636) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 548899) (lf 3375437) (lf 828759097855049740) (lf 548899)) (node (lf 10625612834976808796176) (lf 1117009264881107028) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691372719) (lf 9150593961442522431532) (lf 106115691372719) (lf 106115691372719)) (node (lf 1099008066820260036) (lf 1103490769752735756) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1269899) (lf 3473789) (lf 7453205266386399789082) (lf 1269899)) (node (lf 1035927981061849222) (lf 7379472334386467536924) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412670170696942895236) (lf 7822320307239519846454) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1958063) (lf 134701181108260) (lf 1958063) (lf 1958063))) (node (node (lf 12013707411) (lf 837764092583575563) (lf 6494019617145101828134) (lf 12013707411)) (node (lf 8707709976289488437388) (lf 1026915279751708712) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040714443) (lf 9150485886046581620800) (lf 16040714443) (lf 16040714443)) (node (lf 208915397509228) (lf 6051198663690790535176) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 102815008776339) (lf 900822189384204346) (lf 102815008776339) (lf 102815008776339)) (node (lf 11437512780695877238806) (lf 1026943867054456872) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610379350219) (lf 1008926169741606998) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244321) (lf 7453340364479616499720) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597603) (lf 3490139) (lf 7231817312605183361044) (lf 1597603)) (node (lf 15100813457) (lf 1008926172358901850) (lf 15100813457) (lf 15100813457)) (node (lf 175926223028256) (lf 102261695397940) (lf 175926223028256) (lf 175926223028256)) (node (lf 127008828350631) (lf 1103492969312894996) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 774704907278172292) (lf 837755301926486044) (lf 7453250302382673575962) (lf 774704907278172292)) (node (lf 32438613270563) (lf 7822239228152575868956) (lf 32438613270563) (lf 32438613270563)) (node (lf 1646665) (lf 1008906378532274230) (lf 1646665) (lf 1646665)) (node (lf 1007667) (lf 1103490771766001706) (lf 1007667) (lf 1007667))) (node (node (lf 14295408787) (lf 1035922481624170540) (lf 7305766428382346068006) (lf 14295408787)) (node (lf 11745452199) (lf 954863182198259752) (lf 11745452199) (lf 11745452199)) (node (lf 6107586627) (lf 9150620994035402981440) (lf 6107586627) (lf 6107586627)) (node (lf 3187075) (lf 5903651732698609958920) (lf 3187075) (lf 3187075))) (node (node (lf 1279038238836817932) (lf 102263910383674) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 7010591510958326464662) (lf 1035922479140732972) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305045) (lf 1008926170412744794) (lf 15101305045) (lf 15101305045)) (node (lf 3375405) (lf 6493920523659648335884) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221568645) (lf 3457383) (lf 7305658332095684329492) (lf 13221568645)) (node (lf 15235113123) (lf 123154631311456) (lf 15235113123) (lf 15235113123)) (node (lf 869299194036617376) (lf 981901273039798324) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 66527500738633) (lf 1103469879971020826) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1695883) (lf 1116978478823964700) (lf 7453232291282698944544) (lf 1695883)) (node (lf 837765199679471754) (lf 8486403079600620503068) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1663051) (lf 1116992771199942710) (lf 1663051) (lf 1663051)) (node (lf 2007157) (lf 16443179112) (lf 2007157) (lf 2007157))) (node (node (lf 100615985488019) (lf 9060401204) (lf 891817192172601406) (lf 100615985488019)) (node (lf 11215908654132681342992) (lf 900825483422728232) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1098999269653364884) (lf 8486484168583169130568) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3178765) (lf 7010501413119470108680) (lf 3178765) (lf 3178765))) (node (node (lf 6936696433977169445004) (lf 1116998268757737483) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11585104751532957843482) (lf 7822284272944942678060) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1008928926708908190) (lf 1103464381204840456) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522869) (lf 828747003226963980) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1122313) (lf 3391859) (lf 7010510428015306260502) (lf 1122313)) (node (lf 1026915284114751620) (lf 1117019160485757030) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1613893) (lf 1026943867054456884) (lf 1613893) (lf 1613893)) (node (lf 893035) (lf 1103486373048336416) (lf 893035) (lf 893035))) (node (node (lf 10805715085) (lf 119856096297000) (lf 7453250307880231714852) (lf 10805715085)) (node (lf 97318390292645) (lf 8412724189696705167388) (lf 97318390292645) (lf 97318390292645)) (node (lf 182526178574348) (lf 102261695627322) (lf 182526178574348) (lf 182526178574348)) (node (lf 16712130791) (lf 1103512764146368586) (lf 16712130791) (lf 16712130791))) (node (node (lf 101165808402568) (lf 837769595577647158) (lf 999907975907491910) (lf 101165808402568)) (node (lf 12550856883) (lf 1008922871206674472) (lf 12550856883) (lf 12550856883)) (node (lf 6510256201) (lf 1035944469373567060) (lf 6510256201) (lf 6510256201)) (node (lf 3227927) (lf 828755799051681800) (lf 3227927) (lf 3227927))) (node (node (lf 6375858207) (lf 109960491778120) (lf 6375858207) (lf 6375858207)) (node (lf 12953559213) (lf 8265096202707324796972) (lf 12953559213) (lf 12953559213)) (node (lf 15369789635) (lf 1103512759717183496) (lf 15369789635) (lf 15369789635)) (node (lf 3375425) (lf 828752500785184780) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204357) (lf 3539277) (lf 101164465848332) (lf 1204357)) (node (lf 106113677910173) (lf 119856096297046) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953575583) (lf 9150620983040286703660) (lf 12953575583) (lf 12953575583)) (node (lf 1099008066820014244) (lf 1103512759985618956) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 24740957921293) (lf 85771235328007) (lf 6493992588950267789338) (lf 24740957921293)) (node (lf 22542605918217) (lf 8486276978811053899804) (lf 22542605918217) (lf 22542605918217)) (node (lf 56630687899719) (lf 8412616117599299239990) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040960177) (lf 101166210785318) (lf 16040960177) (lf 16040960177))) (node (node (lf 14161207443) (lf 900814492802809900) (lf 7453250308979743342630) (lf 14161207443)) (node (lf 4228259887) (lf 100059182432296) (lf 4228259887) (lf 4228259887)) (node (lf 15101190345) (lf 954868681233039424) (lf 15101190345) (lf 15101190345)) (node (lf 1941725) (lf 7305577260705321746440) (lf 1941725) (lf 1941725))) (node (node (lf 6862900449933387776138) (lf 102260353220619) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015777091751) (lf 125351439925288) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245066955) (lf 1117012562409111638) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211559) (lf 7453376393276635529224) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 6125039689778361270292) (lf 1409359877)) (node (lf 1335331) (lf 1035947767908483083) (lf 1335331) (lf 1335331)) (node (lf 106115691421881) (lf 1008911876090232884) (lf 106115691421881) (lf 106115691421881)) (node (lf 135805189808295) (lf 1103466581167652886) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 647185) (lf 85770967367708) (lf 855785094605422618) (lf 647185)) (node (lf 90067113590792198824411146) (lf 819740901202378780) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7047028807) (lf 1116992771199778870) (lf 7047028807) (lf 7047028807)) (node (lf 111830139851395718072385586) (lf 134702523875376) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14295408773) (lf 1116987274916986924) (lf 909818391173873702) (lf 14295408773)) (node (lf 16040452263) (lf 1035927976698888232) (lf 16040452263) (lf 16040452263)) (node (lf 14295916691) (lf 8265096218100487585864) (lf 14295916691) (lf 14295916691)) (node (lf 3285391) (lf 7010456377123196321800) (lf 3285391) (lf 3285391))) (node (node (lf 86322065875085) (lf 900825487650652224) (lf 86322065875085) (lf 86322065875085)) (node (lf 9076653869361651826838) (lf 7379517379178834346028) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826911) (lf 9150621008329054142554) (lf 1826911) (lf 1826911)) (node (lf 3506477) (lf 7305577262904345001996) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11074183301) (lf 3391851) (lf 7305793440084505690132) (lf 11074183301)) (node (lf 29140078338083) (lf 1117015862219309152) (lf 29140078338083) (lf 29140078338083)) (node (lf 5033730115) (lf 116555346772020) (lf 5033730115) (lf 5033730115)) (node (lf 13282196222757368004680) (lf 1103475377529241626) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1433759) (lf 3489988619) (lf 999900283084193824) (lf 1433759)) (node (lf 24741897609229) (lf 8265096193911231774748) (lf 24741897609229) (lf 24741897609229)) (node (lf 7181262915) (lf 8043681238323460374586) (lf 7181262915) (lf 7181262915)) (node (lf 958517) (lf 1103503967247908926) (lf 958517) (lf 958517))) (node (node (lf 12416376981) (lf 123154362794036) (lf 1071965575314260038) (lf 12416376981)) (node (lf 12953460911) (lf 105560230330408) (lf 12953460911) (lf 12953460911)) (node (lf 6376054855) (lf 8486511190180933402696) (lf 6376054855) (lf 6376054855)) (node (lf 3293453) (lf 8781388844198808289288) (lf 3293453) (lf 3293453))) (node (node (lf 8117414155484147122316) (lf 954873081494143048) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 105015911276715) (lf 864785693569187884) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101321437) (lf 747672312786239496) (lf 15101321437) (lf 15101321437)) (node (lf 3359035) (lf 7453178237092054122508) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9740205152082650513412) (lf 3375481) (lf 828755799991205910) (lf 9740205152082650513412)) (node (lf 30239321546787) (lf 136347495776267) (lf 30239321546787) (lf 30239321546787)) (node (lf 6778691653) (lf 1035953265466703924) (lf 6778691653) (lf 6778691653)) (node (lf 892973) (lf 1103503965234642976) (lf 892973) (lf 892973))) (node (node (lf 11879456905) (lf 125351036780555) (lf 7305703376888051138596) (lf 11879456905)) (node (lf 130303739125901) (lf 1026906484061798428) (lf 130303739125901) (lf 130303739125901)) (node (lf 5302214727) (lf 9150566947541339553850) (lf 5302214727) (lf 5302214727)) (node (lf 16577781943) (lf 5682227753418909384712) (lf 16577781943) (lf 16577781943))) (node (node (lf 32437539397651) (lf 981884783653765174) (lf 32437539397651) (lf 32437539397651)) (node (lf 12550824083) (lf 1117009263874179112) (lf 12550824083) (lf 12550824083)) (node (lf 1549291054145634376) (lf 981901274113589332) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 3162395) (lf 828759097586614280) (lf 3162395) (lf 3162395))) (node (node (lf 14966595743) (lf 116557561380948) (lf 14966595743) (lf 14966595743)) (node (lf 1564735) (lf 9150539918246993887276) (lf 1564735) (lf 1564735)) (node (lf 1035953273856082082) (lf 1103464381473275916) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3522881) (lf 738667311682322444) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 7305658327697637818380) (lf 286725)) (node (lf 14966579351) (lf 1008922874092453972) (lf 14966579351) (lf 14966579351)) (node (lf 11732417495893935505438) (lf 94565114232876) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 107598678076773038304280644) (lf 747674511809495052) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 900799099506311300) (lf 3539321) (lf 6051252716781923729434) (lf 900799099506311300)) (node (lf 88859811120682653817520134) (lf 900805692213231644) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377215173) (lf 136347495776308) (lf 125908377215173) (lf 125908377215173)) (node (lf 13503516619794991923246) (lf 134702523777060) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1204243) (lf 136348502523944) (lf 909828290805055524) (lf 1204243)) (node (lf 103915460010125) (lf 94561490010152) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449862223) (lf 8486529196882861523002) (lf 7449862223) (lf 7449862223)) (node (lf 136905708437688) (lf 7010393326728413020168) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 85232590957989897410068490) (lf 1116992772206690358) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1387172460461588500) (lf 7114244136) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 50033349713947) (lf 9150593983432754987092) (lf 50033349713947) (lf 50033349713947)) (node (lf 3375389) (lf 8781442887394336833544) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335431) (lf 3178841) (lf 5682272796012252938260) (lf 1335431)) (node (lf 10805813393) (lf 126452897726550) (lf 10805813393) (lf 10805813393)) (node (lf 12819325087) (lf 1008906378532012084) (lf 12819325087) (lf 12819325087)) (node (lf 57731273252903) (lf 1103473178103300116) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 80999653353768227677749252) (lf 136348770959367) (lf 7010510430214329516058) (lf 80999653353768227677749252)) (node (lf 26940786647049) (lf 85767678754844) (lf 26940786647049) (lf 26940786647049)) (node (lf 98531217821735768159698950) (lf 8043735279319965663286) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 958547) (lf 1103490771497566246) (lf 958547) (lf 958547))) (node (node (lf 46731190509587) (lf 981879282806915083) (lf 855785095410728998) (lf 46731190509587)) (node (lf 4228243495) (lf 119852807651368) (lf 4228243495) (lf 4228243495)) (node (lf 1646737) (lf 981890278997311552) (lf 1646737) (lf 1646737)) (node (lf 16577716415) (lf 6051207670890045292552) (lf 16577716415) (lf 16577716415))) (node (node (lf 1286173) (lf 1008908580441292858) (lf 1286173) (lf 1286173)) (node (lf 135802102669463) (lf 819749693805723692) (lf 135802102669463) (lf 135802102669463)) (node (lf 999920078253867162) (lf 1035953265466703958) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3408169) (lf 1071931485487693832) (lf 3408169) (lf 3408169)))) (node (node (node (lf 4630618117) (lf 3375461) (lf 7305631310497920057364) (lf 4630618117)) (node (lf 11476967587) (lf 1117012563684425818) (lf 11476967587) (lf 11476967587)) (node (lf 106115691323553) (lf 981894675969933364) (lf 106115691323553) (lf 106115691323553)) (node (lf 1108016365720617126) (lf 1103478675795738646) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1187979) (lf 1026906486276390940) (lf 1071957876719599642) (lf 1187979)) (node (lf 102816082665643) (lf 8265006121918684200988) (lf 102816082665643) (lf 102816082665643)) (node (lf 57729259970569) (lf 8486511180285328752694) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023651) (lf 134701986414640) (lf 2023651) (lf 2023651))) (node (node (lf 10256777031044682629126) (lf 105562444922932) (lf 891813892698193962) (lf 10256777031044682629126)) (node (lf 35737416622121) (lf 102260353220648) (lf 35737416622121) (lf 35737416622121)) (node (lf 5704933397) (lf 981894675970048072) (lf 5704933397) (lf 5704933397)) (node (lf 3383707) (lf 6493974564656153624584) (lf 3383707) (lf 3383707))) (node (node (lf 88521223348365) (lf 1026926277217255488) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711688377) (lf 819749697295401004) (lf 16711688377) (lf 16711688377)) (node (lf 123710025195727) (lf 9150621011627589025888) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260721) (lf 5682272791614206427148) (lf 3260721) (lf 3260721)))) (node (node (node (lf 188423) (lf 3162479) (lf 6272586621870053474326) (lf 188423)) (node (lf 55528894341157) (lf 125353654567012) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235326147) (lf 126450683002932) (lf 15235326147) (lf 15235326147)) (node (lf 109412288176133265261609034) (lf 999883787524096026) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1140957193) (lf 102263909990440) (lf 7010510435711887654948) (lf 1140957193)) (node (lf 59926672416781) (lf 1008892084881113116) (lf 59926672416781) (lf 59926672416781)) (node (lf 119860593516682) (lf 9150485882748046737466) (lf 119860593516682) (lf 119860593516682)) (node (lf 8121147495) (lf 1103512763743715396) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416458901) (lf 126450682724363) (lf 130854232637544) (lf 12416458901)) (node (lf 864788446912544912) (lf 1008916274136809512) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232641372183) (lf 9150611991234194735176) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293455) (lf 7231871349203642138632) (lf 3293455) (lf 3293455))) (node (node (lf 4228128799) (lf 1026930675263766600) (lf 4228128799) (lf 4228128799)) (node (lf 855787295844221082) (lf 8265042159511796252716) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1859683) (lf 1103486371437723656) (lf 1859683) (lf 1859683)) (node (lf 3522875) (lf 7010483400919983849484) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548875) (lf 3342663) (lf 7010528436916257636364) (lf 548875)) (node (lf 35736342749213) (lf 1035944469373550603) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115691405487) (lf 9150566939844758159404) (lf 106115691405487) (lf 106115691405487)) (node (lf 107598678076773038304034852) (lf 134702523580428) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 352267) (lf 3391869) (lf 7010483408616565243930) (lf 352267)) (node (lf 127005875364007) (lf 1035913683047612444) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026937276696404162) (lf 9150422830154240180278) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1958119) (lf 1103490771363348516) (lf 1958119) (lf 1958119))) (node (node (lf 3422773267) (lf 94567328546860) (lf 882795693897973796) (lf 3422773267)) (node (lf 8707655931444491223180) (lf 94563771711528) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1958095) (lf 1116994970223198266) (lf 1958095) (lf 1958095)) (node (lf 1007707) (lf 5534689829625983565832) (lf 1007707) (lf 1007707))) (node (node (lf 102814874558611) (lf 864793392365174842) (lf 102814874558611) (lf 102814874558611)) (node (lf 65425170161703) (lf 1035947767908483112) (lf 65425170161703) (lf 65425170161703)) (node (lf 12765696388194831515674) (lf 1035944469642133588) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3522845) (lf 101164197412872) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597579) (lf 3359067) (lf 6272586620770541846548) (lf 1597579)) (node (lf 123705863938193) (lf 136348502523990) (lf 123705863938193) (lf 123705863938193)) (node (lf 1581121) (lf 102260353220660) (lf 1581121) (lf 1581121)) (node (lf 108203214782563297027211302) (lf 1103486372243030036) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 702640716170477700) (lf 85771235524636) (lf 6494019610548032061466) (lf 702640716170477700)) (node (lf 10920940892388331913224) (lf 85769020932124) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1035937878814244998) (lf 954863183674900534) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 974899) (lf 1103478677137915946) (lf 974899) (lf 974899))) (node (node (lf 10182981046450943836164) (lf 1026915282369413164) (lf 999900283486847014) (lf 10182981046450943836164)) (node (lf 11879702695) (lf 136347495333928) (lf 11879702695) (lf 11879702695)) (node (lf 5839167571) (lf 9150593972437638709312) (lf 5839167571) (lf 5839167571)) (node (lf 16510599358) (lf 7010438362724686807048) (lf 16510599358) (lf 16510599358))) (node (node (lf 18143888187405) (lf 1035930175722176523) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015642742935) (lf 94563771777068) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305051) (lf 1117019159478976598) (lf 15101305051) (lf 15101305051)) (node (lf 3260715) (lf 6051198665889813790732) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9463472261) (lf 3506533) (lf 6272640663966070390804) (lf 9463472261)) (node (lf 12013854883) (lf 1035951068658057312) (lf 12013854883) (lf 12013854883)) (node (lf 869299194305118384) (lf 109958276907060) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 66527500755017) (lf 1103490770423824406) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1695889) (lf 85771235967004) (lf 6494001599448057430048) (lf 1695889)) (node (lf 783720904639398026) (lf 900805693153017884) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13490512009) (lf 1026920777712959542) (lf 13490512009) (lf 13490512009)) (node (lf 1859763) (lf 134703463465030) (lf 1859763) (lf 1859763))) (node (node (lf 10671546515) (lf 116557292929076) (lf 7453376415266868084784) (lf 10671546515)) (node (lf 35737416572945) (lf 1035930175722176552) (lf 35737416572945) (lf 35737416572945)) (node (lf 117112149942421) (lf 109958277021768) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260681) (lf 6272631650169745866760) (lf 3260681) (lf 3260681))) (node (node (lf 121506840682637) (lf 1035933476740448320) (lf 121506840682637) (lf 121506840682637)) (node (lf 32439015923739) (lf 8412553061706957799468) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101321375) (lf 1117019159479009382) (lf 15101321375) (lf 15101321375)) (node (lf 3424565) (lf 6125012663782550487052) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1237127) (lf 3342703) (lf 738672809240461334) (lf 1237127)) (node (lf 125905692565637) (lf 126452897759334) (lf 125905692565637) (lf 125905692565637)) (node (lf 14161633475) (lf 1026940568519524404) (lf 14161633475) (lf 14161633475)) (node (lf 109412288176132714901618730) (lf 1103475377931894816) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 3288473609) (lf 116557292929064) (lf 6494019616045590200356) (lf 3288473609)) (node (lf 11068532859376786292748) (lf 1116978477548617756) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 7315480589) (lf 981886979388653626) (lf 7315480589) (lf 7315480589)) (node (lf 7986798647) (lf 999910175803162698) (lf 7986798647) (lf 7986798647))) (node (node (lf 87970997764232) (lf 136348502523956) (lf 999906876395864132) (lf 87970997764232)) (node (lf 3557187619) (lf 1117002666804314152) (lf 3557187619) (lf 3557187619)) (node (lf 6510272585) (lf 981901273039814740) (lf 6510272585) (lf 6510272585)) (node (lf 3227925) (lf 747672311913824264) (lf 3227925) (lf 3227925))) (node (node (lf 6375596059) (lf 1035937872303685643) (lf 6375596059) (lf 6375596059)) (node (lf 12953559227) (lf 9150485875051465343020) (lf 12953559227) (lf 12953559227)) (node (lf 7181459523) (lf 1103492968507588616) (lf 7181459523) (lf 7181459523)) (node (lf 3277119) (lf 720652913172807692) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440973) (lf 7010555458514021908492) (lf 77978150488493595035746308)) (node (lf 10625756950164884652048) (lf 1117009263874179083) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115691372703) (lf 8486529189186280128556) (lf 106115691372703) (lf 106115691372703)) (node (lf 1099008066820260004) (lf 1103492968776024076) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1400971) (lf 3506557) (lf 720660609754202138) (lf 1400971)) (node (lf 1035927981531652230) (lf 7822194192156302082076) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1026937276495052932) (lf 900819986804178998) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911055) (lf 1103512761596231716) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161191059) (lf 837764098019508268) (lf 828755801064947750) (lf 14161191059)) (node (lf 1433647) (lf 1035922479140667432) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 954868679890862144) (lf 14966972615) (lf 14966972615)) (node (lf 2007277) (lf 6124985639985762959368) (lf 2007277) (lf 2007277))) (node (node (lf 120407194820755) (lf 954865381221548043) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015777091763) (lf 1035951066443415592) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610379350171) (lf 1026940568519524438) (lf 122610379350171) (lf 122610379350171)) (node (lf 3277089) (lf 7305793433487435923464) (lf 3277089) (lf 3277089)))) (node (node (node (lf 7158066364012550996100) (lf 3539291) (lf 7305604288900155785236) (lf 7158066364012550996100)) (node (lf 15101075617) (lf 1008926172627337306) (lf 15101075617) (lf 15101075617)) (node (lf 1441187619047604256) (lf 1116994970222805044) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 135805726941383) (lf 1103503964429336596) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 139275) (lf 864776899690758172) (lf 765696606027989018) (lf 139275)) (node (lf 58827831877675) (lf 819740899860201500) (lf 58827831877675) (lf 58827831877675)) (node (lf 4899528773) (lf 1026920777310191670) (lf 4899528773) (lf 4899528773)) (node (lf 811091) (lf 1103492970789290026) (lf 811091) (lf 811091))) (node (node (lf 117108525670547) (lf 94565113888779) (lf 7453340380972290916390) (lf 117108525670547)) (node (lf 12819226795) (lf 100061329932328) (lf 12819226795) (lf 12819226795)) (node (lf 6107586579) (lf 1116998268758081600) (lf 6107586579) (lf 6107586579)) (node (lf 3195139) (lf 6051225685288554807304) (lf 3195139) (lf 3195139))) (node (node (lf 1279039888305586188) (lf 1116994971229945914) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 9076653869361651925158) (lf 94565113954348) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101304989) (lf 9150593986731289870426) (lf 15101304989) (lf 15101304989)) (node (lf 3391789) (lf 828743704692031500) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10000375941) (lf 3309929) (lf 7453232284685629177876) (lf 10000375941)) (node (lf 8338730055520019054755) (lf 1117015860944044039) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 869298094524989600) (lf 1008922871206674484) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 66527500738601) (lf 1103472078994309146) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1302663) (lf 94567060045864) (lf 747685506053357600) (lf 1302663)) (node (lf 1417261) (lf 900805694495195164) (lf 1417261) (lf 1417261)) (node (lf 6107553867) (lf 9150449853951027707962) (lf 6107553867) (lf 6107553867)) (node (lf 991349) (lf 134706147819630) (lf 991349) (lf 991349))) (node (node (lf 819742003734659206) (lf 9328836660) (lf 999906881764573252) (lf 819742003734659206)) (node (lf 11215908654132681310224) (lf 105558888153128) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1098995421161226388) (lf 981894677043822664) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3195149) (lf 7305649318299359805448) (lf 3195149) (lf 3195149))) (node (node (lf 8117288054694580748428) (lf 1116998270033264704) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11585104749883086422042) (lf 864785692227010604) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1843297) (lf 1103466580228128776) (lf 1843297) (lf 1843297)) (node (lf 3359031) (lf 7010456379322219577356) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9740061023700435124228) (lf 3424627) (lf 7305658333195195957270) (lf 9740061023700435124228)) (node (lf 125355399856260) (lf 1117019159478976523) (lf 125355399856260) (lf 125355399856260)) (node (lf 5704851525) (lf 1035951066443415604) (lf 5704851525) (lf 5704851525)) (node (lf 7315742765) (lf 1103489671583268896) (lf 7315742765) (lf 7315742765))) (node (node (lf 11879456909) (lf 123154362794024) (lf 765702103586127908) (lf 11879456909)) (node (lf 97318390292621) (lf 1008892085552283676) (lf 97318390292621) (lf 97318390292621)) (node (lf 1495254454881517580) (lf 1116994970223034426) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 16712130743) (lf 134705073422430) (lf 16712130743) (lf 16712130743))) (node (node (lf 101165808386184) (lf 900819990092513334) (lf 1071965570348154950) (lf 101165808386184)) (node (lf 12282388643) (lf 1026937269984591912) (lf 12282388643) (lf 12282388643)) (node (lf 8120967253) (lf 116555346788436) (lf 8120967253) (lf 8120967253)) (node (lf 3277079) (lf 7010528434717234380808) (lf 3277079) (lf 3277079))) (node (node (lf 10805829787) (lf 1117002667811340360) (lf 10805829787) (lf 10805829787)) (node (lf 12953559197) (lf 8412670155297269645356) (lf 12953559197) (lf 12953559197)) (node (lf 15369789603) (lf 666609718516678668) (lf 15369789603) (lf 15369789603)) (node (lf 3408193) (lf 7010501415318493364236) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 7453376395475658784780) (lf 1335429)) (node (lf 123705863954589) (lf 123154362794070) (lf 123705863954589) (lf 123705863954589)) (node (lf 105015911309487) (lf 1116987273641803820) (lf 105015911309487) (lf 105015911309487)) (node (lf 1892455) (lf 1103464382010146836) (lf 1892455) (lf 1892455))) (node (node (lf 3020038157) (lf 100064886702087) (lf 7453223280784909303834) (lf 3020038157)) (node (lf 57727112241189) (lf 774704904928591900) (lf 57727112241189) (lf 57727112241189)) (node (lf 98530627489893313900199942) (lf 8486403093894271664182) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958065) (lf 134702523793446) (lf 1958065) (lf 1958065))) (node (node (lf 12013756563) (lf 954857684640038923) (lf 765703203097755686) (lf 12013756563)) (node (lf 7449485359) (lf 102258474123304) (lf 7449485359) (lf 7449485359)) (node (lf 1695945) (lf 9150539929242110165056) (lf 1695945) (lf 1695945)) (node (lf 1941693) (lf 8191020976244990836744) (lf 1941693) (lf 1941693))) (node (node (lf 8043492070650799079562) (lf 102263910219834) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015777091735) (lf 1117018059967332392) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245066907) (lf 1026943867054456918) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227943) (lf 8191246156226359771144) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483101701) (lf 3342687) (lf 6272613642368306118676) (lf 2483101701)) (node (lf 2617548835) (lf 1035947770391609434) (lf 2617548835) (lf 2617548835)) (node (lf 106115691421873) (lf 1026926274868150324) (lf 106115691421873) (lf 106115691421873)) (node (lf 1108016365720846534) (lf 1103469879702585366) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 253963) (lf 85771235803164) (lf 882806692369694746) (lf 253963)) (node (lf 90068884478223274941366282) (lf 9150404801462079504412) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 4899528713) (lf 8265123229802647207990) (lf 4899528713) (lf 4899528713)) (node (lf 2023669) (lf 1103486374122078256) (lf 2023669) (lf 2023669))) (node (node (lf 117108525670533) (lf 100064886702132) (lf 8781559997477323096102) (lf 117108525670533)) (node (lf 16040583343) (lf 100062672109608) (lf 16040583343) (lf 16040583343)) (node (lf 14698569923) (lf 8412670170690432434248) (lf 14698569923) (lf 14698569923)) (node (lf 3318163) (lf 7305604282303086018568) (lf 3318163) (lf 3318163))) (node (node (lf 103914386186389) (lf 954868683179196480) (lf 103914386186389) (lf 103914386186389)) (node (lf 9076653868811560468630) (lf 7822239236948668891180) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690034775) (lf 1117012562409242714) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522861) (lf 7453151215494289850380) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13221666949) (lf 3441003) (lf 891794097059708948) (lf 13221666949)) (node (lf 29140078370853) (lf 1035953267681312868) (lf 29140078370853) (lf 29140078370853)) (node (lf 5033746499) (lf 1117009263874179124) (lf 5033746499) (lf 5033746499)) (node (lf 13282128667113555558440) (lf 1103478676064174106) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1695903) (lf 9328558120) (lf 891800694129475616) (lf 1695903)) (node (lf 59926403964965) (lf 8412670146501176623132) (lf 59926403964965) (lf 59926403964965)) (node (lf 7181393995) (lf 8265042167208377647162) (lf 7181393995) (lf 7181393995)) (node (lf 2040053) (lf 134702925938750) (lf 2040053) (lf 2040053))) (node (node (lf 10805764233) (lf 123154631229492) (lf 999910180299456586) (lf 10805764233)) (node (lf 106114751766673) (lf 1116998268757737512) (lf 106114751766673) (lf 106114751766673)) (node (lf 7986733143) (lf 1008916274808094792) (lf 7986733143) (lf 7986733143)) (node (lf 3162383) (lf 6272640657369000624136) (lf 3162383) (lf 3162383))) (node (node (lf 8117414157133615890572) (lf 109960223178824) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 105015911276699) (lf 9150449846254446313516) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025212065) (lf 1103473177297993736) (lf 123710025212065) (lf 123710025212065)) (node (lf 3391803) (lf 6051252709085342334988) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9740205152083120300038) (lf 3408249) (lf 7453250300183650320406) (lf 9740205152083120300038)) (node (lf 56628003282983) (lf 136348770959466) (lf 56628003282983) (lf 56628003282983)) (node (lf 97926681115941660810297348) (lf 125351439925300) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1941733) (lf 134700912672800) (lf 1941733) (lf 1941733))) (node (node (lf 1187977) (lf 125353654517800) (lf 7453277329477995986980) (lf 1187977)) (node (lf 103915728511141) (lf 9150611967044938924060) (lf 103915728511141) (lf 103915728511141)) (node (lf 6375989323) (lf 8412724206189379584058) (lf 6375989323) (lf 6375989323)) (node (lf 2039929) (lf 5903588682303826657288) (lf 2039929) (lf 2039929))) (node (node (lf 50031738724379) (lf 1008906381149601846) (lf 50031738724379) (lf 50031738724379)) (node (lf 837769598262853778) (lf 119852807929896) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1549304248285167688) (lf 9150566961834990714964) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 3195163) (lf 7010555456314998652936) (lf 3195163) (lf 3195163))) (node (node (lf 10671579287) (lf 981901276328181844) (lf 10671579287) (lf 10671579287)) (node (lf 35738356244535) (lf 981879282807259180) (lf 35738356244535) (lf 35738356244535)) (node (lf 1876069) (lf 1103466580496564236) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 6272640659568023879692) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 548869) (lf 3227975) (lf 7453232280287582666764) (lf 548869)) (node (lf 14966841503) (lf 1026937269984591883) (lf 14966841503) (lf 14966841503)) (node (lf 11732417495893667069982) (lf 1116987273641639980) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 107598678076773038304280612) (lf 1103473177566429196) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1138699) (lf 3187075) (lf 6125039693076896153626) (lf 1138699)) (node (lf 88859811120685952419553286) (lf 85767678656540) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 117111478853765) (lf 7379535399074901999670) (lf 117111478853765) (lf 117111478853765)) (node (lf 1648378493627121710) (lf 101166076616740) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 1543675923) (lf 136347495235595) (lf 999900283352629284) (lf 1543675923)) (node (lf 130303739076749) (lf 819749693805658152) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695947) (lf 1026922976736215098) (lf 1695947) (lf 1695947)) (node (lf 136905708437688) (lf 7231754255613330292744) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 87421711769747) (lf 1116992771199516683) (lf 87421711769747) (lf 87421711769747)) (node (lf 1499191) (lf 136347495612456) (lf 1499191) (lf 1499191)) (node (lf 12765696389844703002698) (lf 8486529211176512684116) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3440925) (lf 891813890416492552) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597575) (lf 3227993) (lf 6051207677487115059220) (lf 1597575)) (node (lf 12953329821) (lf 126450683002891) (lf 12953329821) (lf 12953329821)) (node (lf 12819292335) (lf 1026920777309929524) (lf 12819292335) (lf 12819292335)) (node (lf 61029808136231) (lf 1103475377126588436) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 95118293082253) (lf 85770966990876) (lf 7305658335394219212826) (lf 95118293082253)) (node (lf 57727649128485) (lf 1008892084880834588) (lf 57727649128485) (lf 57727649128485)) (node (lf 127007486189767) (lf 8265096208204882935862) (lf 127007486189767) (lf 127007486189767)) (node (lf 1007735) (lf 1103492970520854566) (lf 1007735) (lf 1007735))) (node (node (lf 46731190509573) (lf 981879286095626284) (lf 882806693175001126) (lf 46731190509573)) (node (lf 7449468967) (lf 123151745187880) (lf 7449468967) (lf 7449468967)) (node (lf 1843345) (lf 9150566950839874437184) (lf 1843345) (lf 1843345)) (node (lf 16040845503) (lf 6124994647185017716744) (lf 16040845503) (lf 16040845503))) (node (node (lf 18143888236565) (lf 1026922976333217803) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015642841255) (lf 837764092583641132) (lf 105015642841255) (lf 105015642841255)) (node (lf 999920078253801626) (lf 125351439925334) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3162411) (lf 5534689831825006821388) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483200005) (lf 3391845) (lf 7453205263087864905748) (lf 2483200005)) (node (lf 12013838499) (lf 1026943867054456839) (lf 12013838499) (lf 12013838499)) (node (lf 106115557171377) (lf 1008916274136809524) (lf 106115557171377) (lf 106115557171377)) (node (lf 66527500755045) (lf 134702523662358) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1187975) (lf 1035913685262712860) (lf 7453340374375221149722) (lf 1187975)) (node (lf 102815948431523) (lf 864776897476165660) (lf 102815948431523) (lf 102815948431523)) (node (lf 7047028745) (lf 1008906379203444790) (lf 7047028745) (lf 7047028745)) (node (lf 2023635) (lf 96765278486576) (lf 2023635) (lf 2023635))) (node (node (lf 10256777044238822162438) (lf 109960223064116) (lf 909828291207708714) (lf 10256777044238822162438)) (node (lf 35737416605737) (lf 981886979388424232) (lf 35737416605737) (lf 35737416605737)) (node (lf 5704818709) (lf 1008916274136924232) (lf 5704818709) (lf 5704818709)) (node (lf 3178761) (lf 7305631303900850290696) (lf 3178761) (lf 3178761))) (node (node (lf 103914654638229) (lf 1026926277485690944) (lf 103914654638229) (lf 103914654638229)) (node (lf 136352328261814) (lf 9150404810258172526636) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101321435) (lf 1117015860944126048) (lf 15101321435) (lf 15101321435)) (node (lf 3309873) (lf 6051207673089068548108) (lf 3309873) (lf 3309873)))) (node (node (node (lf 319495) (lf 3244399) (lf 828747003898052630) (lf 319495)) (node (lf 88253503491431971867082756) (lf 1117018060974129252) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13624729795) (lf 7114244148) (lf 13624729795) (lf 13624729795)) (node (lf 109412288176133265261609002) (lf 134700510019610) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 2214731789) (lf 105562176487464) (lf 7305658340891777351716) (lf 2214731789)) (node (lf 59926403915789) (lf 1026906483659030556) (lf 59926403915789) (lf 59926403915789)) (node (lf 119860392116362) (lf 8412670162993851039802) (lf 119860392116362) (lf 119860392116362)) (node (lf 8121147479) (lf 1103503967784779846) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416360585) (lf 126453166161972) (lf 891817186803892286) (lf 12416360585)) (node (lf 1466419) (lf 1026930672914726952) (lf 1466419) (lf 1466419)) (node (lf 6510272597) (lf 1035937872572366920) (lf 6510272597) (lf 6510272597)) (node (lf 3326223) (lf 7305658325498614562824) (lf 3326223) (lf 3326223))) (node (node (lf 6375612447) (lf 1026930672914726923) (lf 6375612447) (lf 6375612447)) (node (lf 855787295844155546) (lf 8412616112101741101100) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6913040483) (lf 1103489669972656136) (lf 6913040483) (lf 6913040483)) (node (lf 3162431) (lf 7231844329804901122060) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 286739) (lf 3162443) (lf 7453250294686092181516) (lf 286739)) (node (lf 53330676293661) (lf 1035944471856726100) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691405471) (lf 8412724198492798189612) (lf 106115691405471) (lf 106115691405471)) (node (lf 125909316706469) (lf 1103486371706159116) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 614411) (lf 3416479) (lf 7231844337501482516506) (lf 614411)) (node (lf 819750800901554310) (lf 85769020833820) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 954873085387358340) (lf 7822284278442500816950) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040911023) (lf 1103492970386636836) (lf 16040911023) (lf 16040911023))) (node (node (lf 10134659219) (lf 819749699241558060) (lf 891802893152731172) (lf 10134659219)) (node (lf 8707709976289488486540) (lf 981879282806915112) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13893198023) (lf 900825484362317888) (lf 13893198023) (lf 13893198023)) (node (lf 1007675) (lf 5682263782215928414216) (lf 1007675) (lf 1007675))) (node (node (lf 120407060603027) (lf 900822189115768890) (lf 120407060603027) (lf 120407060603027)) (node (lf 11437512784544503578662) (lf 119853881704488) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 104576584825607806998102042) (lf 9150621005030519259220) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3178785) (lf 1071957875511640072) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335443) (lf 3440987) (lf 828747003763834900) (lf 1335443)) (node (lf 123708011454621) (lf 136347495612427) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738356162593) (lf 1008908577555300404) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143526599) (lf 1103489670777962516) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 774698310208405636) (lf 819740903148535836) (lf 828755800259641370) (lf 774698310208405636)) (node (lf 1400875) (lf 1116978477548339228) (lf 1400875) (lf 1400875)) (node (lf 1035941177416278150) (lf 9150539923744552026166) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1007715) (lf 134702523826218) (lf 1007715) (lf 1007715))) (node (node (lf 10182981059645083369476) (lf 1035922481355735084) (lf 101166210678822) (lf 10182981059645083369476)) (node (lf 12819243183) (lf 837769590141796392) (lf 12819243183) (lf 12819243183)) (node (lf 6107603027) (lf 1026926275271098432) (lf 6107603027) (lf 6107603027)) (node (lf 15973728446) (lf 7305586267904576503816) (lf 15973728446) (lf 15973728446))) (node (node (lf 1279039888305635348) (lf 1035930178205564986) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 135802505322647) (lf 1008900880973856812) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832853205) (lf 136347495776342) (lf 14832853205) (lf 14832853205)) (node (lf 3309867) (lf 6124985642184786214924) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000343173) (lf 3539301) (lf 6494001592850987663380) (lf 10000343173)) (node (lf 15235080355) (lf 1035951066443415563) (lf 15235080355) (lf 15235080355)) (node (lf 869299194305118368) (lf 1117002666804314164) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 66527500754985) (lf 1103503964563554326) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1302667) (lf 1116978478555529244) (lf 828753601639006240) (lf 1302667)) (node (lf 837765199746654346) (lf 8043681221830785957916) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 13490495625) (lf 9150611981338590085174) (lf 13490495625) (lf 13490495625)) (node (lf 1728691) (lf 134703731900490) (lf 1728691) (lf 1728691))) (node (node (lf 12282159251) (lf 116553870114827) (lf 891809490222497840) (lf 12282159251)) (node (lf 91880723694654925561987088) (lf 102261695397928) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 121510330671253) (lf 1117002666804428872) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293449) (lf 6493992579054663139336) (lf 3293449) (lf 3293449))) (node (node (lf 103914386137229) (lf 105562445267008) (lf 103914386137229) (lf 103914386137229)) (node (lf 11585104751532957909034) (lf 837764095804915756) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14967070927) (lf 1103458883646619656) (lf 14967070927) (lf 14967070927)) (node (lf 3473717) (lf 6272586616372495335436) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1368199) (lf 3482023) (lf 6494001593950499291158) (lf 1368199)) (node (lf 94569074278532) (lf 126450951569419) (lf 94569074278532) (lf 94569074278532)) (node (lf 15235375299) (lf 119853881704500) (lf 15235375299) (lf 15235375299)) (node (lf 1941613) (lf 1103478676466827296) (lf 1941613) (lf 1941613))) (node (node (lf 3288604689) (lf 116557561364520) (lf 828755800930730020) (lf 3288604689)) (node (lf 11068532857727317475340) (lf 981870487788011548) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7315431437) (lf 1008908577555529786) (lf 7315431437) (lf 7315431437)) (node (lf 7986667575) (lf 1103503968053215306) (lf 7986667575) (lf 7986667575))) (node (node (lf 101165808402580) (lf 136347495333899) (lf 909835983359918150) (lf 101165808402580)) (node (lf 3959873587) (lf 116554004594728) (lf 3959873587) (lf 3959873587)) (node (lf 8120967255) (lf 1008922871206690900) (lf 8120967255) (lf 8120967255)) (node (lf 3162391) (lf 8781397851398063046664) (lf 3162391) (lf 3162391))) (node (node (lf 4228112407) (lf 1035937874786959432) (lf 4228112407) (lf 4228112407)) (node (lf 12685107373) (lf 954857684774584364) (lf 12685107373) (lf 12685107373)) (node (lf 7181459491) (lf 1103503963624030216) (lf 7181459491) (lf 7181459491)) (node (lf 3309887) (lf 6125057699778824273932) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1106053) (lf 3457357) (lf 792710507210866700) (lf 1106053)) (node (lf 10625756967207516225552) (lf 1117009265149542484) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12953575607) (lf 1026915280154820652) (lf 12953575607) (lf 12953575607)) (node (lf 1099004218327990436) (lf 1103503963892465676) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1663115) (lf 3539325) (lf 6125057707475405668378) (lf 1663115)) (node (lf 8486322024707295297670) (lf 774704903586414620) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1026937276696404100) (lf 8043681236124437119030) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16040911023) (lf 1103475378334548006) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403111059) (lf 864785695783780396) (lf 7010528451209908797478) (lf 10403111059)) (node (lf 3288719403) (lf 94565113888808) (lf 3288719403) (lf 3288719403)) (node (lf 16040714439) (lf 8265096213702441074752) (lf 16040714439) (lf 16040714439)) (node (lf 2007261) (lf 6493920521460625080328) (lf 2007261) (lf 2007261))) (node (node (lf 120409073901723) (lf 954865384912748602) (lf 120409073901723) (lf 120409073901723)) (node (lf 101717107957927) (lf 1117015860944044072) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439179) (lf 1035947767908483158) (lf 121510733439179) (lf 121510733439179)) (node (lf 3195173) (lf 8191237149027105013768) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1089541) (lf 3244383) (lf 7453178241490100633620) (lf 1089541)) (node (lf 123708011454609) (lf 1026940568519524363) (lf 123708011454609) (lf 123708011454609)) (node (lf 1441187619047604256) (lf 900825483422728244) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 135805726941351) (lf 134700107366420) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 253969) (lf 900805696709787676) (lf 7453277323980437848090) (lf 253969)) (node (lf 58827831894059) (lf 8264961085922410414108) (lf 58827831894059) (lf 58827831894059)) (node (lf 57729259987013) (lf 1035927976699150390) (lf 57729259987013) (lf 57729259987013)) (node (lf 811059) (lf 134701583761450) (lf 811059) (lf 811059))) (node (node (lf 10537312389) (lf 94567328989228) (lf 7453376409769309945894) (lf 10537312389)) (node (lf 16040452267) (lf 1008906378532012072) (lf 16040452267) (lf 16040452267)) (node (lf 14698586323) (lf 954873077937373256) (lf 14698586323) (lf 14698586323)) (node (lf 3252619) (lf 6125012661583527231496) (lf 3252619) (lf 3252619))) (node (node (lf 88521223397525) (lf 1116994970222805003) (lf 88521223397525) (lf 88521223397525)) (node (lf 9076653869361651925142) (lf 1116987273641361452) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832803997) (lf 1026940568922259546) (lf 14832803997) (lf 14832803997)) (node (lf 3440941) (lf 7010429357724455305228) (lf 3440941) (lf 3440941)))) (node (node (node (lf 11074117765) (lf 3342697) (lf 747678908983590932) (lf 11074117765)) (node (lf 1351717) (lf 1117015861950873696) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 1026937269984591924) (lf 1597507) (lf 1597507)) (node (lf 57731139051561) (lf 1103473178505953306) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1433735) (lf 94567328481320) (lf 828755800662294560) (lf 1433735)) (node (lf 26941055131685) (lf 9150485866255372320796) (lf 26941055131685) (lf 26941055131685)) (node (lf 7181295691) (lf 7822320309438543102010) (lf 7181295691) (lf 7181295691)) (node (lf 958565) (lf 1103489673596534846) (lf 958565) (lf 958565))) (node (node (lf 10805764245) (lf 119852807651339) (lf 999907981276201030) (lf 10805764245)) (node (lf 106114751783085) (lf 1008911876090232872) (lf 106114751783085) (lf 106114751783085)) (node (lf 9003002017000365523092) (lf 9150566955237920948296) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244301) (lf 7453223270889304653832) (lf 3244301) (lf 3244301))) (node (node (lf 8117414157133615939732) (lf 954873077803057159) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 105016045559979) (lf 8412580083304722071596) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510338081) (lf 1103469878763061256) (lf 6510338081) (lf 6510338081)) (node (lf 3408183) (lf 7231817308207136849932) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9740205138888510980100) (lf 3473779) (lf 747680008495218710) (lf 9740205138888510980100)) (node (lf 1026915284114751620) (lf 1117019160754192486) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6778593349) (lf 123152416636980) (lf 6778593349) (lf 6778593349)) (node (lf 893029) (lf 1103490771094913056) (lf 893029) (lf 893029))) (node (node (lf 1187981) (lf 123154631229480) (lf 828759099465662500) (lf 1187981)) (node (lf 103915460059301) (lf 9150593952646429409308) (lf 103915460059301) (lf 103915460059301)) (node (lf 182526178525196) (lf 8412697184591615311930) (lf 182526178525196) (lf 182526178525196)) (node (lf 2023655) (lf 134706147213416) (lf 2023655) (lf 2023655))) (node (node (lf 1269787) (lf 954863185889493046) (lf 1071967769371410506) (lf 1269787)) (node (lf 12282388627) (lf 1035944469373550632) (lf 12282388627) (lf 12282388627)) (node (lf 8120868937) (lf 1117009263874195540) (lf 8120868937) (lf 8120868937)) (node (lf 3293463) (lf 7305676339897124077576) (lf 3293463) (lf 3293463))) (node (node (lf 10805829783) (lf 1117002668079775816) (lf 10805829783) (lf 10805829783)) (node (lf 12684992669) (lf 8486457131592242069548) (lf 12684992669) (lf 12684992669)) (node (lf 15504007363) (lf 1103463281961631756) (lf 15504007363) (lf 15504007363)) (node (lf 3440961) (lf 7453223273088327909388) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 891789699013197836) (lf 1597573)) (node (lf 12953329823) (lf 123154631229526) (lf 12953329823) (lf 12953329823)) (node (lf 105015911309471) (lf 900819985864507444) (lf 105015911309471) (lf 105015911309471)) (node (lf 65428391796839) (lf 1103466581033435156) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 1946263557) (lf 119856096296967) (lf 6272640667264605274138) (lf 1946263557)) (node (lf 26940786663433) (lf 9150359765465805717532) (lf 26940786663433) (lf 26940786663433)) (node (lf 98531217785703672605851654) (lf 900819988146356278) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941681) (lf 101166210834470) (lf 1941681) (lf 1941681))) (node (node (lf 14161240211) (lf 954857688331354156) (lf 828759099599880230) (lf 14161240211)) (node (lf 3154468903) (lf 105557411659816) (lf 3154468903) (lf 3154468903)) (node (lf 1843407) (lf 1026926274868330560) (lf 1843407) (lf 1843407)) (node (lf 1810621) (lf 666607518621007880) (lf 1810621) (lf 1810621))) (node (node (lf 8043618172539944263818) (lf 981886979388424203) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 135802505339063) (lf 126450951569448) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610245001371) (lf 1035951066443415638) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260711) (lf 891787499989942280) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630585349) (lf 3408225) (lf 828750302298767380) (lf 4630585349)) (node (lf 2885984291) (lf 119856096428122) (lf 2885984291) (lf 2885984291)) (node (lf 106115691421857) (lf 1116998268757737524) (lf 106115691421857) (lf 106115691421857)) (node (lf 1108016365720846502) (lf 1103472078725873686) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 647199) (lf 981870490002604060) (lf 891813891624452122) (lf 647199)) (node (lf 90068884532267570048622602) (lf 7379535384781250838556) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 57729259986953) (lf 8412697182392592056374) (lf 57729259986953) (lf 57729259986953)) (node (lf 2007267) (lf 1103489672657010736) (lf 2007267) (lf 2007267))) (node (node (lf 954848892909928580) (lf 102263909990452) (lf 828759099868315690) (lf 954848892909928580)) (node (lf 8781505959783715651750) (lf 1116992771199516712) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569875) (lf 8486457146985404858440) (lf 14698569875) (lf 14698569875)) (node (lf 3350935) (lf 693629116385280008) (lf 3350935) (lf 3350935))) (node (node (lf 121506572230805) (lf 105562176667712) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953526455) (lf 819749695953223724) (lf 12953526455) (lf 12953526455)) (node (lf 52232909938767) (lf 8486529217773582450784) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178801) (lf 8191020978444014092300) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221798021) (lf 3457387) (lf 1071938082557460500) (lf 13221798021)) (node (lf 55528357437477) (lf 1035953265466703883) (lf 55528357437477) (lf 55528357437477)) (node (lf 13356277955) (lf 119852807929908) (lf 13356277955) (lf 13356277955)) (node (lf 13282196222757367775272) (lf 134702523695130) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1695919) (lf 100059182333963) (lf 6272640672762163413028) (lf 1695919)) (node (lf 59926403964941) (lf 8486457122796149047324) (lf 59926403964941) (lf 59926403964941)) (node (lf 99740291233317385788735498) (lf 8412616119798322495546) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007269) (lf 1103490773510832196) (lf 2007269) (lf 2007269))) (node (node (lf 12416458903) (lf 125351036878859) (lf 1071967774337515594) (lf 12416458903)) (node (lf 12953460909) (lf 954873077803057192) (lf 12953460909) (lf 12953460909)) (node (lf 6376054807) (lf 9150593976835685220424) (lf 6376054807) (lf 6376054807)) (node (lf 3211535) (lf 6494001586253917896712) (lf 3211535) (lf 3211535))) (node (node (lf 1302559) (lf 109960491614280) (lf 1302559) (lf 1302559)) (node (lf 105015911211163) (lf 7822320301741961707564) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321377) (lf 1103475376321282056) (lf 15101321377) (lf 15101321377)) (node (lf 3440955) (lf 6125039685380314759180) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9731907717) (lf 3424633) (lf 891813891356016662) (lf 9731907717)) (node (lf 56628540153895) (lf 774704900767809564) (lf 56628540153895) (lf 56628540153895)) (node (lf 117111478853827) (lf 1117018059967332404) (lf 117111478853827) (lf 117111478853827)) (node (lf 1941677) (lf 1103473179177041956) (lf 1941677) (lf 1941677))) (node (node (lf 11879587985) (lf 126452897726504) (lf 792723701350400036) (lf 11879587985)) (node (lf 97318390243469) (lf 1035913683316555804) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 8486511182484352008250) (lf 7449731147) (lf 7449731147)) (node (lf 8121147497) (lf 6124949611188743929864) (lf 8121147497) (lf 8121147497))) (node (node (lf 85231410240267290920763402) (lf 1008906381418037302) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1387172460461703204) (lf 123151745466408) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1549304248956272712) (lf 8412724220483030745172) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 3244315) (lf 7305703361494888349704) (lf 3244315) (lf 3244315))) (node (node (lf 12819095707) (lf 1008922871206674439) (lf 12819095707) (lf 12819095707)) (node (lf 34638576148527) (lf 1008900880974135340) (lf 34638576148527) (lf 34638576148527)) (node (lf 59930162520101) (lf 1103469879031496716) (lf 59930162520101) (lf 59930162520101)) (node (lf 3178821) (lf 6494001588452941152268) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p42203 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46423b1c06b00a202122c2c5852325030e3b180c2a5af040c28480e0a567040c3b9c50b01c11d8603180c300c61d8443c87732566050a96ac42f04254b4e0469264a5a3200c3a352cf8efa2012272c09709c94ad622e92b4a48349040615217863e485a966c10325914b2e402881191122042964c095065603823aec06301861d74443874700f2001490c52c786c20382922c0c3248a0512403c0c30eba1d8444388790e8e201c03b8007093913a604b84e8a58b01bc19680e0a5870e2c91252c18716499295fc6ef2325139628384e4a57b17f413952bb907621ac34452b181da13ec95852b981da140431292b0a56f030c3b0926700f11d9e3b380c2a56b198c26f52b3870e0a3a958c2ab097e1cde0318736a55f1d7406152ad8796198c2c18cf8a4334864141529fa53e030a439c88f10e61aea955c063053600f403a52a986be1142953d2670f854a96075829f06324892951c063007e131403b52a1885e0d52912c063249a20ec3d08281001e0014912524d80c61d3c3bb924ca4834904143529f8ec61fb643487eca53b491c3bf522d802a030c91687348f5f20ec3d7522f812a48ba94dc245061d20363f8880ca53320ec3c15297848a09ba3afc75f01854a569348212a5270e6c228529186be0c3a91dc24324754a3e03180e5014a01dc9338756a51b042c0a142bb87960aea945c5310b7a1622907c06f241d4a2604682baa50f0d1c21c47dd911e1f72254c0710a12117c254475b8f5e20ec3ad528581ea0bfc1b25259812203d417f9258a50721fc3fb5281865a0a3a93fc70124fb1c4c43e888f111949ee0ab844ea41f0cb490747db8dd21c041c782a108611d163a287da90ff220443f47658eca030a93cc6db06d60e0293bc22f08a149d61b5837ea4e7179c938c64723191dae3b588890e9149be28680e08e7f03c439f52638db60dac931526d857a1ea6061922d0f511e9e44387a6a4d7090431382888f3b21e43ce52698f26499e43c874aa4b7019c14f925aa4cb019406192450295498e1bf91f307a1498644c87daa4bf025c272525d8db60dfc8ff8700815f024405747c18f521f041a8525b807601d23aac8890ea9485690a8350a3271aec389919310e1496602b80aaa4a31e6c921c8890f514906921879c8f33019c928473f81220134055473d901a030c39f87668e671e643d087330e7a1d1c4059240a4af1d84061473781861d743b087330e6e1d1c4039241a48201e292ac879100d494e3d0883b101549461208282a49f11742b284a4a49b01d400181428f8322243e0524b812e492628380e08e771cec061524790f21dca922c773248721e43b0473b8e761d8a3e3c73d0f8d4906003849e8edf221c3b7523f80ca00f4075923d80ea484e06192130e8d48ee19c923980de0e6c147478190d21e0291bc2611b391dd6401878e8e771cec3ba8142a46b02440565221a4421e62919c1e9028548c644387988efb22243be522f848a0b4a401c887100548b6444875ea4571e3c10a419f8126067a914c0c906c9489e3ba88690f3d48960a1807524471dbc910c8870e8d487e109812b0f224876444876a84f3025413c51b9812e46e290dc73d0f41216e447885aa4331e84061873d0ec909e619a82ce84e309c400e82788347024c0d1521784820a020d1c1170345485606187bf2427221c3ae521180de0ce4907c243051d4836038845f0959482e00f803304dd467e029919e9117222c38952098126068a3ecc68d0e551d0e3a187d8a3e747cc3ed5207849a093c36852058de2480e36e83c50e0d48060be81aea3ff21f43e5c88f0f951d0643f87410fee10c28fec6f50e0b1b741e18704907f1c4c2ec883f111947ee8de80348e8b1d143f984328fab22643ea483f911e20fa8fcc20f086547de112813903ad47d62b78c008f9b1f3421987410fed47ce44c87c8a37f0e0443ac713237e1f32416c8750d75207e440881e8f0b20b444c8784a3e31bc439551ef9066210c3f151ed913220b2381c6dd0e0547ae2c486bb105e220443a51e987ca0f9c1bc82cca3cf17ec36851e58f0e478e44087cca3c30d8c1ad80e08bf700bc01885faa3bf094c19b82cca3bb0fd439051db866a0b2a8ecc3330599475e00d8031091d0bde12282f70595475620883e4a3a7025c287846709d147461a88799110e1efa8e7c3ef07d1473606480cd0ba51f9e28a82050ba5101618d8353080a1efc44387e6a3970fcc39051c980e212a28e3c809238b21a43ba51c381a6036401a51c18e2621248dfc881112146f612382490da146ee038850f095146e628884e8a36f146407051b5822a15028d9c50b236307ec2e947098de61c228d7cc0707de33d28d6c0c701aa08e28d5c6dd0de21c1a8d4c06b01f602128d3c5e10e4146962ed872089c3025c23084e0a34714248d0c0710992117c255519f80d603f42678084a33b01ac28484cd0955138628384e0a337142426684a8a3331c4c218888d111e1fd28cbc70d09ba19cc2c391958e2620b48c9c8991115464619b82cea31f1c3433984dd0cd1463636a87010c0e21f4423c88f108d462e17591898e261ee44378892a30f1c3426e858ca30b18e48be451b8a36148c0705183823e06728c0c5390a7600d28bfc70f06de0ff41e7517d84960ccc14b517b8e1a16f42988586a2f345e464a8579196545e62b785711931) (q (ReplayFast.packedGroup 6 0x11141b252ab847a4aac9108280a6f34a7c175537780da080c070537588820d929b9c4470e414dc602a80aea6df1104215522b8ede48aa9b6c203065e11041ce842aa6d70cc41b252e180da4b829b4c69f0e414d9e1919256a6cb037c294536381fe14a434f91a6a6c3177c11c535f840e10aa9adc3cb06421dec3d3935b001e0b029aec05524694d4e07a805726a54d6e1e581eb02fd4d661fb867f06214d5e20780e0a6ab0cbc10392b2a6a70bfc0575351840e46da9a7c45909394d360878154a5f3080c03692f8a6971d543c853498a2a12c29a3c3190c461a128dbc33d236d4d1628a84aea68749a410a534188be4cfe28a91c8a67b00e403a533b86d60f3a99cc52d26114cde28491c8a66b0dfc999c7cb26631fd4218532f828a4cb68e28014860f142429441cf839e1c82182c307060a1c82995c0f703a248d2994d26111154c9e22f91c8a64b00cc24853238dba1c82990c86b0255474618c862323a20a0a98fc1450ede1da298ec56502954c6e2a3812ca60f4c1c2155319804a09ba98bc3c908554c563e38354a6270f348c953118c3a12c2987c05724694c369849274a61746f413b53098e721f22983c33d0e514c1628484b0a607013491a53018ff61c4a976c33d061b145c0704309861a1c7418452d780ae03cc18281cb01554ae68e0860aa56b47b42c352b180ae03dc91a52af81ee02ba3adc0a50eb60af2952c7130ff610ca950c1cb039a1c82232c46508c61b42947c075244648ca935c057060e02ba931c7d50f911f0618b82d7047e1f0415e5253820214a2056c055038a02b23f4d2430fd10eee90b879f238a48ca1d9c3b30d920eea927d253093d1d8603787608b7f07cc2df52418a0a1a2290cc067243148fe03392409133023c958489786324ae2399c0690e6522560f1923e8577023415d489386364a82447c08f2569223628285c2911301a4935488789fa493a440c089251d21e60f192ec90df01c496b486d83c64a92435c70f24c521a602d826e80f3018c03c407580c601d203dc06300f501de031807680fb018c03e466d8e1619b2334c70b0cd119ae385866a8ccf1c2c33346658e1619922c7c70d0b1d162e386858a8b0f1c342c346098dae1822305c6d70c1505fe045817e8503019c14042bd811a0af20c0c08b030106160458184894301a4250449f80d2127a052c08901491276034849c894b01a425244a380d2128a0c1c08b03050a1603382848513019c144428380ce0a0a143c067050d052e032814a828b01940a2414780ca051a0a4c0650291050e032814287071b6c1c143818db60e021c2c6db0709152636c854886ff1b6c1bf42c1811a0b0226fc08f09bd1c0636a8700879f1c3c1e7458d8e1a16322c4c70d0b110f5638783d487a71c3c1e943d18e1e0f4215fc08d057d183636b860c8c0b1b5c30246078dae181a416c88110592126440884890cb223c44647b5911e1ed2413c879104d1db643c876c9087221c9574731910e1cc2407c88710c91ff6443880e8ff71ff43fd47e58ffa1f923e9c7fd0fa51ef63fe87bc8f1b1ff43c6484190862102419c8431065208642188209033210c40c478b90861e2a42fc86f10bd214e4378852902f21bc40b484b90de212a39cc8990e71216644c885890a3226442847f18fe221b242bc7f110ad20f63f8883c90571fc4415483b907621aa42ac83b10a920e64348838905321a4414479590d21e5239ac8890e69200644488008f2f22243cb4713912e1c4a448c8950e252236446871290ef224c389487191221c4a35dc8770d751ce643886ba802b1ce400a47358e6a0052398c73100294a56075806325294bfe1e581eb0642100a97ec33508220b4a90bc067242d48ce0858065246547de2db91f6a5ef078497b528180de4a0293ac6db24e94a2e386928aa3bf02548ef51d9812a47628edc09523b51c2636e870885ef025417b519b80e2466a059c0910165185636f8614a30b01bc8c2428f80de0a3a271c09709c5139e04b84e6852f01bc14b429380de0a4a148c06f05210a56037829485a7025416942cb812a0b2a166c09505990b3e04a82ce85a3025416845538dc2154a255c0710955055603681548157024405540b1812202c2309c6df0c25186e36f861a8c2f1b7c30b46198dbe18622acc6e10ab1155637085548aa31b842a845578dc2155a042c06b01091c1e36e8706a307024c8c1419d812606720cdc0930335068604981a0895b01c425644af80e212ba97dc6f30e0546ee23391baa35301448d4517d80de45f297cc33d24dd4a5694a8074a5ef022c08481a702fd4bd6177929f8f9e1ee643787b88e971d2c43c87c32541496e14f92a0a08f03b492d41d587e60c2a0e9c1d50e3e074a7f5cfeb0352069c7de4feb9fd606ac823528d863603bc217834ea36707ac033838b2519434e2ef91b286a710bc1a940ad812203cc05645bf8b7e052c3bb87ef081116fe2df929f081141560d481ab21a6059482a44b180e212c2979d2470fd54bc61f783e6a53349343f7c83b0fdd1e8694c87a0a5df1c7c226477b910e1dea021c08901d20b8402180a4a5db041c0a152eb80621252974c09304024aca973c0310036133c24952e5822200d2971c26123194b860fb80e0a5bf00cc24a52dd848609d296dc14f02414b6631085611706369432a8dac8f531ea41605191812a) (ReplayFast.packedGroup 6 0xdac8df546f80520064370813ea8db27f42ba8a34a8d728442ba8a52a8d3089c227546792ee15d44bf54658122024c2da822903b140c644287009fab40c40d68fd4a8c7069c0d48fb6a8c30ccc1258290a8bf1314154860316cd517695192230285516e196944ea8b32dd423b8b5e85cf1b6c3e5886505ce0e12a2bc675056a222c93083cea8ab094412986d0a8a71b4412983e8a8a3023418b8764a89f090c148544da55e0fdc91a52cb89f6117425292cb09bd512e07f844b06c9512627f845d0c4e1292a23c627094551160859244a887023c27e8842a8830aac897543f864a07cc92b543d81ea0bd4057543b83fe0f7c0cd543981fe50de0fc80e0a86b03fc0fd80e0a867145c257543186560b32165c32b05954af616a92bc85970bcc12282caa85f17a4305542da846038404983e8a047408c24e542b865e10aaa14c32f06c9509e2ef8528a637012498d54258cc61a1aa11c095066a0382a10c4e11f79507e2a3857a8ed7130c2a3876b00ed5076083810b1f511dae3b5812ca83719fc0575419823a4822922c06524894a760f4817f253a0512a0bc05f00694a2611f82db251150562fb86fb0da1504e18b823f05ae0af2a08c5030c42127aa07c1fd022e0552a06c1ff07be0cd4215540b87be476a9e2c0a309ee4f140d94303860603d40575409a3c61fdaa03c40b06e60f8a9fac2350b664fd2a02c5e70c0d500e4288844a80316cc39053ff8b6615429fec11103354fee3658612a7f314dc2a853f78f1a06ca9fac5e308aa4d5422753f3909221729f8c67d0e414fbe36e93e787ee19b633f8720892f19b427a448d891a007c24b53df88c2123a9e6c70327931b1430a52c786d21f4c1bf4a7590422242537c5af0a6e154a52fc6712795293e29b8556947712142ac4a2790ee217c3354a0d8d961854309805f08c6123a4d6c8590f6525963ef91e324f124c62d8858e91471e2c448466d90b2204a334c4730aa1163e0c885a487b317d42f9803487a714dc2d1422d94de4f7c3348a4f114628ec2d685c7045a20d43f2808b011a163c33685a50e521cbc35e83fb0e420f4c1ec48a3845a20c442f8931114523261ac92c691472324116870d11461bc453a86d512ca4652451c72b07f619a452785cd045a20d43f288a3010e022c04683d3135a108c9e848c9845a20c442f8669149e23242d98a0d12621ca43788a270ad629d2498c08d0d06463c53748c9845a20c442f93cd119219b453748c9845a20d43f2878d0cd2293c04580890e521cbc35e83fb0e424f9c46481b10416178a336c22d1062217c9e688350fca022c047808d0d064f2433686750ce21adc4988a5f07aa1b7c4d689cb87de1c822c7c22d1062217c9e688350fca022c04686c10d8e1c84396872907f64f241e98a6f0cea26b41f78930845b022c116852b14de163c8c38a3a8b1f19a4527858f045a1b1c39486911396228c043853d27de138c2d353ef8d8e1ca434886930e5a07fc9e753ed8d261a449e753d58d2603824f6d283086508b63348a4f0b1e27b439486910d261cb44e588a3010e149c07081ff0b4a4f5451d421d845a087407049ed8de229d45138669149e14842b889eca7d304e42a953cd8cde4f322c7c08b011e16ec2e38a3b144e14c42c753e3825206ca9ebc85f10ed0f661ec89aca7ab022c047858d0a62289a4e5c08b011e16b42d98a3b278e2832334c66912cb19cc537466994de1c2c9eb808b011e02344b293e327aa1c4c448888b0f1a20cc42c86690cd61a0c35a872b0b1a4fa451d89cb0b624fb29eac08b011e023436c86a30d4a283433585af10c228ec419858c92cb2594537870b27be4f5c045808f011a1c4c445878d0fca2164334866b27961a0c35b8a5f0e560f5436f93e9135a1c849ea89caa7db4f6446453eb91160dac93083d492cb1b6c4b253e9811602341fd83d3082226b29f3c08b011a0fc41e989aca7cb205c41853e38116023c3f187e510661c4c36c86a5141a16342d78a3aa7c30dac1ea53df8cde4f3433e885914be29bc36b870b11154f7612282cca797023c04693caa7b71c941f253d9811602249e953d7944e1bc42b78a74a7ab022c04483f111924f4e10781b0a7a3142c9e7c52701c14f26047808d0d064f229e6c08f011a19f452f8a6f279717a433553c98cd229ba9e3c52f0b194f1640b8788a787019c40592552436495c0058282a783023c27f8842a77f024407980e0a77b006c13753bb80b248d29dcc3cb08114ede02d8274a6c304049b053b588ba12fc9d9c49f25a201e29d8c51503ea4e6c2ce822d0ba54ebe0fd81010ee54eb60328565110e471c0a547538082019407393ab10f21dbc3a953ab835a0292201c31b085e100a9d4c6df04e94e9e01f80ed0556131403c53a5863610bc3b287ef08054e8e2da81dca74300fc25c849f20474b4403b501da046189c80e539f8126172c2e380e1004606729cec1fd022e066a9cdc59d23054d2e052934b04294e660f7838b02854e5e08881f5036e066a3adc31f04821d6a9cac19b033e047c2d1539380b202ba9c8c69b0e4118be31786350da14e3e34e8728a71b0a6c90b538b8b6e1c829c4c6f90e514e1e23584690da11ea6046832107961ea29c2d221050546ce1c591b3244e0a029c1c1cd2469170641c85c0a7031194247537f905a20bc2c3537d8d221ca29bdc32f01fe))) (q (ReplayFast.packedGroup 6 0x136a7e4cfc911fa191c4804fc98c9e195453044db8e1e1b544c188cd09b63d4c091867b01463dc69fb87129ea7024404990251fa9028615a809d0e360f1483194a501a200ac14782d501423d4c7e8909b10d2260c48188cd265209fc538868d0d413d4ea52889b856a136ea2b85af0b5a51aa050c2d501220064015844301420f2c44d826f1fe9028616a8019005652a204ed48d078a418c16a801900560274225844302d2028449e8fd121364ea426d493d81a200ac14780950126419484f90ad21623ce41c5893c8143529411a80a09bfb0a6c14c8f70927b0a7c470489b85b60b5c80a44db88921c8400c802b0cfa09ca050c44308960344015828f207a136ca5780a089b71c3c36a88e128e624f412e827b90ea49d2050c091012a028c7fe8fc90716403204ed48d078a418ca5282d5003200ac7a9826f296a43e4a4494af01a200ac14780970122021c04a8dfd0cfa52b4a5590ed293243cc7f890df219241ac18c88b1113622a426b84db013a02840f1810b04f648b2a5ad0f9291252bc068802b051e02542208dfd0cfa52aca58d0f1293222c2a57c2b5295b515c8a4946aa9371f2c93a5489a1f2522415a949aa9533f44137909aa9370b5404880190056024c6fe867d119a240c13994ad14c9522687c82d5012202540498e5b1f9e425c84c82e126d242b287cc091012a024c223948921f2526c7e8c09101260b6c16b8fd0a1f310ec223903d02fa52bc87c8fe0a91310ec223903d05aa0064015826f213605f4a4c94af21f30f2c7ea503d85aa0064015826f01a20a3c0488095116222a4456825d213643c41e58ff59fea0b6487c4f53a91a0f1483194a501a200ac14782d5018a0064a44843b088e09bc81e88b1115222b47a98521010940f6a448447291a0f1483194a5295240f4a57c2d5003200ac137844708760344147947702ce45244bd88f31ea62562a54c2d5003200ac13794a8a95752ac12e826511f952ae46e825f12c15226a4683c520c6529416a8019005637f4a4494ab0b0252c47f082b50cfa09cca578a64a9630344015828f116223341b788a90cde0ad4a5883fb079e1f7c424867d118a195412f94b38bd2181aa58c097012a41f2a55d48d078a418ca528dfd291240b4a55503d9fc20ad481e54ab917e28fc15a8fe0a05b025c049902ca07b025c0498a3f205b171c2d34fe1812a40b47f081a9035640f27f0d02d012202547d881a71fc1526604880951fe206a48644dfd812e006404a802b01261c84360946f275216a4a558dfd12b228fca4c88f2a957006401593a9012a22b445488cd2933097415a8e809bfb0244049817d1bfa387c0d68e52a91351dc8a4816700560b5443480d1051e02440499489116223844bd817d014652ac7e55489a8ee45240b3802b05aa21a4a4c94b1291152a60488095012605f4051909b1fa20b5c7e75489812e025404994a9115223cc481817d291152c6a4c802b05aa21a4a3b91490882025c04a94af056a41f4878825f11e552be0488093119a240ca2b94ad8146097c7e5549980560b54434816728ee45240918097012a5264220867d147241f4532549988a20fec048809329320ad4466890328ae028c84d94ab9f9a0a6c77d549986de0f3c3f1878b0cfa231451c8095012605f40d99499213552a604a825f2136515c15a90ed1e9a0a7c86f5457a8ae2332a53c5b5045e0762a52c3f50122024c113946503a6048c09c94a324f21f4c38786d5292d528e4ae857512a1439626e86649ea7025412e909b21e20f2c8728f53053e43e2878d0f120d60e2c86f54978cf61c4a948c4dd0b0d452604b80930b5e525a831d48d1372418c8a488d302fa291494885ad0b5e525652d8a172923159c518529193725234831914911a605f452280970126169c2d48a310a6e285c2b385c714b545264c480d100565244147949522924a4449d51498b62291404b8091012a00ac04982d510d2074c2218a7d20fb0ad426e907d22915246a48893b121252542d88a45012e02544b88a7d04ba0ad426e90f2a0fb41f41c5911aa94317a415a949f89ba19aaa4ec7d31045526e7e7949985c242b284dc091012a024c7e5909905b2426aa4bc5370b5152561fa80910126524e11381d8a9230fd4048809501260c24188844b0e360762a44c2b509ba42ca831d48920c624244b8825d10d55226831898901a200ac0499489051e2424830948f84ba25c2a44c2d5212f0064015826ea0c726240688019005624ec1f9948f051e24244b8906304ea1a049489488a0c7024404a809306221a04535826120c3425c1c590629e430e2c790829b20c54096994838b204a41840d68fc4a91f0fcc0488095121225c4435825704c20c443408a6aa91b033c0148154a17705f485d548b8db625c2994c0910126421c81581ad1f993966387809501260f5472c9328a9130fcc0488019012a00ac8e59487a7520c42a42c67f061d520e33a82b507aa199ca40c85f0fc151fe43b884b0c0940b6048809501263f3c84481ad205951f642f8666a76b13ec9da547b862251e600c802b04e94f5e9eb8666a8c751e438052918e3e1c6c04880952521515e0be8a3ea0831c3c4324fe58e1e515a7eac09101263f54a31904103563f92846c7dd0fad3f567ea908ca0631f4c81854798e862212a3bc029003204faa3ac7e507a151ce33a8982a8e3) (q (ReplayFast.packedGroup 6 0x177404d81271372239404e891501223c0445980a32036196429089928137026c04e8097012a049c49d8125229229147948a7c90831bb42f591928fb30fec1e2c6f70fb1049604d81271276049453e82b50cf6285c36c836f0e1e027445883c510820d048c548418d421c7433e844d14d60fec23d85e9079e182c42487de878b0ad4387809d0d061a7442082ef0146234c1fa844d07f61c9c1e783c50fc2291442f918e9163026c49d948f12112276170900a90831b648c444d98ce652821ffc5e70dae464a1e2c097012616c42d342df88ba48b2159c02b051d049e04e91aa824b04944bf812712f645244bb856712f1049e0488093024e22c41fa884112fe25e42de89770a5e1b648cb8982824f05f44bf8581122251cc38780d3019e024c2e98979251616f44198e651121049604d8989013a049478088b102fa0ffc4884125813a025c049897b0b5a16a4363870681370274a4683c50136248c16f88b112fe2334092893d12f504964bb9473113a1b543878091010e0254049817d0e26222c3c691ed278e028c26c8fcf1f8a06cc0d882b3024e04949968878919b45244bd817d07ff024404980a31fa50b7ea46809d078a026c49183ff2292233416f8a350cf645244ac86d50e1e1c4c3e99279024608d40b742df8daa034404880950056024c0be836f0e1e42bc7e9906705be1c4c3f283d107160a3c85148cda29222fc04e8097012a3ca446648c3846a11521ffc3c50136027449183ff1186247c4958a05056a19d41b78e5902fa40b44fe492b856a19d41b78091012a3964495900b035208d486b492b8ad6287a48fc09b14a60f1404d809d12460ffc46180910126028c7e9902d28ad230e46188b912560dbc36a870f1116216446682b51fca0fec81688bf0a5e465c8c785bb11371a0c39743ff813a0f1404d8923012e025444d85ad1e420ad41ff891f117d0ffe1b786d5056a19d43878fe50e260fec3de83fe9e430f1404d809d1246226c2d694571e41226e04e88c30146024404a80932016226c7e949239e0225fc4918f01012e02548a48a3514a63ca615a891f89ba451a04dc3c50122024c04d891f1e520fd44204f29878a026c48f9149117e1b54387892b111647b446688bd09ba45ea495c6751199247e48f85d5124615d445c492386de1b5438780910126089c0e9812329460e043e99496923f1754458946707ea024404988418b6e524a04dc3c50daa1c3c2ba809b28e625dc445914923da25ec0be928b12f117662b78a1a8137523404e809b078910062e9872e87ff4bbc051834105d9026e36a870f012e02440438095012619ec44888410ade28ac1b782b51fca42bc83d900b228e10041ff809b0352511427e85d8921b028c17748ab8d060fec39543c5813a0f1448f8923115602440148019012615d4495890d027e04a411a903f205e06a47da4f21812e0244016801901263f4c86084eb217a148424749239e0215d449543c592220274a4680d1012200ac0499149124e0a3c46b8923078a244404b8095012605f485790c1214609fc499868d218a198c49b4923a292249c1b786d50e1e024c2db88ab02fa403483390a30e260e2ca3a43c591560fd4794409da91a0f14831809d1f8e25cc488836f01a200640158093051e235c7fc8f4311564054491843b089209bc4868f530246059ca3b838122921f24493926102fa0f448308f2121420a9479b492391ae025c00c802b0126248c48f86e122921c84493817d0cfa24dc13984dd2152427414c90b6a02b235c374870f0daa1c6c806886510fa1c0432786a10d1a24ca491c56b12453d0e1fa8f429ff325cc7fc900d8ce624da7fcc97301a2512c223844100560a3c488836f0e1e3d0c4558f5302461b5443891e3070224327a1cf011e8624ac2ba891e9fab024400c8095005609d41884f539fc23f541e58f529feb024404a830f06121a04a3c4ff18c0e3f4642587ce9f8f027448a897387e6024404a835f2909136e1b48380813b0f14831948d01a200ac04e8973051e136c78085dc9e87024404985b71e5304e40ed4f0187ea024404994a69bfb048c0ed44db89b617762ee89a4927f1c2c4d945dd8ade267226dc8b309b651dc4cb8dfd0bba268449ec5ad2059177678088e505aa0064015893d0e42028c137893f04ba025c04880931f963fdc7d68583034e3fe42ee8fdc9e03006401586df275224fca5581291c4537f647282d5003200ac21d844904de24fc7ea825d0252409c1c5904889b7239416a8091003200ac37091490b66268449e87210876111c137893f04ba136c7fa80a31f8e0e2c7f7493d91ca0b5404b8091003200ac33e89b3135209cc12f88f7814613747fb48ad90761d92050d03903523eb204ec3c520c6523404880950126529404e80a1115a22a447b8fe128ee4524479817d01463f3a47bc8a90896110c0b4893d02fa23cc2d785ad11de15d447b48ad80560b5400c826f115a0344015828f05aa025486f8dfd21da0a8487a4dfd8126025484c80d100560a3c220944b296122b6068802b051e0b5404a825d1fa222b46fe8f5d055244726fec0d10122025414d8dfd1e523c04220944b1eea3d0c1c581a9116122b60b481671fc222b27e8c0950126427c14e90b489b7025404990992932110c87840a1813a52341e29063294a0344015828f05aa0ad405084412896) (ReplayFast.packedGroup 6 0x29bc2475169808206ac09650df8eda1dfa7ced0df0c8a048c7ce916780d601b40b64f9d80d601c40368f2f0bbe157c7ce510f8d96155a86fc56d0ae240fc52b50dd871621b282dd34300e93e2e33e8f429e4701b403581e703e23c8a7c1c1b924693c6e1f8819c9e331f4c1c246458c8a12cc01380171e2216d42d9848f0046005c09f807100d63c6478d84c320b53c6625e84b51e313de638091ff070122be076829f0632210c9228747000601d2336c4bb09823e52322c07100d619b43228f1b09763c7a322c66d097a1912336c66d00e23de445794d09ef316ec038806d00d63de40b285e31f063cbc7a3855f0bae28727c1c06b0ab612ec50e85d71e913de6038806b1f0e12ec7c64f3f8986131c8b54f0d897a24be2618ede915f16ec25981650bc6523a336c66d097a22ba487c2412431231e18f92888f330c7c3cc48af9e223c3433688c70bbe01b403581730cda131c2618f111e1a231c2ef85db0966031c0388027002e43748b58ee9125e532c390848f289a04e480f88af1e7e459a457c06d00e2420c0f180eb00de44e4192838b258621b4457829b229e028c88782fd121d3cfe21d8f07a07e0f1a497c06d00e2420c075806f22720e1c436914f070e01c4774806f2272035c06383bf06ca1a749b482fd22ea443c193892185364aaa463c4b300e2455c26194cd22d119b67888f0d1f16177c2ed84b301aa01c4037806b004e008c00b8921097613046f58f671e8e3e54336848f0922532c78491a51e0e1a743208fa10c4604e446380a3035224bc79e83ef03353c1e03580711bd646942ef8f4700de3d9ca7182a11e0e0354038806b004a21a41f783f721be229c0d48f3c9e0f18549e689050be2193447f49218966176c038806b12423cfca72866d1e1212d47834f3f80d63e5c3368f0a924301bc0358f6d00e201aca768f9f09663e5ca6591a50112177c036806b00c23cc47a4856103c6039c490869d1f4a0c9c281862729d52486035806d1e6215847c18f3f29de3de416c8920a9df035c01282cc9e7f01ac2ef8f4900da3cc42b080d507de0fdc86f8f3f035222eaa76c07100d63e667cf84b51f3153ae92294dd00221292336c0c7002e513433692aea9d31e7414154e788563e42a72c07100d637ac25a8de6a9130a64a4454e380e201ac7c184bb1efd538681884da9f2f009c00b86e10dbe124a7c5c4b300e201ac7c58f9d096a3e5ca66d4cd004e005c2a7848ea99b05942f154a383220dcc1f2505d8df2528a78ec6ad07013c46a66903f14ae15c450e4f0d9e1a01ac0388f1b098e4172786c4bd00d63c740368f0d299a538478885610bbe2872a70c06b00da537e105816ca9bb202492a91c524ae00240a254db8bd219c430354d98be21852a58d4b11ed9535e9e08746a9ab0c9496154d38f960e12322d03f00e201bc829905d05461914a4c88fe8c8b193448246418c8a1b1432054cda07e5332a68c4c7212312f48ac4fe980da01ac0b94fd99fb242440d58fe89fb306b40d38fd8a99f1dbc0a153f18dbe4fc2a66c5790ada28b2a65c027002e19f424854998dee5262a64c0d9004e138a799c7cb06fd3c3e13092749dfb3bec7888ef903523c3a77dcefb1dfa06ac7994efb835a069c77d53b3802600149d954af87e252baa63c67d0c255316400874887831bd41e08706a98709d4a60c6810e4141b683682a31e494cd61b49334a74311649d049c5928209844e254bfa1ce0a9489054bda6120dfaa5dcfd106fd52e69538350a96f25f4526827f11e952d61449227029552c614c8f82a95f16c40c881d69e9f189478a4f4585423d3a7a0cf4105423d12866c2a305564332a56c41129530fb422854a78ba61cb2a52c5b10e41416682c8f170546413aa51c06f00da10841b983bca9430a7c14d90f6a93301c4037868d0c89525e038806f0be2190aa49c06f00da105c1d9548f81b2031c29454878e32521a201c1e50805522618c92188e671ccc14154858d961b3c12a547785a60b34a3ac37328e70fbc1f2546b88b212d424e5467847a515e1938282a88b007c013802d006646042aa54078a2e12aa86ad0d9053e43529fbc46109d14f7e37c872aa70b0c740749256a6e31674904532da40e0a3a977c58303094bae0f98329081149de0f4810b029547ae23786d0a28f167c8e9511d863e0a2287cc24b059943c608d8154a1db07bc0a548ad81e202121a4c08f0cc609041a482830f6322b43d1434986920af43d888ad8fe21a121a4c349115a1a1286fc1bd27f9435e86086d0a18b0fdc0ec93a302224822860c51308de138a85ec17709a6169a85ac87710be1992858d18f213b217c418509b90b21f2283dc3ed280d41ae036806b046a05b2833c87d108e1812831c70d06de05f48f550618b121e163c281b0a07f1bc4381503d87da1c82817c68d205b1bdc3945027a60a1342812c5e90c09406e37c84170e59405635687009ff31c7493b4fc783f2508a7e2c71d0e3607647a9d37103ad3d0e2f886129e5319242f386770c0a13c4790c8191099399630a861300be4f7a72cc67b0146260e43b881709ed25ee2408489006924ae00d92ea924719e412f834705e1247e02c80b2922b1b6c13d49119ec2449c25c9128919b44548958663226122ce13f912e916325cc04d45dd90e2478c1bf4127890a1342092d38500f1026e04d81271372)))) (q (q (ReplayFast.packedGroup 6 0x5472ac8c46f2b1f1184309425384a6091430a54ff8d0653faac6c2d3006613a2ac5c56b0aee3532ac4c5752b0f15ac6d0558586d24c2426d5583876e56060fe8117033955fe1fd842119a655f63e684daaaf721f43804f1d90ca21c443e91e31e3a1c02abcc1292aef083c0da4a7594ea1522abac7c906fd55ce2f58a26aae315bc2bc8d36aadf1bc49be555daaba4df2ab6c261174555ae02f8274aad3136ca048438aacf1b441ed872ca5c71954971528388724a0c3805565a3c620baab1c56f18c5558600f8274aabf1cb4aaec6bd0e41556ea728172aab30d741895301a60210d2aabd3e123e649d2aaac5eb0dd61ce2aa9c5a50d82272aaa8cd831b22553e2b78d74aa9b04a4aa1554b84da1862aa4c82d10b9551e36a86d918b955160fa80e0aa8721c48f184daaa83159c6d74a278e16289a4a3c047128d54fe2b38a2c88f311e4a17553d98ae316ca9dc6d72a5554e610781aeaa6f0cdc350553584960ccc16955338de21cb2a98c111027d54be2b985750ace353aa96c1f5047154ae38586712a554fae38793eaaa5717a45134f718db204a47b8552998fe19c46424c338e1e1c2c61955278aea159c63454878ae615d4627505b81d6416a862c5b521894d2e073934a8f5307ac3d4473d8a021cf2833c64720cd459e0779166a1ab1c54a4350cda19a43529c2c089270922ce32788b29e5311dc794543f80ce50faa92c0eb04294f1633d93c4a75b07c49d653b986424ee29cfc201273d46ce19291b2a3a30a848e854f98d9a53e2a7ac0ff29e9534633894d0a36f02448db4f3f897a3cfa977c1ed25dd506e07b941aa88f140ca235439865e50e294ec10b25394eae02093aa85770c8415d489381de224a447c4fb111d22360f9888c91130c8c444488780d2221a440c039110154262d79508a9ef0934a7b43d784020f5aa17c671285d513607b944ca6c307ec9b0538381e64e0a43cc06510f147561f691d4a6e308049b842f7866a0bda806c67b201924fe387893e915b0134456552384024e6a995c0552655548692f84e30a6e11842ab458fa4be138c019846d0b1e0b42a8fc71b0e521cbc36383df0b4925a631387328f771eec4b4551d8d6a16323ddc7bb0cde1c2c36d808f01125412a8dc50709c5546638e871b14c7064449ac5a50d9e0fa23ddc66f011e022404689350cfa298c13282ef0f7620642795517811602349f0551581960334166803309c53e0628c833701c13d5e7c08f57053e43f27c0c29905363e0249ac67f1269544e36d870f10ed544636483e2aa1f0994177550d82460e12a85c87f0e0154260c89488aa0f090c147550590ee540e40b84f2a7970dcc1da49698e3619bc04780890cfa25a44af93cb10c2206441984f50116023c239847b129e154429585370b1a255aa80c41727bd53fe1fd93dea9fb192c12f8679280953ee19682948f4b211c3d25023805e006c13a4807900e00040069022a9f30f941f583ef23bd53de1cb8292a9eb112c11c54f384860a4aa78c6cd0c8553be0768732a9db1b3c1dc54eb88b21282a72d34d02e94ece07b80b0a51b0b5c9464733a7661cca88ec2412239538e02d813ea9a311eca1754cd8b66154aa65c6fb0be218f2a5fcc491a7a04a4568548f88f6363a9b8c11f26e146de03580f1236d4c0e0789302a91314dc2d254578bf200d2a13c3ed07d1476612591d8a1f752fc14f90faa7134e2421553e78cfe0d929b1c5b527cd0ec6320863d0762055268bd3631a2e15ac69653638ace15bc68e534384860a5a98fc22707ea113a98cc32d05211cf604580690ab607b439e946aa55719dc30250678dca179c8338700943b2874944ca010ade27e250ec5750ad62872935c369232545a633b918c8c8b189ca2b40478c8a011c25e806d00d612ec7985167835a459a841c74700e941ae11e948887af167c0ce42f787ae0bda823c1e301de49127a3c26f0c313c461c3940c914f23b4453812911b119163228047097615840918f4704163c442f085df20d608a44df88bb208e28b42bb89f90aa61b1c841843307f61cb2841c7f710fe1c04372902f1449411e2b0812312a604a44fc85530d8e1c0a7cac06d02e13cbe0f8892f8aca0512023cf95008e1914038892f1e5e131c8a74f2f9e5e3e543228047210603b409184b301b2031c038806f00c249ac263913922de0c648238747284e45a48b9526b804e005c8ffd16b09c145a60f89442a10701c403684c72105459e17080a49e5f011c0388f3e925f459c4978f2ea2cf12cc03894cb1e7d3cbe0388123096603640638027002e3cfc2949363091e12442f085530d96185417e8f2e9f2f07bca6a492f896601c47cb892ea1f70a6c87d4f9d80e2005c01293a91d193e563228f478246459a797c0172631011e038806b0c8a3e1c7ce806b00e212cc0138017008e150c2a3848f1f29011e035807100da048c06a802323fe3d1c78480471e7a06740dc816c808f01ac038812323fe3d1c78480c7002e48d4035807100da3cbc08381e9028a1dc490e8f471e12048c0d2812d008e3d540b680c724d601ac0388deb25413d1e035807100da3cbc0838f471e7a07a498f91689e8f0104035807100da3cbc083806f1ece035c06a8023033a48240d2812d0ed21db43b78757273205147c880b703c60f7c0528f471eee0b5416c944b1efd47fe53789f8a2d7) (q (ReplayFast.packedGroup 6 0x546a55dc435190257648178bc52aa22be454e8aff157645a457d847b04ca179c1b494bb0c152be626995d9190240bc33995530a8b1c2c36c8af9157217ac376836910e249ac8f185450701554636c8c8109a62ab4ac78aa8990316c41f88a632aba163a5e2d5d9086a3204aa8916902521b6426995d108f61ac426d8bc501465782ae8d169034a305c66680a309b6141c3e984e30e2600c400f80b3027e37e240dc47b0146206aaafd5d32b11554621a8c812bb2134caaf86730e161b6438987d32aa204a426d903f199d55fe26d8bc2aabf19cc38581290db21c4c3e984db2afe57442b58cb4990340bc26995f7102931f61f6955e902b2ed48b48c7d190211ec05185e709ea205442492ab0c8e40fc64255f7a05e134caf886730db240bcaa895f58e1631ec63f85eb10ee1bc442f95f38e521a0c33255bf8de256fc39455f18ce61c2c36c84f32bdd5536372954cabdf2ec4a9e8bb2abdb1c2c36a84f39122206405184f2abd30994af3c36906fd578e23d86730db22244438952b1032212427a82db29a1298e2d883f114c5578636c826508f61ac427a8383102e1acc43b51eb88da47aa78ccf190e25206e09484f5102a206c40f878d0a924f8c29581770b4955fe33986d92afd57762b585751b3957461328384aaff55fc5e1558f8ce255fa2cbc033003e165aabfc47b0e16224440c84f0aacf028c27a55538ce6554638586d91122206423d84f0aa87040c1b252c7a58e1c4aa9bc3ed06e6102c1f251698cee19ec60b50d7846a178a7a3c6c70b4930e6166832b2a6d1d0e051918905dd165e23784611e8d10d61f780972aa6165caf48435264616641f486cd06f21d0cab784e3004e23240708ab781ee0c3a3a1c0c901ba138c00f8461246a0c443098274886b1d0c1f795530b2e57a4a8895d92abe0fec21291692aa21c2c55b8c5d15c634746c286db0ce610d43894ab798722adc86b8adb15b315bc56c50d78daa1c2c1f786730e2646643e984350682329c1858f7186d2574261cc6d50e1630e45518c551a2f19cc562c20f25492ade68b8d14886b1f4c3fd83ef041e10d421c83670682435c1bf4aab909a213c3e988212bce0e0a3a1c3ef2aa6165caf495112abe10948b4874315562adc094958916052adeac4957f1b8d2aaeaf08c848e870fbc2cb95532bd2544421291692abe3dc43a18ac90aea2b123a1c3ef0b2e554caf49511084a45a47b883fb2bb240bc26987430dbe272c2cc83e90d921b349be958f09c51d0e38586d90ce62aac38988770ff61f4c3a1884b156e2bf45808abd0bd211ec85a92ab0dda0da4af14ab788620d04185825706fe0da42ba8ab695572abc554953d155545a604b85ad2aba138c01393ce9ee3165c38583ef2abe576436c84d31ee21b7c4e5859907d20d9c36486cd06f20dec9be84e3004e1184aee861904ae45a409483832a531f4c3398712a2d345a4a978c78a2d315d42bb8c469ee31c2c36c83ef22d204a47b886732ace550c6644f718aea3dc28b4d5290aea45a2af5c56b18c157a606580df06b2138c187801f24694f4e18592b1061d10d63c687fb041e0fbc8e783e302ee0fec9e9843501320d0418755e78d7215227b8c6730e161b641f791690e2604a43e983850702095c1b38311239e02640bb8f70a2d31c2c36c8c730ce245a2ab3c6730e161b641f7956722d234c2ab3c6730e161b641f7820f2a521c4c09487fb0f1a54e40da817701320f9c18783fb2acd54a638586d918fe54a48b4c89110ee11ec40c884b09ea45a4a1755e584ae0c42ab3c341086945a612b80990621435e12b830a8b2f0fbc8b486df21ae557c4e585970b32559aaf1c623071d57862ba8c76aacf576436f82c507de141c2718027006211bcab386c928e60f1c212942d02aa040407e8172abbf0fec21855dd812e25ec309861b08de09b401a55d184ae0dfaae3c2612809557e208955f0e5a1664ae1c6c923a955363238700a2d30abcaa983ef09a6576486b9168aa7b11ec8335169a05e54f4aa6953b2b8636446c685e70dca191c8b4826116f1570ea9d86db08f619dcae18b0319a604a426d86b18fa21f4c41087130d621522ae1d53b0db6571aaa6d02f2a7a5534ae88d88aa9b1b6caa695731b0d553638586db2ae619cc57c954d199554f6a9e95c32bab1b64aea953b190211ecaedc67720cd435e36e86f12a664c8c39483db0b2e435aaecc4212baf1be439655d598fa31ecab9c6732ae5571eae395d38ad615dc2908d4cab37566c6e155d19b9615ac6d355cf86e65052ae6c4670a1e138aae5c70b0ce64662ae4c56f1afd571e2ba856b1b4254ac6ce55c58e1619cc43255c398fe54ec64255538b620644aa95511aa221cb2ae0c56b15c956fe34190b4ab7b0f1c0b555bb8e1617a433895b9a382181a85ac70b0bd219c485a55b78cb219345cc55b59b6615bc6cc557f960634d4107957ea5b704cc96d52e5812e15442a9846125c956ce9f9942eab631b5436b8c7eab5f15e42b88da0ab5b011c4fa49bb808e26eaad5c04713e156a636a86db12d9569e8f783d4ab4b03f404255a3a2f636b2ad0c52d1059567e1a08438ab3b15bc6b8559b8ace36a2accc21901c1565e08081d8ab2b1c2c2f586e510e655eaa38c70f0db651c2ac6c8211099547628983372b191a96a8e86a30d4a19acac9d09d0b1954764458a2723da) (ReplayFast.packedGroup 6 0x624b3a4db38e1a1c2c6d95675884257649ef96738d22174ab38d6671af2360cb36966f89ba1a92b0cc6732c3159ae339867b182159a6b359668acdb19cc6c1566b8c9a193c5af5015a02a0dfa97ad2f506fd59a669f865916ed599e386870b1af5599637486e51955598e12e85dcacc30da4374838eacbf1b342fa952aaae30d1c218552f9b6a14bc6c25487a90e313c63c857318b9521ea9794870af23102a97cc470aee31529c9c6f9078d3206640952f2ae24e4ab2dd64507c53206b2f8c812cb5597e6b78d850ae234eab2ed1c90c81596e6af85691b454e4e6bb856d1a8547de2db813923ee4e4c0ed56598ade310ab2bcc710ade317ab2ad25f2ca714442898c7c98df1c343858c6eaca31ba43738c22ac9f16f4634564d98d6461c63b564b87ca0f9c04a9644ac9358ec36d9539237d591e049809507cd58e628c91b0aa731ae41b4963895f3108437c953907c6057c57c564586f20dec01a5643812602440ed5641864a2482b1ac3e707ca02543649634a37f1b6c8df55c3ab8658a2b1fc411089d58f609c85b707e2076ca9591f7003a02bab1dc70d0e1636f2b1cccc11976334cb1bc5bd232d3496386870b1a4958d62089633a3d20f9cb18c3370e5558be37386e9196554e61b984210df254e41de562d81be174ab15c3e323be1b42b14c4110e59589e44591ed230d589623084e2ac471b7c1bc85f50da15886339867b1839587e2db961d87e24fc28aec5b72bd945568ae915509d64062b0dc22b08a1586633d8c0aac2f05dc1f24bf788162fdab0ac25d06fd584e0bb9186ac230a2c321863f0a2e4722b07c25724b958368de826e85db0fc43db87f7086210e41fd820b07c60774157809905d937f636d887110ee478c3dc838305de02646fe560b86e610841f2560986e610841f1560784ba579ab02c8652c071fd421c5601841e57feae981b4abfb17c430b55fb85c20e12afcd18d10fa1adc79955f78d5a52eaafac677112155b6ab695e6abe345a436d8db318223704663870d04ca4b1aaf7c3fb0e8157b609c8558abc319fc4e555d5824629baae9c6db0f0e1e348f187130d660e02ae8cfd1280956fe2b785791a99563e33c955caaff14c42c3556f84ca0984588555f865a1a82aaec26524e5554e37d85f90da154f61328261163154e68ec83e2aa570fa41f283350599547e1328b0ea5cb4b942725283841e4a0aa64d1e310920e0ca64860aaa3315c46ce550584ba2e4aa81c5130e5d4b9621a85370b5e169428384e30066009c00f92e4a99311cc0918556a673017c02d85568b2f19f42cb52738db64b1a833c675068e466268cd1e32bcd3086364864297ef0efc9e547418e821c0221ac43509c92fd68bd8d76977b0dcc1f54bb98a6235da559d17b18a12ab61a39334954714bc54dc52d1b352a668e0902494c720ec405458f8fa6163a49ac8490fed206e33a8890902b097c8c6458f8d5a0dfa2a2c2af062113ce35e86bf0c7910d626984350cde1c5438d867f0cfa151481795d91772163c40a84f3152a2a8c56e8adf15662b8c13285e917e920565fc8c5b1b1236346568d9104ca1bb493944f3a05e1c2c40a84f32aa6362a279c70b205e13ccaf68bf7178a2ef240acc5718b230845e28c5c8a8b10d433e867f0e361c5433784d3205e2ee42c78545102a206c57d8b032a7a2bfa40dd55f1b96206c60e4815902a2ab22a2c4350cfe163c38d8715177224d468c8a630cfa134c2a2933915f91516a64809709a64ce42a2458f8e3654642c785132a3d1516aec902f0cfa19bca81854494c740bc36c867f09a6298c54f8c1b2a320abcab94a63a992025c54c902f0db219fc33784d308f654ac83382af14c62a6a54cc67d0cfe2a64a81d5052bb9346638d8715177240bc33e867f0cde134ca818d18aa0b1c6c5ea951927da547aa81c70b2a06578c63f55038e16578c5549519055e575268cd5ef176d2ee637895332ade1ca427190c108da16941ee86d0926b1c2c21a86d90cfa19fc38e871b0cde134c68c889110e21e2c8f195050252576481786d92afe54ac85a82af0d0624d4a88872902ee10443788bb92a72136ca81852117813466385902f0cfa19fc3378d192bc61b64af895f49a3340bc36c867d0cfe19bcaae8bb70de21ca43418d18aabb19fc33e902f0cde57baaa8c85510155416051870b0db2134ca8253398e16578a5eec6d910ed2f6612e8b7897ab065c21285a50d8e1cb25dcc1290e161b645ee8bd917722f5426d86e90bd60da499c5503aa0615ac2b48becaa07301c2bb8be0a4e3179c37695849a8f0da437687389a3342d4afa4c8fab3a35fa640c56b0aee351a5e9ccc92bd2304a57cd1d927952aee1c283810d721ab42a486030e0110d621a84d3205e57646408af915762f4c54a8ae115be2acc56e8aa30ce609942f595e70f9e212c42f86070cca191c3418ae318fb1bc43944bd3886a2be455d95d909a655445e98bf9195a45a4a818d8897a731f4aec84d30ce649c468c8bd3191e540e13280a306d2540c3e7837ea4e3134c93855538e161b6c85a88710d06478c39486f1195e57a45fd52718ce61c2c36d84f3216a1a0c39783fb23320d043504bf58dda49c2279c6730e161b6c2798bf4aaa310d457c8abb2bb240bc2698bab18b6315c62c8c210cea1c2c36b8bc52b7e31725e2c6ed0dae191c93f4af98b2e))) (q (ReplayFast.packedGroup 6 0x17a45fb8265178e4afc6034dfdab3a30746fe8cd297ef2ab43868581140216dc81f959d0dae21c48f18bf72bce2f1a5fbc6d707e254e4b4e4aada07e1b5c642963718d10bb6176903f14025ac4606959d07e22ab413291d508222fdc1f18cc106d2089c9bc42edad5e0bb2556ca01207e5ac463842ed97a628042db903f2b3a2ab40c88c712c7630346de8d27172233046cd951f0bd20d1ca6482ec955b280481f83f107ca514c1fd8c71181a349c5c88cc12a3e2ab2b58c19128a5547ea8f8c70ad5f04e4500545387e20f9437085372a121c94a2956ad9092182ab51c3fb2549205632a8814a6f30abc1ef845106824de41bf559d8cf219c460e4a01ad462804ace85331afe15ac6ce559dad4614cc50085752b395a8e500903f0a665a8c6c556ab956605dc0c88db9232a4a2c6d456a38a6640fcacd563387e258cab50cd310cea1c2c1fd9199068e2e72b4ac68d205e4d5435055e38caa2ccaad0c6470caa2e52a68c2af0d06199a6bcd63b0dae34ec2f496951b7934ee4388891105a20cc9458cc097a70fc46bc4a558dae3324b518bd29403295481f83f1140234eca688d792b0e1c2c33886d710e215ac8f18bff2bd232caa68ca55207e2804af58d3ba07e0fc46e38da318f234ec6648d79ac160644b3b4d3b8a5a17a4338870b0dae5a82500cd831b0a28045028bf318aa35bcb56870b0bd20994373918d0c8e194c6c08d3b078a40bc2128423084235e42e7852501c12956299916914aa15d452a86d7207e5344b1d95a110e2478c42485671b5e301c132942f0a8e0e12ad0cbb718e2578c64254d194aa40fcaa0903f14aa549c1f881912c161b5c38585e910e22124a688265180e56845e354d1a9a2295681f96ab2d5a5abcb3b8a54ad5f5ab41f881912c162952b56c6790ce22fe252ac6d714aa5ab4132856f17dd5ab62b78d7519461c2c96356ab8dae0fc46bb8bfb1b22317433c870b04ca5aacb0592c7195d5aae0bb81912d2a35f2b48ccd3178e32ecb488cc0a93b52742a456a998de1f22b53c69323c2586c07053e5a7ca13c295ad2b51089578e38595e2a97b0da4a5e56a586ca1a82984c6ef2612579ab47d5332d1e174ab50c82d10e135e636b8d7918aa35bc65396a10a625a8e377836926115a865f995e9194d53261b486d7105a14aca64551f84c2547a6fec26506d237f2416c3690dde20b2ad0c3690dde5682af1c4dd2bc55a7e239860aad3b09946fe52f584ca4bd2b4dc5e90ccd3f461308fd0a8a7514ca954a998e162a62a59c7bd109d3f46af38fd129655a66386870b181552ee13287a5a97652ca156c7a505595a5e386870b1b6d51f643b85e928f95a568ca928aad2709fc3155691a51620cc40d568fa3e21464a99568d8a22174ab45c5132d0347ac2745671a13a1992186c0710619177613285dcacdf173c2d481392a41597eaf3825d16cd58d61329634ac6f14c4b1b52bf86d214c495f51698ce645a2b27d387096156ee36b95baac931c2c36c9635a3825342b0fc61300be09ba40dc70b103514ce81f8532ac27037429455f381be0cdc200552f8a22497a652d21d100931be8f6858898a701640ed4bb592f6184a2a0c02f006615021a5c52b0b510d0e1a58343018529562b78c508a6729542994ab3882258d252ac5b12c39157628884e28a6714cc2ae8c712c3e314c2b58c5e8abb587c299855d18ba31e4aa3852f190a593c8cb455d8a66587caa3855d18de587c52a8575176a137444888331565316e2dd95f297eb1a0c3944a55ac3e15d462d455dac3e57ac62a45338a6658842ae86db2c76303443891e32cee3304af3825d172117be19d828e8abb58ecb1086db07e2224440c88330bde14bc501855d14aa137427885472c912fc61b491be94ab584cb05455dac3e58ec2f78a030a5e1b6cb10887123c6224441983f1034a0f2452c8a55182654bc8cb81772c163324af3836904c6096c8df8da30aba17b2501d5411b8d17beb0f963b0db6588444888331b0a364426e8bf48a6714cc2f7857514052dc612294309407587cb0c86db2cce2fc443891e32cee32941b4837f04ba2dc22f7d61f1af215ac6c94533ad1614cc2ba95872cd614bc38686db07e22244419918702ee582c2b5962f17fe1b6c386856b112220cc2979187011621c48f1888b0faa06941e4929d19660da48c9837f237e0e4c2f7826300ce17b24ffc5bb0e5914d633e94d88a671c34b0f83f12cfe14cc4ff8a030a692f66364872a9407137436d870d10e2478c4458859112220cc40c8a0306d20dfc12b968308e6185c2f286c52cbe19940bb86830b1616ec3944a0389ba1b6c3868891106645ec6514535acfe14d24ffc5332c3e59fc38686db07e2582cb048177055e2244419928b2cde35d229ac6db17f232b41b4887123c62f641bf4533ac3e59fc38686db09660fc40d285fd0792280c4ff8bf31b0613744488871103220cc8f19671194e0da4374838106fe098c12d85ed0d6a14cc29a8a270e620b6c3ff847d09e917b63869197105a461c0f685ed02125a02b38d60b2c1205dc1579670ad17587c6405689a32e5a1e2dd902ead0b19f430d568389ba13c2b40c17f0f020052b3fc67b0ce62fe2b3ed1952cf92ed6339867b176959f62978588aa5f54bc6da91871b8d59ee2979186acf30074019848e97ef41ec8ec86f917ed59de1f89675ac16) (q (ReplayFast.packedGroup 6 0x5c06188831306b20b4ab7fc1390452178c0e993710aa55bf615a82eaadf7193c6a5509b856a5adc84d8666adf30fc4a9056f78402074a54dc25d15355bd616b8430ade719ec43256f18cf621c2b77c2af26755bb6049809507d143f67fb90fd05b243cab75c67d0c29227689f889d21dd5b4604b96d0add3081c1f256e7818a03441b256e5818e035c1b24e6589c617cc73256e386560b3a2cbc59709c55b6e06f96daadc30ad41e756138192584ab6fc05f0c255b766ad864f16c948a606d9228adb703341b2561f8d9a091cb0f56d9856a462ab6bc1ff24115b5615a9556a77b00bc9de56d39b3613746d756d188c200d2b67c10702895b361af8312ad970d7c18584512d930cd416956b5ad6a2eda15ec66305795b1e1a38b908f9b1f341bf53798d9e1b349bc56c587e2548413155478db6551ab61c25d21dd5b061de83c6953755c4a049274831f16c429f818f1536470e2ae85a8953716c4afb85a509c6063c8e145338a662a6c6be418b83161692a94c36b06fe1c2ca9456bf8df65ab436856bd807601daa50c67b05e13dee7bd8f512942438ab5dc36b1fc95ae616a82cead6f097493a56b5986a0ad464256b397ca15d45ef56ad86ea5ab2b58c059255d5abe5f68c130ae62feab26c20502e5565636a95949ef759347bd56ad86ee00d2b55c50b0a515a8679885651f3d5a7e02388eaad3b0cec14856918a5214343504349864e0d22b44c6d92cef54a493a48af80ce22bab37c48f0be61852b26c2a505323d82b1ec18b0432075ab1bcf8d2c6b452c14f912eac6716dc8c08035026a154ab18c64d1641076e0ee81db04324822b17c15102d9589e36783b4a7d71b6c9f54f7ba23e52847bd480780d2201ab0cc5b52645566608981150da108961129598ac2f54e488f82a31ef557de2d885a2abe30f0c1da51558b7a4552adac8f50c9e29324beca5711ea25f44598a4cab172e5c13f8dc4a18b087407080a7218954e615082ab1ec154862da8720aa3f029c1875357881a4d5aa84c3f7014e0d7418754c98a7a138aa5ec017004e01ac038849509a152ce2b88c6697df2fbc2bb856b17c12fbe5f7857117bd515eac58d410ae235d26b6cd6d0aee35162b58d449adb35b42b88d38a8a7195459053e998360994641537988e25912984d0ef2216198c88252f58a3e149ca16509d8bd21992637c6cf18dd37f621083c49b6310849ef4c6f8b8e24c25dccc6f11152ab6a5982f094970fc4212818907c9291e36b8aac9403108c349872a8cd3172c39745eda7da1ca2299c52f17710bb6211963107c5098e17685330cd237043858c0f0cea40fc6e182630d9e0d9c63991bf024657746bf85b70aa5098e17686690a662804b588db11b82303c81f8dc3079231cc13196771985098e36a870b0cea1c4c3e9888b23da21c42db8a4b148e06943748369197a46fc1bf852b04b6098c2f64bd3a13a461a334c2ed207e14cc3348dcb15f315bc6d3466995f20bb42998a010ce619a41b986cf0b6e1c2cab1856f197a32d2334cbd30ce619a265ec369197919a66fe8af90a660bb43348a010b6e1b5438587130fa64bd42b78cb506d20e0409185532c7a14ac0bb91f6a5eb15bc6ca4dfd95f20bb429995628cd328042db85370cd12be629982ed207e306463f86db0cea1c2c1f896ab0a660bb481f8da91bfa14cc176903f183231fc33a870b15f21b2436d888b23da36e4535928b2d4205dcb194dfd85da40fc299870b183219d457c8db918fe0fc46fe52e382462fc26fec70b0db619d444591ed2d4237f46d44af98a660bb481f8c7f140216dc29b81912d6224c42d4836715f10bb617686cf14024afe2db93e8997b32f42a94bfd8a622c322eec6d70bb9162e332909d0b152be62e78cbd0b6e5482334d509032259ba176cbfd05da19a4608867914025ac42998af92be147de3859626997b048c8df4a55abee181a334ca5517fa0bb433885e90cd22ffc37392e3162119a652a85e90ce21c2c50096b1197a2ff41328a550bd219c43858a0105da16dc36b8af92c5e46343348647196633142989688997b28042db8bfd05da364c57c86e70cd232f269dc5f728ad2956176903f14025ac46da8bfd182617a4338870b1b4614c457c8a54980b19c438586d72c692ff61768c7705da1b5c385867114025ac46308c6b0a6258f40bb91952c990bb68fb82ed0ade34ec5fe870d1402301433c955d0cf22be465c51f78ce22ff436b8a010b6e1c341f8915d027247dc2a981770a56589a6fed61725152fde33c8bf69af3191ca0248158bd219c440a4d3b85da15bc5d68c6717fa34ec33886d722ba11cc40d88192d0534ee176903f0ade549c6284d198ade15d45f74af984ca16dc1f8960902722be415781dd01321564a8792f508e61edc35b96ac97fb2ff450096b12ced19a613286790dae52f4295826506d20dfc3e7884b0cd2182a5fecd1914020bb4b5896191a7615bc5fe4d3b8ade56d4658870b2ab93466500903f2d62595a5fbc6d704ca2fdc4384bf58b762fd25fbc84923c60e141bf81230d6e5a7c2ab4aad84ca0da498442ed85da2ab42c09676955b0bb481f8aad1a3205dc5fb4d198e1a1604ace86d71af234641328c070a6234ea6bcd59d0d6a17a46bc8dae9a331c342c0959d0dae21c468c969097ef40fc1768aad0e1a28042db959d0dae0fc41f482af1bfa) (ReplayFast.packedGroup 6 0x417c89d916f0c4e45da82fd05f226e188489e505f8c4a188c8b84fe78c4a189c82f4fd79fae06ac0d38fe69faf3f5c0d6908ea06b40d47dd502ba0563ebab01d3372077007c0425035a08a06a481a502ba05606a481d4fe39f723ebc7dd8503047a116425a96029fa73f8c0d38fd2a11706ac8455095835a06ac84a57b3973a2cb41328b18af63097412f8c7eaf5f5ebc613825d17855ebe130825f17495eb6028960caf5729ac49d826512e10ace15980e0af530a7c8045795807a5e52bd3c2ab00f95e9601e8076af470c0413857a1852a0a441d19206af3f00e4052579d82160512bcdc10b03015e661fa81d8af2f4a9c1a75795854a01d2bc9c44726d15e462b0857aaf1f1324254578d807201dabc5c6e90dce3252bc4c5b302ea178c0b68553077e5e1e10290f0af0b141cb12577d80365df2bc1c36f07a15e063e38892aeff02340458fceaefb00c4248577b862e0d52bbcd50101355dde894838b22a55dd6028827504de5dce3408612aee3092c199828e9b0f36fc6c385751b915dbe287846709615db6081976b899a0212bb4c62328ce1e8c42b865caecf4f0c24f9765801a004c90c576388c21572531ca630d091a2e282868a83ab19fc0ea57618b5a171c2d255f986760a522e2c5c50a0e168a8f2d1e524012956afc86a914a957e6afc8700a97303b4a5c8078aebf1a3431e530d86d64c32931d2632bcd11be36585a50b5211bc2ae575da3021542badc21f082a114abacc3ed07ce11440fa9734a5530fcc95456d180be5b428f7d1ef0b1151f636b947cac6b01ccb0b9634aeaf160c85151598c4e188c8ac54ef863253babaac6771b9549260fa809302024922ba9c1f503355d3e22d804b00294ade03192b6ae2f0254048830911ad5a8601d8109034e03ac0c0971700ed577e0f8855f2d9d576e280946a825f1dc490e812eab6b03f403582070ee555ee04a833301c152de27d845d0939524e2649340a91304240f08180a7b7175c0f39524a727045c1eb476b80761daa98ec1e90289420621f87208c5b07c498e456381ee141c91a801f09d10e4e3168563072528ce51987f4a0db16bca4450698cfe472a4ffc3fb13fd3c8e07680788ac7158c39c495b901247140a2434d8de2256c1a64ec7a57e28721a6c34d00da01ac76391ad272605ca763c6c7145a4afcba449318d921b1c0c8893107e24f6a52bc6f113a129460c883f107c92936281823d2c05292602389dc94671f7449449b18e1e1c2c4d849c382fa4a2a4adc6f700c215bc4ad497dabc2098a1a6c061069a15bc4be49a38252136a4bec6f712b7289402389dd00e201ac50e84d1008e277423984852bb62882494c36b07a123d62d7903c91830dbc1c748a180da0e2c840434d869a1bc44b6434d869a1bc4ba48a2c90b703ac109926900ed0d36378807100de01b4516834d10b641c42b0912890b70d34482885b292626121a6c04713ea24141a68a2d114201c4037806b002e0094268848514ce09d4130856121cd228648283bf130a216e13f86f714e517062db91dc869b01c4037806d00d6005c01284d1090a299c13a826120da41a2182c485298d09f6387836b0e71018647a806114ae1c0c03086f114ad035e1b783fd071d0186a4c8a4d0dca56d4abd9499149a031c00b802510b6018406b867f06be0fccba8868314a217ac33986670cca0abc26e830b061e28cc9d483050b6248d206bc061108e5264ada8a4d01b2031c0378027002e24a4a7e8a490dbe19f4057974f296e402405188c107ea1c842d88a3309d244ec26e8a5080c35264ada86d501ae031c4e1806106ca24a41a38ec72de50186a4c95b5149a1b9438088850ff6220c42989c30f962284038806f00da01ac030867f12fa1a0c52885eb0c5618a4a5b827d20ba1be44d1895b077a0fec393843108660d3414f820b1f463c8cb5085010b82030a4adc6cd12b649d412b82610c2a29224bec67f293256d452686e50dfa1c0444287fb138601bc35083412bbe0f1c4be55dfabbe4f7aba8c67f06be1a82ba7c3bf2925443e8878618ae9b12149fc574b8cfa3d0e2428f42ae932874509856714ad5d1e31c969ca2cf01048b353b983d64ee284ec67121395a6e338969aa04b19c481251b7840e46da9d5c0e727555c36340970ca7f316bc9fc55b18db656c2935c6db24d5210638588408b0b1c342c245bf80ca16fa920c32924811f6e36a87da8e77019439d53a583ca4e92a6ec06529b9580e313924f0c8957ee0f196ce85cf57ec172c71105ca0b9cb0155fb90ca21c43fa91e32bf610e21abc35d06ae0382ba2c5f723915d0e3788729067a54ca34bc6f70d2e1caab9fd03f19a61484b9f8c9eae8305f42c4573f8ae232e2b9ec67d2e775a541e25739825249e2b9bc05d091d5cd6080926eae674804b98d1e524f15cbe395833705da0f9c08e819cae5b08dcb9249ed93da1c029eac69127a95cae349872eae53172c9be5727866250d2b92c41b08320382b91c23708a158fe1f6963eaab3029caac572180b201740e9571f8126025c2d4571d8d8e1b24090571b81e202bab8cc5f30906184ab37d66f0c355c5e3be8748ae2b18dc368571387ea08bc9d157118a5e1522b87c5370a7648223e6c3fd0f995c362fa826b0c29094e12982d2ae1707d4904570986ee4822b83c1f903a55c16169936581964d92b81c5f52dd5))))) (q (q (q (ReplayFast.packedGroup 6 0xac04991ab052209d47a58f5d1e6e3bfc7b7823f05b620dc7b193b90fd20aea41bc39d0e4e3c9c41b8f6a94c3034400c80950056024c5308a77135e0f044e68291120209d44b3826124ea3cd47a68f4b0f960f2c15093309e8b3d147a5495b918e1bcc4ad86251ec9256e4ad8f65a07e29da4adc029019e0344015829712b60554793495b81a200ac14b856101263cdc0f4810b012e3da47b284b312b652da7b2c9df0c92288a41bc0931e6e07a404b8f6908ba13ec01680190aca160c2e1883724aa127425984b709223d92967cf5d0cc63dba928c1a9042948e6016801909213e864588f8f812a024c7b948c7918e0f127c4c09501264bc27b9c3ed07cd231e46391ab14fa025c04a8f731f121a343318f8e9f37221c96792ee918f1a34068802b24721902379d7270de61a344634f9187963e42463c0951eee025c7cd8fa10cc629f2379c6f30e0e0f0c379861d01a202540158093051e190c36688c7284e0272463c0d100560a3c7b380192ade02547bb829d118e49443cc48c7812a3ddc12080931e7a024478480d1019e0b6c46382bb0792539ab93d727207e600653597eb8c962422b93c90101a2006401582911ece0a74ab7c2751ea9552e019803106f94c8e33f9322aa0b19cc38586db0a621374416885d0cc940562db8fd187ea4fc2799c6711fa13c8632a97269d8f1a04245954a9a2b0c4407a923495cb0bd439f48bb8d861c6438a809501225bb4187809a8c13104420b88b089ef090cba3421989ee5fac10c8ed289ef3c8436e86c111763b1c516421989ee600422583411e42082cbf586dd0dc2541410c8d77301a345421c87f50fee1f2c43f901484333c84a8284f73002112c1a0820b2fd61b7c36e8547043215d46d48d23170e098421c87f5108e3ccc35b860884333c8427b980101fe605cab78ae5143e086428e96c0aa0b1b74370950518a160662cf91b0b0234a9c1aa580189ee05a4c08956f2fd61b746f88e511d8a00ec08380ed3001605e790980eb02b1c5c38c94f501fe590cb60580180ee1d1c3b79801028e3b741c38443078d5b0635e86c30dba50e422592c52d81604679086dd0dc26042142c23d05360a12c08c4b31901603e36e86e119015fd66c5826116f53c8679084f704525fd4c07857702521484566580f9e4213dc11497f52fd61b7c370980eafdf1ba481895e6afd30f1c7694f218dba1b846288f2118d155be27b97eb02be3b4aa82d52718c148de5938c7304be2eba27bc4f730221b74a938c6918c23c862bb8c0f8a42310a54cd56f2a0a303a306c261152113dec0881292fd613dc54397f52fde0984c0a44f7824660442a397eb0e2e1b7c38c86dd03ba02643068575170e36a413084f68c1b048cc0885472fd61b7c36e8f21246e1834c0885472fd61b4c130867715322e1291bd23716fd3c8638c871703ba0264c0b86df0dba13dc306cda90aee5fa227bc67709ee3c8430658178dbe1b746ce8da3302b19dc52a58138d6e0dfac08d7eb30221b7c36e86e11aee603e6b8980d301d60463708c50b01f29543388d74b01b1b7c3708b6f1ae20984628580b8dbe014413a824504e21c6438a88ad23520c3ac04c8031049601e36f86e11afe2dcc1308c54b00b4b7c13a52d1a5a252da93ed27d2a995f3e33c97ce8fcf1c5c36087e7281e5dbc2d4580389923b8a56ec6df0dba2b7457e580183de5b3abffc5e728fd5fd636e97f4afdf1b7cbf78c62affb1b743708d43189e5fee0948ad6aff319c454c57f78e2e088410385e2afeb31a436e86e11aee04a457657f38dba1b8407097f1943a28b2579c6dd0dc232ac66885750a42331256ec6df0dc22b742ba8af2930719dc4c157ef82522b9abf5c6dd2fc65fac5c385770aea2d84bf6c52116fd5fae36f86dd0e2a5fac5188da9145a192cb9d8dacafd71b7c2bb85750caa3674bf4c5211a915f8e36e86e12fc635dabf3cb2102522a12bf2c4cd11595f8e36f86e11ae219545b757e18e2e1b040699593ae3e174a572c6e115ca31840948d6e91771b844fc88bb0252254a773c5610abe3b9a8c7c58b09ba463c35a9592ab5f3574ad78dc68b1719cc26e858aafbf0dacbeec2b507a95a4e3769692afb719f4be086a0afb357e4a7d86a0afaf564427157d583f607d4ae143e187c2548cb15462b86d21bb413f96150c5621443e457d382220f5abe8c0a7062549ae38585e924d54e2e38791988b371b841fb938a88db11b42cd84e8af9f099452a5325803a4c92be6c17d10d55f2e19c839b26595c9e1308a54add31a0430a54b18a325c9a891c2012dd1230613f88c09eb3448ca588f58a247448c14f829b21fd448e87582a522455f2615382991ed95f1e38d871d03b15f1612193b6af2f5e541529796a5b714dc1b9819925b55d6ebad841727be114c11893d4af871b842d78720af8331f49aa91f0af771c6c38f830eaebb16dcbae571b809a5c6a5d3cbcd174e098458452b58a5e17a423d92ab09ba4ad2948c05d0aa1422e29892909fa75eec8458fd2af7f16dc2ab57bd812a0cdcb9a57bb835a3f4abdcc1ad034e3f328a9d1530c4a4492bdbc325050d589e363962692d3140c4b457b5866e0b4a06bc6ed04fe035a8bbc509095d452e8b8910922960a648975171a2e20a9c14e911ea2e343dc15090e2a2df5c9439646a58e161a9289ec4772555423e36c8864a0bf) (q (ReplayFast.packedGroup 6 0x24c09f816503b120de97d84b08f6f0fb4b7646f380420b7e069802d0a42472215cc6d721690ade36486cd0c790ace38786db012202549c5827b0682095c1844021a07e0082050c0a1205105e67ee9085035640e2074c2a305560aa4870409f8122006404a802b0612376c13a402182f20084780809f137225cc131409f804225cc04f890914fa0aa415587b68043242453e809f0546018c06980d1019e008406280970122021c04a809313aa1bcc159898901d226e4a46842b07fa445c8529003226a41cc89982b9056e039401c81e9021613ec16f40e9813e242437988370042033c06980c501a20acc04a8093239e0f1c610963527ce03a241bc021019e034c06280d1056624241b283c72c691bce04f809501261bcc5de89b9121229f4154870b14c11bce0bc890914fa027c15582a30122025401583fb0fd226e437983f7106e5eec184830f2c861a049db483793aa034406293e70b36285c36c867327151bce06880c5012a0d9449d82b522260e6c89f4179813e242415482ab054603440628019012a00ac049817913721bcc41b8bbd1e0a0d9413790e1073643da41bc09f12120a8c154817913721bcc06980d1019e0084062801900560acc1e3963521c64f9c1b282751e6a03a2379c4111f1d05e6469890914fa027c15482ab05460344015817905220a3c37d88370de63cb23dbc93b0cea5bf43db91e31c093cb64ea897124ea1f243e591ed24c21fd47968f4b12520fec49e872d146229142c4c5bb0a6216227a5c3cb08613cb6aab817d127a291241bc8d314b620dc4ea820f08721fd43e58e05a4ea25c241bca7d0de7522c379867512e624ea379ca7d0e1e25ccb6c893a871f1c3c0bdc20f2c0905e6469809f071e05ec379817901220254049909f1ffa06a40d590cb02ca4132379c0970122024c8039055215105ee0488093200a429c0d481ab21a2059482941798cc2027c1c78091012605e47ff8fcd1c0a0f2c8018441271627520bcc45d09f6198c15c82b700c6021c04980e5007205e4855869d214105e60bc817b24590e3e03180970122021c04a8093225640048519129222a039401c817902f613ec22e82b7057248b204fc0d10056027c1c786f305221fa449f91fd14ee24244dc88371e96452c12b8a7d14c325c436d9676906f027c1c786f323fa29dc48487e9137229f401580d10522025c048809501263cb453082b5054224ec7b4883709ba5eec9678f63148a1c9c2d34f6593420ad451f4f3b86e65bb2379c09f23fa1bca782c09501263cea379c09f01a2031404a80931e0a0d9437989b91e770dcc8e746f38de624241a0838f1e0a275406889711e7629dc015829101263d9489490bf053a0f2c99992749ecb18843128efb8d3a44c2379c909071e3c1437980c501a20d9453b865113ee29f4385867d00560a4401480191e9619cc7b28efb024e04fa7b2c9710db6024404a83f706223d7612b827a9df70e3c53b80cf018a234c77d8f4f8a4208e277dc09101263bec7a78de89e970244049816902ce074c4698de90c4a4ca481581a71e7b06ac7ef4f3b871e29dc01580d10522024404a80931e5a3cec0b481671fc2074c4694f3ba22a18948a24f0594fa027c049953712e626e449d82b5077e24ec4848019012a00ac13796c312e10e3e379809f0d1a532a04fc6f31eca027c379838f1e093cb67bb86251eb93c1606880c500320254015809306ca19f47d088b1087a0fa4452c26f0d9a18521c7c38f116210447c4438f8de61a0481f80e9812202544c48a7712120f1c4b886ed04fe03a41b48f8907de0fec188838f04ae498a074c0d1019e10ac0158297131227544dc8a7707fa454a04fc6f3013e03a44524de99fb240d2452c8a51bb603440158297003209bc208903f12120f1c8a54ddb812202543408f4a94c33dfc3128f5e914b034406788b1085503a67b286f2813f1bcc04b8091010e02540498f6f1ed640fc452898914fa27546ed8a61291a26e479e83fd1e763dd47828f931efa3cb415b82b901d213ec22e81e90216030c91684dd0f02027c0c04a6181a2025404983e714c21c749784ddb8de629f438589d51312034404a802b012629dc14b8ddb1bd226e41f583e71f1225c4366871d1276185433a8257258d37a679e83fd0c4a3d8a6edcde90c4a376a7c8c67d0d413cf604a80931eee3e4479e52f1aa0e53627b5d03f1ede3dac4ea4f6f812202547c7809b0d020fcc1874f6b9212262436f842d1ede26e41fe8f6a9edf008406780d3018a0344159809501260fac7c483c70d9e1b24bd6914a9ed710b401080cf01a6031406882b31eca29dc1e391529ecb031401080cf01a603441598f358be21bdc32146f38de63cd27a6c67f1e970fbc1874f3781a2033c79b4f35a07e29acbf58f349e6f026c2154f3594ee034c06880cf00420314159868d0c81308636494f094c3190404a809307d653e461048c79f5a180c7dc46f3918e1bca4adc2b521dd231e81f8a6b118e242432583c514ed231e81f8a6b300229dc81f8a7d0ce21fa44dc841713aa1c3c36b86f901a6033c06280970032024c042868d205e18f42dd86cb0a42296c2e9883f0b52083c2d888d28fd3025404987e88de70254049895b0de61fa62108bbc8de7256c46386f314c21fa4c004837812a024c7ae83cb1e6d1fa63108625070e03440488019012a) (ReplayFast.packedGroup 6 0xb541b285d911960bac46b83470566025c04a82b509ba450213dc5d9119609ec46bc89f120109ee2ec88cb0f6e09ec46b88dd113e273246ec67d0122025447083ef2bca2372470c89f135d23767828f891bb60fec1a0889f12ce4cd44c048d7803200ac1378f6884f7232c2ec827b0ce60ace44f8a7084f71764175802111961c3436a827b14e214d47ae896a84f71edc46585d9113e273401082eb11961c3436a80d1012e02540158093052224cc4b3827b0566137414e911b079642a2452c67323ed1ede4b985d90cfa1edc04d83bf1196006404a802b04de14d47b4890114e2259c4d7825d12b51ede00c802b114a1eda465c0210c9e240c17584dd0ce617ac01580d10c3a0a4438686d501a6025c016888b10b2199434184b120bd2316107920085bf17c434686f705be18f244fc5f10d1a40bc37b8f2d0c79176601085d90caa227c46b88cb05d600842ec889f118a19543868019012a00ac7be826504ee23a448188e111ba41ec4ad88e491c30efc46ed55d11c1232e01085d90caa237401085d90caa025448180c501a2227c21683650056006413988d705d6025c048826509ba43f2462c6710cf224da44fc89f142d22fe36a9198913f008433f82d50bb2195436a80910032025401582752e2e0c441a083ef12062394338889e8bb32584175870d0042006404a802b04ea23f453285d912e624b4a5588bf1352026c15a83bf21dd22fe5328973125a19d436a87b706ce598a2ecc09514ca008447e82eb0e1a1b5404989c7117e17644d48f05177a24b41fd90668bb3258447e8019005609d41758091012a176454d892d1ec60c24462834102fa28cc21848bf804223f400c802b04ea0bac37e80d1019e0314048809501260a3c1e3914b06ca4f9c7b18311118a0fbc4d4842b0bb242ea45ec129157522e64d98916913f4e2c2ecc7d91e950bae2ec88bd11720bac0498097003200a409f85b10b521b2c04881d907ee5e64be3802101a2031445f889f0d1a5a9245fc02d2e6e1484451489f8c263d2a175c5d911720084175889f28f23e2c51e864f11e5227e4fe802d0aea28d4290973685d725642ec8123117e0e1401088cb0f9249843e7885f0f7222fc4ac80190052176445c813f012622f404897c71ec6249c44f8021012e025436f94d90c2a28fcb628f65147a179433a89a12132432417782eb21e6193c333933b03d6224c073832927821efa45fc959003200a42ec88b9027e024c45e80912f8e3d8c49389fd0042099451c94d9147a15d43268977146922e60109149119645242ec812312b2008436a8a3f0e1619cc45c82571e3122e633e9149004214d430d8a3d090a22e245ec5d9004222f41148139114522f62ec8123019e03140148019027e51bc8a48959117a25cc33f82390b66272c49f89a106d623bc8df48bd917e082c493900d014657fa2ecc5d9127a45244518020915319dc3398a649147228c2b58575143d228e4fd856f1409198636586c72ebd17663308021114622fc11485d91469228e45186e10cc2256401086d5019e03140d288a912e619fc11c94cd0b6614ac4e58a1b127e26843738a3f06d619cc8c985e9117a28e2454c8a3124e403405188a9146a176401048a9924e19844ac820b00421b540488019005608d44e08a1b117a28e413b864704ca28f470196a30789228e33089590416008436a809113fa254445f8129132e249c80680a3115237e44514997819e03144b982390aee25de29089e092a31984010822928d923be3398a3e9153028c09481b48cc3198401088a9119728e432a88f2915319844ac80211152286c45ec5710ade27847b58a349153008436a80910126074c45f8a3f115227f245cc64d13c119860109149141219844a8856b12a91986048809303a6008445c86612292008436a88bd12ee284245ec973003200ac0948eed117922a609489768cc3198445448b9a29222e2454c0210122024c0e991490daa22a445e812912ee294a45ec02111de193c50748a9804222a432788ca8cc30084048809303a6452437e86d5003200ac29a82571eee09bc33088b9917a22e2330c70b0122024c7f08f7512ee19840948fd304f60f1c78289969eef00848a48a119422294e2ba8a530aee14844f948bd8ad622f2504c0910126074c0108f77229200847e48f7d025228227becf7d00413f260108fc91efb3df44b04fc99f923dd47f09149004219847ee8a09941219544774fdd8e161b54847889110e221f441091e30ad62aec5114fcd825246fa7e4c02114ca195448149b3916a273c4e089b313193e4e26e953a942f00844b98a1693670ad404b8091012a024c051900f1f9e13740be89b29efb195446e4f75812e02440498feb1eea424c0d68fda9eef231432a88a892ef3dd47f0867d0e16198444891bf10e2208435c836b06d2478c1c282570c3611cc2a489970fd225da7bac0970122024c7f590369edf12149fd93fe9ed716cc51d4f698042235c32a864f125a14d44994f63812202549ac4f4b9f920082776c26f0a69285e4e3865511d11bce33b8a7480431bcc0108a5b01a6033c04b8a17229229143868a7d0ce6137451885d30b7a45ec77691949e6b137433996710b0d3cb6a498f8a942f008450b86f32922296a41bc2b528f9008601080d3005a20da702c02d2391308615182ab209d298604880290032))) (q (ReplayFast.packedGroup 6 0x1c4284886f2b9a4ebca1c81f511fa3a3c2d18e911d124ab472a4a659d161a7474a8e931d1a1164a0886212576202a24ac0910dbe1b8402c9235091a125428e802704491b4e1ac835f0da603ac0728e69250a37fa529c05f092928e602e813e9257189473f46d386b20d7c39886d31cd239d494282f31bfe2564a8d84eb1cf11b4e39889370d3a1afc35e835906be19fc16a86d30c7e18f40378509028e24ac745928504864ea4708805b110206b4717492b83be018c01f892b05ea0bfc7408e950646573474794d700ed24ae01f80731256090c90793a900b658ba495c1df00de1c6416a83111c025dc403b8881070e1d1c0d4876f1caa05449748e3f1d2222262af81488da724dc34e80630dbe1b741ac86d300de516c14894611d263a54019823b1d0222242568e8d0c4228e2444c69d1d2a0c8c04682d50a3a546c0a38e8f03be198c27f926c8da71cc449b869d06b20d7c495928505e6256444486d3004a005c9d44889895a2934771895b1dee3aa475b8ee9070e116428188890c4e493a526c6df0dba273451ccd6916d219546b046d38d3a24dc398892b05e60d7c1ac928512b21b0c38c851d09c6051c0ef88fd0da63b8c70c84eb1de11b4e3698ee51c3613ac77946d394721b4c1518ea31c0e13ac7534a3980c6188c7038e971d4e5e3419194d68da71b4c5958b9f2a522d32495c6df0dc23a4c74a8e7f1d16188c1518b9908f62dda398c9370d3a1b7c35f86bd0dc20d6424684c90c7a1cc4148956b1d263a547468e7f064e0a8c4b447318dbe1b8400e92de829b0c9c151875c828f1b7c38c83610cfe2324964809128f5012e36f86dd06c20d7c00d90230096053408781110e620f1c0b28131070e051c71f8e551cd248cc07591c50e9a24dcbc692351c01051e36f86e11256012c01e835f0dba1cc41e38387029a04c40b28111021e006c1b08a4d028e28e41548ee2949b03ac07292351bfd051e1af86dd0e620f1c1c3814d0222043c02581050dbe1b8426197a50e8e1dbc52685211352051c72882a90c062dd45ce85751725293636f945f09865e943a3876f147b39449198e669473398c9478e4a8e630534087804b06be0d8439880230052232451c807302e528e60988a178a3e08e2398c0dd029a043c72381111cbe1b7c8118e850096008c014802f0e2e1b041ac8a39040e50e476885a51ce203ac51e8ecb142e1cc43a3823d0ede3a749198387250128f636f86e112551cc6025802300520d64017814d021e1b7c8118e850222397c51c94391ce203ac723808b007a018c0828a170e8e1dbc3988f2f08b63b348e98ece9473391c35e86c3076e3b241478e9d053608f48d94a35a38a1d3450fc93700ed285e49b97a4829b012c039802300520d841ac8a1101c21b0c360814d024207d40b64a118dba1b8428e851f1901283e4d48218941338fc2b08e8c93531b743708a091352159c2b78c5c9353282436e89a9300d282636f86dd1412601c2b58dc304c22e5a504c6df0dba1b842b3856f2fe9124e36f8e851d963b547238ecd1d3a11642b08627149a31941308da480970d84249835f06b2012a502c5610ab6393a4fec55f043127ee7268e311dce08624f3c5170961196e6d686551705012e00d80850dbe408c0118029005e1afc35e86e10d3a133497385210a3a18f4070829103be05340258ee31c963b7c7458ea3139a158414e8b8280971af435f863d0dbe408c08286dd0dc2012c7498e3f1d1a27342b08d8708f65f8a025c6bf0d7a18f4025865b12b63bdc7288ee91d520e1c032814308b208f431391c5045a005232dc6030cb627364e686230c4a3baa4e6ceab0c423a9232dc6df0dba1b846c3449386be006c36f9023020a00c401786e106b237644d98387029e374c34e89371be237cc4e68dd703c6050c3bb921b10aa124c29084951bce180c32d82911bba188c14e94668cb737c436f86e10c3a196caee95c93019124e082835f003626cc0a78dd3070e0d6449b89cd1bae078c0a191c51be21a7403286df2046376401886bf0d7a1b7437084931bce180c6248d6516ce279c12c864f2e9e35846f691bb0c79273634e802300521af49d78728938f15ac6a449b38dba0f1c6f149a98ad631e24d0c6bd0d8625ae0a883bc92a35f9c5af493792d6254449b8ee309763b7a49bc4b3126d2606a30945b062125464a8896b096626042548de69303131c4c049978d3a1af4395498192d612cc36f86e1091a3b8a4b5c4c312d525de282889492d713046f8895112c312d4774495b8dba5fa24acc033003e43524a8c4b306c2580a49bc6df0dc21232499c323284924b692294dd124f004424e490392064424897829b1f19240e48182a3053a3d42481d0e305523d82480cd3f15a604a462548fda39e07fc1f148f38bc2494a477c2210bc523a647488ef1e060a8477f48ef85460aac7ff48e9a02e5ea478548e5ac2e58da470d0cd1e823d2246ed61f04e1235e07b96aa8bb341642ec8f1f053e415a465c11d0335176661082a11e2903a67ac85d901d23d123dbc6031a7917667ac82a705520a747af42b381f609ee0298084804300ac00c80c501a2008437e88cb0f6e09ec16a8365056617644808291135e1fa413783c722e1176613d85d905aa0bae00c802b1dd90ace3db827b05aa1764465801900560acc77689cc8567031406887b704f6) (q (ReplayFast.packedGroup 6 0x21bc0ff97e51ba6377c6f88dd5053a0eea108d7e51bb105fe34e86bd0d7e190c49b86c305fe0bd412a810d06be05fc8cf8269092505fe0bf86bd0d7e190c36e8dd91ba6377c6f98deb1be208f414e81e3011a140c3138a4d2ed22d645d092190a420844ad042698122012c38b86bf0e321b041b0806b009a22b40b3919f006a14742388147246a58f492f417f863e0c9c75c410d82fe03ac086835f0dba0f1c369839d07360e1c27382f5086a00f402582d5126e5e943a387490ede48c43cb873112420a14193829b0c3a08f490b82691d6e18943018eb91d663ac428b91a08e631b8472088792466389472b81bb14c905fe086835f0dba0f1c369839b02fe0e1c27382f5086a00f47368e6b0536485c91887470e611b4e0bf835f0dba04341e3838709ce0bd421a803d00e6012c3708901132e05b453281bb0f561b4c1548eb68f57139c03986dd06be04340bf843505ea0f1c480899702da1b840258a6503760e1c16a823f134203ac3d549a19ce638f41338e528f57139c03986dd06be04340bf843505ea0f1c480899702da1b840258a6503760e1c01e87ab1c92398494782a91db9099e13392328f5710d411f84e700e605fc0b686e1009629940dd803d05aa268471d82bb0f56499c50f49a183ca139c03986dd06be04340bf816d0dc2012c53281bb034a0f1c1c38435007a2684a92905b0f260aa49238a3c9343079421a835f0dba04341e38387007a17544d48a350291265e1c3815b074238847138e2d1c4a03ac1908920920305fc1af86dd021a0f1c039812302da58bc03688a79422051a0bfc35f0dba04341e384e705ea024421a804b0d7a1b0c1b082d502ca057c0bf82210452265c45383bd0a3e4b12453c6bd0dc20e6c48088a72e5250e24cbc7170d861c643608e271c3a265c70f9753033a0f8c2e2839b2d823894038829b1c6215844784997847e0e1c91987710eee490c90d82bb134105fe08686dd06be057c0b283c7070e139c17a843506c20b540bf8e271c3a26a411f8997034a06e470f9233253a1ddc1e5921b134338b41cd938d1c49265ea7a952d03be07e470f81491c5a099e3b89243057505fe5078434821b1b8402584e7021a05fc21a8e2b04ce08a45074267821a139c048836106b20d7c13392e103ee285a133c6e10096139c086817f00e605c20bfc1c514c9043621a810d05523b4a086ce7101d610d427382f51d5e08fc01e836106820b5403a87470e921e9c3bd879704d2099c4cb81a51342048c0dd8e5f0576078494a84310fea1f2c93c8381021a05fa4d0c07302e9265e9dd8ecb0c063b4a398c93700f51b4e72d8e431cda03ac94744e7926e19fc38c843504ae0c4404a804b0d7a1b841b0835906be0b5427386d30e6204fc00b899726aa4e3a398c03d0e2e1c6436e81a503b222046ff869d01d6386403b82a90e8e1d343b787950e62383c0f282151c1a17541e3815b070e37ec4d481488e63386c70c80950d7e1af40ff83df10de4e2431e8e1325d2188447f46d3812a05940ab873103f21b4c11489a914225fca369c6e1027e005c36947318d7a1b0c1db97711c8e38347648e9d01ca0e2cb2046d383f2285ca1144e7926e19fc38c843504ae0c44031804b0d7a0d7c16a84e71bee1a7407288812f1a38e40d287470da638849b087288da7069404481a91c3e50ec71681e50652210c9e085051c660f5c71a44e7926e19fc38c843504ae0c4403987170dba0d841af82d509ce0f1c36981dd2c5e1a7449b867f0e3210d412b8311012a1afc35e86e106c20d64437863d13021cc428e92c9114e2406154829b1d511cc635f86bd0c7a1b8452689011dee3ba43138ea88da70d7c36e83c70d3a025435f86bd0e320d6433f815f0da621bc31e89810e6229347288ee912b3158410c47318dbe1b84290851d297a6052369c6c303ea07e4a3995351341139e7068ed3110206940d681ab12a239c472f81f51e9d125628984e2886b125439882f312b21b7c3708a530dbe1cc4a3c84950da60d6449b84e7086a1a7470d85050a06385c7ce93ae886b24dc273835f00961b4c398849505e6256416a8881034a10d434e936114e23bcc2828eee94e313fc2758ee489cf125439882f312b21b4c2738a712a363852538c69d1c360bcc35f8e191c121b7ca3c86bd06b2198c538886f1c2618f4310945b14da293428e814694e31af40fc872a89cf039424a873105e6256436f947900c60d642738e091c221a74046803f1c32386ca8d83231c2a116c03b87471006210ca0881df10de384a273c4950e620bcc4ac86d300960d841af82d5086a139c2758eb10d3a3b9401c80770e8e203c49944e78072022403186e11d6a1a747788ef3064601dc4408747034a210ca7181df1c6608e42908950886b1c5c37086c1086a0694440443589c6157427380dd086a066c2d24731892a1b4c031871906c20d641af867f05aa0c4470080950112039401c893700ee22043a381a50d3a1cc49b08e951d163a4427585051d1e141c9708e3f03e2210c19483271d1239fc0fc806f2845299602a813e92a31b7c37097fd297e19544a84495892a0bfc17a8e810da60d6434e8731126e3a541918a711d1a140c5324a7185fe0bd474080910e2e1b0c38c86c114e1125617f82f51d02024436987170d861c64360836106b202e405d869d126e3a5424a8a6514e3) (ReplayFast.packedGroup 6 0x37ce9b78fb49bdb3ed491d8fac9bbf519c3b18fac802700440098145244e0a0a6edc8091016471490d8145001e0a0a6eac06b01f603826e7c3c9034a066a6c3c1e50636210a5abc08d0642495a5aacb5516ae33e60af8fb4863f0c6418f8fb3259a3ec25aacdf702ba2d547db83a9075e30847dd850312420cf47e14c21a70e466a5bbc2a31f812d5e0ba839d1f6e2d567d5815100da2ddc06280cb020603f47d98ef902ea10bc1d083bf07863ebc14f8b5d16aa15bc2b88b570a362d4a5bbc15100da0e1c05d84f91bee1b4c77c817507420e941cc8faf16ee3eecb2793870c3a4cdc2648fb91f824a8c151874724625eda5bbc0bb018213e425e84fb0a063ef47e1809701c20cdc1988fb11f66090414f828116b3488403e4b4d88ce466a579cfb507423eba56ec465282d2aee7da8a7187423e9a530c6251f81294e0aa8fa6949b092c1218309003a5db251ac2431f5a28d400e976a947b3ec47d68fb306120b5c51e4a35849e092c7d88257019a03ec7d9830905ae28d42658fc10c2e231c51ec2a7162528d601991c8924314044908fbe943f51ac8cf8fb8942f0cdc28984e324be00cc2cc82d32bc20b32508c3a11f69283e3108fb9118e12dca0895510cb9282603d82a305523ebca838fac940b0e6c7da49fba3763eea4d9d2331f51243e046890e934350347d44997850e48fc918800121051d6e07e875b09661d8a4c0c1691f691d6e19385030c4e25944ad875a92cb0a847e0495b8c4e140c92a879d093e004c32242f781de079c17b495980d603f44a8d351126f00847e0492189f63ef404b95b485ef188c150814d011a022c0058fb11f5247441ef83352d71053618c8067243241ac90a823b04823eb416a8fb105ee502c8ed83db2a5504963118125029924060f981eb1f7e167c7d441258002002c092468f80e23f04010868f275d23f605b81ef1f4e0574453c07d1df11eae9618fa68f2f1cc47da475b90ce1a223abc7bf101e1a223a9cfb50e7b058425e8ef88e63057c7d581e1281e3ea2369c1611f69139e31384590a061292249c965125111c61fb80a703b910d6ab894092c290eee09c93fc8773154c95f93fc85ff0384156c50b26f90436385810c850b03ac109418b87de23f20bfc5b10315051e2988f34821b1c343878cf880970434025817f1bae0a140b2815f1ba2374c10c85610abe37ac6f78071028d0a160868de302ff0d7c36e8285078e012c738815d1c8e05fc715806b043215842af8ecd1da2051e0fd8146850b05fc035804b0d7a1b0c142816902c2388471e83bb043215842af83bd1cee39ec1038146850b05fc715804b1ce201ac10c815d009639c435e86c31c8e0edc2b0855f03f23b3476881478a2a051a134ce3f1d1a2564711417f8096059c0b18e70809704341b0835f00960e1c4d9817f009e056404286dd078e391c36f86bf0d7a1a74266895b1daa3b3431e92d882ff0d7c086804b070e26cc36e83c704161c5c38c82d51c5605fc0ee8e0d27561d5c92a869d233e24dc4ad8ed51d9625442668ecd04cf1164a08417f86be1b740258387078e38ac08689b305fe22b47428521141d012e0bf806f0416012c35f86bd0d861c6437083590cfe099c142869d04d205bc027813f055a5db47b1863d13020a4414a81bb00660edca8d93551c8e397c76a8ecd1d9e3b4408593ad0c423b4a134c69d00de1afc35e835904d2603c28e84cd028e18f40a88294850b082c142817284cf05fc105810d00961c5c36f87190dba1b841af83c707420e6c1dc8dd302da379453097c51bb210d437082d505ea29946ef81bb047e099c6ea4435821a37c434e8dd904161b7c35f86bd0e321b741ac867f13020c4431e886f086a148426489a908e2379a21ac7170d861c6436e86e11902178c8919534877305fc35f86bd0e3219fc21a869d092626041dc863c8927059c8cf8e2f1c6e1b7436f82ff115a388c29089a908e3180cbf195dd1b5110d60bf83bb86be1b741e383a10d7e1af438c867f04321a741dc863d28b626044568521141e28221dcd19b003e5db211ec51704790ab636f92dc847b5d1c31c8033096105fe08682d502fe377474e816702c2389472082190ea6158470397e51d4905fe0bf823d050b01b41af810d13660544453423d82fe05640b08e2b041605fc1af815904d205840868359047909a603687170bc6147c1028146847b082c38b871906820b545078e85250a0bcc0ee8e0d1d5e039c0d693ab00821d6c56e87570f3a485c88e864b055a536a108c1e30ac205220bfc937047a467c34e86bd042201ac0bf86c306c20d641af8a11028e033c1428269077a56d40ff89fb140a0ee410c80e71bed0ee650282191c7238bc71a8e1f064e1cf2134c6bd0d7e190c4ad826914990a1635e86bf0c861b0c0b3804f077202144ad8269939a2bca11ec211021a374c6f581e30ac205243bc880d0d3a24dca238df2842305fc08687170d7a1b0c38c86dd0dc20d641af82d504220f1c1de823d1ba6373c3a98dd114c201c435f86bd0d3a21bc9aa8df10c7e37ccbfb8def0c46157c2eb8d9e847b1af435f83610d3a1424266863f010a007c2554211821a1af4361836106be0b541dc89b31c1a391c3a98e2b009e5daa0bfc10d0d7a1b0c1af817f04220ee4bf289b284231b0c17f82f50122043435e86dd06b20d7c1e383bd0422)))) (q (q (ReplayFast.packedGroup 6 0x3eec7de846709c529363a3807c943f06d47d781df040a081c7d394d51f6d26ce3d58fb6818303040da8faf0c4a14041438fbf040a081c7d3897787163eda497c0ef01da3eac4c08ef885bb077c10181ff040e3e9ca0e892f1f7d093e18e8354849b01ec26284bf1f72468c7dd420983ee07d44d98fa6836b06d41048ef91422093a104c24d036a07dc7d580eb00c608147df82031f6e08240ef80db00ea1d3c93387c705ba0a3cbb882431f623eb49468b571f661414236c69d1f850b7650881b4849b06d406d80d5019e37dc01e803f1f5a3ee41218291051e1bec1d5815315b906d61048fa7049a3f0c50f82dd08da06d2444ca051f6d0b767d3820903be3be40da80eb12ee05248e2874d00fa131c7e0424d8412222450f94df0486092c7d8824d04123eac0fa81f91f520fac7db83cb0d3a3ec47d68fb306120b5c58441b59f5607e47db81fb1f7e07d47d4820901b606d4148828f111218741c38fc324661ddc41d9240836b3eac0fc8fb703ea3ea410480dd01b603540678df51bf20934121824b1f5a3ec41f583cb044a087c5418b41036a1e343c587130ff20b74584959f061125de2af8fbf12ee3f0250fc24f130237dc0b78397074630844c0816f1f4e093c1c38fab1f7615841088779101a29347df8501143d293612783970736082406d8201149a092ca3b4a4d84023ea47db8e311f61093e10480db051e5dc41268a351f623eec1278fa70ac2293410382011f6e3ea4718c3eb07962d12526c2092ee2036c147824d0192007451a8fbb049e3e9c042856113023eac7df85d72fd9093e7d8820303fa08147db8fa907d63efc1e5855b168908261278fa70da60822127c24f149a0822127c0db051e00740648209010a133406d828f04863eb41278fc1054e0b2a127c0db051e093c14a86f70c792936526828b1f8238c47d982a71f5a014413a85f1233e5dd2526c9811f56032406d944f05220a547d683871f820a9c7da8fb3077e0d945268fbb0ac208443bc880d143e1a742818fc284133f0477c81df01b637dc4bb82a905563efc7d68fb51f66541c1d0839b072e0e1c1d18fa71f6e08247d581f528963ea4a0e82f324663ec43b8877707961df43f792ef030a4bac7de85812d163f0a4bbc205040e07ec7d382091f55222606d82911f825d1c7dd828f070e18740ef84bb02a23e9c2b081490ef24714406874d094253ac0038fb900f6467c77c4839907220223b0c565094511b634183870192036c1479771052a090c7d88fad011a0c8c23689771c923be2236c38701b60a3c1218fad052a11b451a8fbb0ac2467c7dc95fd1f82180c5c04637801a3ec4252861d28c111b67e082099df203ac7db81df01b603540678df704123f0c733846d05523eb47da82432a0e516c72b83a3072e0e1c30e86311f761b4425f87611f7e08047d4941d246651743bc91c51f7220343a68add00ee14fc003849f09f65082236ce6704123f0c77c80eb1f6e077c06e80db00c637dc4448387241e3eb401e95f9051e5dc403a861d0c6e18e47d89267240e3eec5ab93b50a023ef42368fbe91133be407581df1cee3eb401e928f00ea3ea43a382010ede22247df4e7784123f0c77c80eb1f6e395c7dd84bf0ec201f47df8747040239b63b789b29ccf3be40758fb703be036c7d9831b085e0aac7308387262a4932730cef91f6e10bc18d80eb2a0e3eb4bcb82d505ae43e47d842099df203ac1048fa90402226a44ac8951cb75dc40468fb0880f03ac21782ab2532101a72bc0db0c72513a3b0c0eb03be12fc2b28501100e0ca418d8fc305971a747d942098596077c77c808b04123eec3108503097e1cdc3b082a904863eb2104c20b028205dc104808b0596037477c8df71cae00cc1218fad09620aa431d8895240e13fc2368fbc9caf042c16580db1df21d8427f8fbd1cae119c0ef80dd01b63be4a83838728ba3ee426491c88ec3042c04581df01b61d82165c0db1df202e41918329063a3ec47db8fb30496080c0ff8fa71f520b2c72bcfad007a0aa49478e53870e0a3a165d20f083e0b2a727d219108600148414e2580e200840709423062a0ce41978fb11f5e3ecc1208e2505061e8c3f893470cc657347de497783f2081c7d589771f7d39261258243067217e4015801d130202147248fbb094e132c7e093770c2e231c0b78a4d26ea28f2724c01d010a12cc1258fb11f860c8c145802f005618742818e490946393c71c8fa69c9f20248e289811f56078ca6e814501de50747d981ff1c9b14749624e49805e38e4721c5611f4d390618b8e3b82063eca71cc20302a938d618d83291f663f0c081850d258938cebb88fb09c630cb414880fb065a3f04010806f1f6a0efc9f3973a941f3ee422c8a0e9c57133481d919c9c4f3eb44639768895712cc26284ab08be3ee2712c0210c4a188c7dd92ed1f85388630e83331f620cb47d9833b1f86019418a92bb28a1387e3f886889c3b0f2c0c2428983de01941c58e1b24ae49943ce800f0511386e004800b2969386618a832d065e3ebc7db824107160a249139276869313fc1a44e1783c607947d383ad1f6d385670a80fd1df1385631c8fbb1f82038c01e84bf055201e43a781030f8e3ecc709c31705ae0d42708c5651c1f1c9c7df4e079f7a5dbc7dd4a538aca294a701c4b301c603f477c8dffaf4e3f026fdc3df2a69) (q (ReplayFast.packedGroup 6 0x25a231dc0c11c4a3f021c4c1011f550d961c48fbb0052008c060836501c200c4292933687130e247e1888d0052008c060836501c2038c31d8faf022e3ea431886270a0604047d581e10ea65d9a1c4c88d0052008c060836501c2038c1c48fb70c763ebc03381171f52022c3188105006200bc3938fbf03da138c7de84fd2886030c3b287bf0f02486c97783c905a63ec490b8387085610b48f083551f65223601483650c763ebc3e2c38d1f811cc62c084e886cb0e247db863b1f5e045c08c80cd0f8a1cc444689651f663ed49b68441239e0d92446c7c50e623ec427c80cd07123edc31d8faf022e3ea431880290a124be42858fbb1f863efc31381ed121d1f1631d8faf022e046c41c850b0a0e16ac3d68fa90a0e3ef42858fbf0b0614247e186411f5e14247dd862717191eb65bb89b28e630e247db87ad1f6a0e7439847ad8f5a144401792e505a51eb608b8fa9011618c427c863b1f5e019c06187810f5a3f0c92b9255020a00bc7de82d307924bbc7df85151f76189c22e8753093d1eb6082802f0a32144c7df8fbd1c2a4bba1c4c1171f520464082802f07f61eb43e28781071214642898e571f7d0e263e287810f5a20e408b8fa907f618ec7d7811b023200a40178df7071218743178fbb1f820e344468e0383d618c408280310796243c6fac18509f61ea62c0858589d23ef21c6c0c105420a8c7d98dd51df10e263e28781022e3ea40f583fb02320414018802f1cce0e247de888923723ec42c08e1c871300c43d68e671072045c7d4808b0c6207ac31d8faf00ce046408d8e030eca1ebc3e287ed0f020fec082802f1bea37dc4448fb10e4609041e593b905761b443d48185071a0e242f286750b09399e08b8fa9006204643e2878107f604140178fbf09c6395e7de92ef07962232701ce031f7e1404724c9e71f75380e4f38fbb0aba13ec7de47c58062046408d87ad0e9a045c7d481eb011618c431d8faf00ce20e406180290046030427c80e11c063efc3e28101256603f47d58fb324b63be2701cdf70a023eec081862f280e380c7d94839804600a406080e324dd1eb608b8fa90c763ebc011802901823f0c3d680e301c2142428585071f763efc7de85830ab620e2446c8891f6120e6a24883911191eb67e1863b1f5e1eb4718c6231f81381e28184ff1c0d1eb608b8fa903d60fec31d8faf00ce0464318802f11123ec412083cb0f5a0aec1608fb505aa198c0b08fbd1df238c4487829b277a3eb2718c03109f2138a3d6c08b0c6204143d692430f021d7c0c2850309fe16047dd8a11a3a63ef2444c2d328e60b3231dca11111118ce319863b0da138561e482d29bdb040c07e8fb31df212fcbd34889805e0a3a318ce31062a00bc1478e310c623f0c19488888c6314343184bbda75a3e9a318ce31062a008c014802f0182038431882d31f620c847db82911c2a37b2318c029062a008c7188031003600bc6fb9645177a0a443189714977b00c40148023003659141e48e31062a0414017811b0a7e047c7d384e91f523ef45de861d0c723eec71a8f9b1c1d38d6a3991d907d52ef614b842128ee2ef2718cfaf00460c7e1938fc30182143418f4df983e2079c7d38ddf99f23eaa5a0c50309fe3eec7de809710dd101e7d581e3070e03147d980c11f6a0e6c7db8e35080e3f02507c15f1f5525de14f8f2292b3145c0608331126e375242bc33124dd12860758076800f1e8c918880d0e8e127c003807a857b0c8c15e446d81fa142c1268fbb13023eac03580c11f82008425d80e108da3ecc07784a112b20cec19b8fb71f5e3ec421782090c4a1e643ce87c32ef512867d98fc101fa3eec7e1919f0ec63eb41538a0e88db01ac28580fd01823f0401080e11f764b141988faf1fce19041048b6885bb537424e424da67e03f481d421181820c5418e8dd51f65082614e82a11f5a46a47d941b5a4364472060c1b51f5e03241048ef913023eac7e080c1053a3ed47d6876302c213341268fa71f7620248e28210818303047d982091df226047d581b51f5e032442b84a10ef237e47d38b4104223eec2668ddf08d908460da8faf04220b744bb4b419f82082477c81b51f5e03243128b411f76007cbb54df9841226ce3698ef890af1e8c250c80d049a3f041048ef9036a3ebc064919f010a128400f8b408943082477c80c11f66203412691a910ae3f047dc88c709821972126cfc104123be40da8faf096613342678fbb1f721894a75855b0ac209347df40c19f82082477c89811f5606d47d781df05420c6407789b3096613342678fbb1f72189422c9767018214043d18fbf101a081472184a096831874312919d1f7526ce0da8faf1f820a841048ef90192467c04287631f72231c00f968516ce12dc8cd8fba849b08147d342099f8206d47d782a3136603ac7d581f703ea07e47d38fa91f6e0e2c10491b30eee4714002921b0e9a093430e97b693672d040da8faf0546077c4d98fbb0c4a12fcbb383251f6e0b7450fd22300f926ce4d98fbd011e2d040da8faf0546287c7df84c700fa1d1c933876f287e3edc10181ff1f4e3ea42af941d263926ce0da8faf05462d040ef91bb096613247dc803f024a3f0c4d98319059526ce0da8faf00ce077c91e808b1f5207f40ff89b2824b0a8c1938124984351541694b41836a3ebc15180dd0176287c7df850109fa) (ReplayFast.packedGroup 6 0x3efc7de8441262e3e6a322c11b1f4e06147d7814d1f76140c0f48631011601943b2883b0c4e1a2215bc14d056e3eea204c14d1f76140c0c28faf0c4e046c7d381e9011618c408283870e760d260a68fbb02363e9c08280230052030407180e10a16141c7df93ad1f7906160178185069224bc98c8fb2869306141a4802f0e96093a1a4c14d1f76046c7d38023005200bc06084f90a0614047e18fbf06765cd4959829701c203f42038ef8830b00bc0c282c1867228141474185830a3f0215bc503049f046c7d3808b03d20414318873a830b3edc0bb814d1f76046c7d38023005203040c2833b1072093c27c80e1020237b408180fd1f561d1c7d9876f24660e1c730424f823605340bb8185067620e47d381e90116019431887650fde0d249dc84091f620f24a9a4185ae3a0adc31e86cb024105363478ef90c8a1874160838702363e9c3188031004600a40c28faf07163edc7da814d016e07c40f181e91f7e3eac7d4851508865034a1c8fb11f66090414f828324621d1c32e414d830a3ebc014811b1f4e0b041c58fb70c62191430e824f0d1e3be439b80c1029a21bc7d9414d8c6224bc12786450c3a1a3c77c829f121e3ec408d8fa705820e2c7db8387029a1cf4045842d13411cf6497814d06aa002ca7487c28e6f0cbc19a8fb31f6224bc14f890e830b1a3c77c824f05820e1c08d8fa700ca00bc9409771051e3f047d98fb1067224bc1558fb703de0614a2883fd0f8e5dea127c24f1df21a3e018919a849f093c27c82c1070e00a401780c10d1e032c7e082ab05463ecc9628fae8d1f0a3c5bb8fae849f093c05d84f90062197231cc7271f6d093e27c8105017e046c7d387470ede051403982c11f82157c7df862f1f660aac127810102d9093e3a787c70e8e48c405d84f90c8a0b040118029018203843478faf0c720ce4abd8fc31f6e3ec412783fd03091a3e322861d0582046c7d3802301820e2c3cc8fb728463ec2317c11b1f4e008c01480c10c5d191601893048c5f4d540818fb7258a0e2c7d742c18a1200c48e484b3058247143a684cd1df219147d9892f1bfd12c62648fc125463ee2160c11b1f4e1a3c7db8737017e078c0f486451f563ea47d98981023a047c77c82c11f5e0a7c31880311bee12c430e862f050e3f0c70f87a285830ce4160473782363e9c08281428d1f046c7d3810503de050a322c11b1f4e04143228331065a0cbc1958fc31f5e3edc7d88fc10c46447490d877727311a16913911c8c8b00a4319c0c110dd0b0601480230182038408d8fa7005e37dc0f881e303d23efc7d58fa9276204743198290830b023408d8fa70c62041401780c103de06147d982c11f5e0cb42df873b16823f0c31c82908b7f0cb41a4c02f1ca50b0608d8fa703de0234032863107160d2427c85150a2e030c7df8fc30fda4baa0c2c11b1f4e07bc0328631006206147d7838b058213e428a851728a23efc3228fc2830b06147d4811f023a046c7d381ef00ca00bc6fb86330b7e037c27c85150a2e0a5ca288fbf1f860e1c322c7ef25d516fe6fb81851f52047408f86330e6d0d2608d8fa703de18c4018838b05830b043f5840885831e74988911c830b046c7d381ef020a0b040c285811422041408d8fa703de0b040c28631011a160434286451f5e0e2c2df8fbf00ca00c4258861d069244747e1879f0d1e1fb42018faa8d0b14542878fbf0b063ef2322c63102363e9c0f780650c8a514441d80310e7a3f0c39b861d23a63ef433186848f0349943a5c3870525191601884f90c8a1cf631c84b08c8b3f0c27f8a108583046c7d381ef011a0194318877f0f02499c16080c286cb4e9c7e042c189f200c47e0919b23923be425997a685771e0c3f787af0efe1e74120838b05760a041a392fe823700c41608fc3023639241b282c11f860cc47d9833b1f5e191419e8fb7125e18c47da81611df21cf40af807d0e963eaa322c29f1365046e1b282c11f860cec7d783371f6209041988fb3125e0cf47db80df022e3ea408d81190c6237dc30e862f1f763f041508e030f420a0a160c3650c8a3ecc195832d1f623ebc160879b0f5218743d687988f530b041b286451f660cb47d78067022e3ea4446808b0c62381c3af86d31f6a3be40758a0e8e6f00c425842c1822e3ea41b286451f660cbc7db832b1f620f2c1968faf0482223406f8631020a00c4921877d0582061433187a88c8b0d9406f811b023200c46fb86451f5e1cdc7dd863309611cde3228faf125e1b4c77c85030eba3ed408b8fa9111a022c318802f07420a4c30e873d0e6d1d761558fc08c8b2594497888d06ca045c7d4808b0c6219147df85050eba3be471889811f56019c49787650f8e243c7d8833511263eda4adc92f0c4e41ac3ad8fac824b04947e0465d80fa12cc8e44645925e18c4018801b005e191428184ff1c0e3eec7de861d266e524c5a684b31f723be47e093a71c4e1d3c3e3885506a24af432e464580ce24bc4468365022e3ea404586310eca1f1c90d86451f6e1d7477c898111263eaa3aec88d00ce045c7d4808b0c62495c1b280df00621d747dd875312b51d7625891c90c3a12cc3ae464581be032c19a8fb10482191431d8fba911b0d9406f80cb022e3ea43188023005202dc05f81ed03c207ac7df8fab1f6e4d444c0943906723f0c77c8fb31f5e0a7c31d8fbb097a))) (q (ReplayFast.packedGroup 6 0x2ec198832d06563f0c7d78fb10c460a8c3cc81b51f7612fc00341b59df203ac7d58cf91f4e24bc7d9832d1f5e0cbc7db838b05460cc47e1862306563ec43cc92310e8e1e7c8e280b70286000c03d84b3098a12a47dc41858182038c010892f1f66215c7e1886f01c23eec283814d08ba3ef20a6c4bf2821052e060806f2af63ec43a3880f0042038419d8fc309fe24ca08fc10310ad046e7d58ef90236047c165411b926e030408d83312565047e037811f1f5d046e7d58ef91f66046c27c80c101c2047c7d78727080e3be408d8e60823f437431c411b86760cf47d790dd1f6d0416018814d1f7606147d4810509f2140427d83b71f7d04160c28fa902363e9c3188105004600a4060811f1f7e11040a581b51f860aec28c80e102024ba47d590471f6506d608f8fbf029606147d48023036a4ba47d941b5829a3eec1a48faf0c4e047c7df814b056e110408d8fa70c62008c0148965049e078c9d78faa829711041a48faf029a3eec08d8fa70c6212940a585bf1f86189c1448fb7065e0cd47d98fb112ca1e643d1880d2892139c7de84e11f71052e06f844106923ebc08f8fbf029a3eec08d8fa7020a02dc4978fb30c5e0cc4195814b1f863ec43bb8627036916fe22083491f5e046c7d38631020a0cf419b8fb71f6207bc1c592d2894b11041a48faf023e3efc0c28fa902363e9c31881050b3e3ef404784a50b7e3f0c19e8fb703de4b022dfc4a5030a3ea408f8fbf0b3e3ef42c0844106923ebc0a68fbb02363e9c318862705124b2c7db8663066a3ec2252c0df0882047c7df811b1f4e041405b892f1f6618bc198832b02963f0c7d8877110221292220c14d1f76046c72143b7876e3ef21a4c34908820cb47d9892f02363e9c19c8fb703de3882252c1851f5205347dd85810b3e223c7de444182363e9c0a68fbb0ac20d241968fb3125e046c7d383391f6e07bc1998fb1011a18c4082802f0f0110262889818880714441dbc59f09d10d2608f8fbf056e05347dd811b1f4e008c01480c1275e142c7d580e103c603f477c8561023e3efc0c28fa9029a3eec08d8fa70c6204149228807011e12e47de8fb90b3e138215bc023005203040718772823f00bc15b8faf023e0ce472982b71f5e047c19c811b1f4e07c40a68fbb0aca06147d48631020a0d24932808d1bf63ec21a4c02f0691047e15b8faf005e100c08f892f1f660cb41a4c3490c3a0a4208fcfb7023e05347dd810502363e9c201862d0ef2203492382b71f5e07c42b281851f5204740328631005e49945ab800d1f621294199861d052e1be41db411f829a3eec082811b1f4e100c3168779101a491c15b8faf03e215940328631023e49945ab8636823f06147d4811f1bee24bc7d9832d2f4218741a44403856e3ebc2df8fb3125e0e1c08d8fa703e200bc1498e21051d0ade08d8fa708060e2c15b8fb68807100c7d9814d1f7610247e186270c8a046c7d381f10aca18c408283491c36499215bc2b71f56100c7d9814d1f7610247e186270c8a06147d4811b1f4e18c4082801b004600a406083871f6a1104a068fb1011a170c07180eb01c23be428e80848b8707c42b29244856f100c7d9814d1f7610247e186270c8a046c7d381f10aca06147d4863101820adc04680b51c363ec414483871f6e3ed422083df08550ade2018fb3029a3eec2048fc30c4e191408d8fa70182170c15b8349070e0e2c6f98fb68c8b05347dd811b1f4e0414195832f1f623edc1c586850c59170e2048fc308063ecc0a68fbb02363e9c08283c90b860cbc7db838b25d64bcc31645c393023be40a68fbb08123f0c313811b1f4e07c42b281851f5218c401192491f7a2ddc6ed88868813100c7d9811b1f4e07c40a68fbb0aca18c408283311072491415dc1851f5200c4017808d011e3ec415d8fbc8807046c7d381f1029a3eec2b28631020a24bc2048ef913023eac2e18fc3248a00bc0468fb108065ed22e1c92f02363e9c0f8814d1f76159431885858c4e25941274403830a3ea40a68fbb02363e9c08283c907be3edc1c5862d25e6100a204c92f02363e9c0f8814d1f7615940c28fa90c6200c4017829f049e189c7e182b7011a023c7d88fbd066e0aee28982d3033213a215bc11b1f4e18c40f8814d1f7615940829244849f4f0cbb284a4830b061415b8fc3004600a40608331049e040c070424f856e14347e14185856e3f0c286814d1f76046c7d382b71f863ecc12781851f5e0e2c7db87271f7e159449781e90c62022c03282bb0ece20f401885c30b02160c2c242bb82363e9c0c28faf049e0e2c7db82b71f8605347dd85011c1d093e7d982bb030a3ebc0a68fbb02363e9c01180290182093c7db840909f2248407081011df221b47d544099f66093c7db892f056e3f0c08d8fa703d2022c0a68fbb0c6204147089264849f0aec49781851f5e093c08d8fa7004600a406084f901c203f40808ef921ba3eaa15dc92f056e3f0c0c28faf02363e9c0f4814d1f7618c4082803101be0cf419b8fb71f620e2c1e582bb1bea093a15bc1851f5e046c7d381e9011605347dd86310c4e140c20486451f6624bc4ad82b71df20e2c39b8fb68c8b10240a68fbb030a3ebc313811b1f4e0cac7d885611c3110260a68fbb030a3ebc313811b1f4e041401180290182102432280e3125e0d240708fb30716142c2838fb71f6a) (q (ReplayFast.packedGroup 6 0xa1c2808fbf0ac218e414f838b2f6e1e7c91891c50e8e43b400189768423052c30e80671df2001c0a48faf1f4e0c6414f892f018225a42818585008e243c2b28fb11f7e142ca1183c48297001c0a48faf0632019c77c829f125e018c0a58fc30c4e140c1168e4e82973e9c00381491f5e0c640338ef9053e24bc0608fc10c4a12fc11694ef1132225c7de8fbf0236052c7d88b590f31052ebde80270ab9004e0f780128293052400380671df2052c3ae831506763f0c1998fb106723edc10884b3125e019c77c8241149a203c3434241862a0cec7e183331f620ce47db821100ce3be4497850309fe14147dd8fbd1f7e13247e08fb9274e1d1c3a787c711260d547d5842d0bbe4d840d2935b08123ea2108c0671df224bc259808d00c6198c7de97851f7200fc03c87470e9e1f1c4498fb51f56057c7d381ef1086140c104d5cd1f75052e0a483331f620cec7e18007125e019c77c8fc10556052c7d687c11c26198c3e18fbd24ce5e149d38fb88297001c0a48fc100ce3be4155831501be01bc49781050486052cb688fb9274e1d3c3e3835105aa482c271414b8486001c0338ef9055605241998fb106763f0c06f80d100de04147de866302964e9c7dc805f006a117c7dd84bf16d5052603780c124963ef410481491f75082603780c10a1208220a4c06f018205247df850b041324dc070414980de3f0400380671df2030401080e10a1a3f0c310831d1bf22262003cfb3000e3f02009c3870f2e3e9a003c0671df204140608021000e187410880131f5e0a24a2d81491f5a00f42848fbb0c4212fc7e180790a2614643a38fbd1f7e200ca5b8fb50aca29c45294013800e008406086230c4a3f0c7dd83310619001e0338ef9000e01bc7d782a311fe001c009807100de1904393902e8027019c77c806f1f5e0a8c03680131f6e0c940c240078042019c77c8105018237dc00382a305523ebc7d68fb5258a483c12183a3074213e41cb801315ba3ee428493a11f75001e1208fc30042019c77c80c104123ebc15b92c901c23ec4003879924621d1c03e8067098e3be2104c29d04823f0c01080671df2030496282bb1f7612fc283850b1f7a3efc22e814d101a1d44104920f1f5a00f403d420980ce3be422e814d101a1d4425f80210df6082403d42bb865a0084319429d8042030415d8faf05120cb4a2d8fad02920b0414e42cba40e0a42160c0671df212fc01e84f9020a03049da80791f7a1d1c28888031f7e128c3b08abb14a50aee1208fc30042019c77c80c1064e0adc96480e11f62001c3cc92310e8e0aec7dd8503050d0aee0338ef90956019c45342b7864e00840338ef90182037c27c8149050e0a764378fba850f12fc399414980ce3be40a4801284830084060811e8423019c77c82a305523ebca2d8fac8413019c77c81051bee000c01f803d1f723eb4907824315ba0e1c1d58bbc80cf03f47e0824100ce3f0c010806b0182082408f8fb284133ebc0338fc31f82008403580c124de3f0415082091f7618940338fc313023eac19b833d1f623edc10887988483019c7e18fc1004201ac060833b01fa49ba104c0fd00ce3f0c4ac8fb30a2e3f0401089811f5601ac06080e1062a0cec19b833d1f5e3ec47db82a10482082430e828304231e743e1889280cf3f04033861d0c423eec104c0fd1c55019e7e08067233e08447d782091f5a0a747f1420980ce3eec2818fc1233e3ee425b8459093e202c90d820904223ebc193828701fa008403580c10eb63ecc3698fa707163edc197851d01c10a1e07e8fc100d60304143911d05423ec47d9851d25910846108822d0412019c7dd85031f82467c7dc84b708b2127c40680fd00d200844c08fab018251847d88323056e385c3b3892f1c9a3eca15bd4611f623f04a7d94f31f660c247d682a705ae2c52108c0671f76140c7e0919f1f7212dc22c849f24aa01a4341802113023eac0358105018219041088051048600d42fb863d07621bec7d3920f2ee248440f18fb31f623edc4978b5684231a0c03386410412467c07e806b018257f4108851d2af5093618e925684233f048cf88c7041203f401080c11c9a28f2104cfc100ce3eec8cf8fb9096e03f43b188c708da3efc2ad8d4b2bfa3522033c5091f820084035810500ce08247d982a1054e3ebc7d68051048600d422f846b2ee908260338fc10042030407d92c51f5e133410440679f82008406080671f5e08447d980fb258908460338faf146a08441268fbe84233f04010821113023eac15b82c11f6d0ade28287571125019e7e08021042226047d5824d1f7e079c15b8fb705763ecc497806711250aee1268fbf1f820084108806b018203ec9648fb10f321e8c3f8868b0cc62d347de42b78a0a3f0401089811f56030417b8fb3065e3752126c4cd0499019e0338fc1004201ac08287c30f7e1e749e0828328ce3ef411d8fad08ce014401a42898182093e08192c4836b0a7c497926700f906167d381ef0f5505260758dde802700844978fb3018201cc003886f1f763e9c2b08fa7004224bc7d980c100e6001c4378fbb097e02ec05b80b902923efc959850b00de3ebc1c686250026376c24f41499f4e00844978fb3018201cc003886f1f7612fc05d80b7029206143b0806f0c4a3eba0a4c4bf101220348e2875102923cbc1c380031411001e77c892f1f66) (ReplayFast.packedGroup 6 0xce49af446ba8b211ac23a8b6688d711eca2c4441877e51a205dc57b104a209c4018793093a02fc05d8214881314042eb855b093a60242bd44078dee1cb21dbd3070e590ec64028749093a02ec03b43ab84060ce421543a38552180c03d94c508f90e8626193db24d212821cbc1090ed507660ec805503ad0e3643886af0c090e263339481079d03061f980c086cb04440ce4351822207d40ce4349a70e12b2199c67b18190c9e2e4817e863f19fc7e2430d955a181a17bc20707890ba636d9198858311ec95542bb8d5e463214ec6e70dca28646cb8a1b053a5cf46ca429d8dce0a7462f8f210ce2366215bcf1b07c50a763738b7c800b001480b8ffb05ae4042144c71d08990a1e1f6844e850b0804b46428386e65c22140c35f0899093633984dd27ca422a108d729279d06d603781b484130dac33882652fbe0ad4a8781ab070507be33d8742830b0ba494f837e829712142aa86cb298d052616a8262828721d4b034125844e4aa208dc65516fd041612b942e818319fcbe140678e1a1b64b3e400b867a50da004c0ef0499001e1fa8450800b00148a182db21fd001617082d921e9000e0ff97068003000c1c380091f5e00040038e411c65000e0048faf024a3e9c0338ef9000a000400380e3020a03040a48fb3062e0c6c0018fb11f6e3eec7e0824b097e5e9c0058e6d0e8d002e1ef943b281648242d884708013001c00080c7063d000e000831b1f6e0c5c7d8831d1f860c647d78a052309000600381010002000c7de80090411000e0928fa700ce13fc27e8002801304947d3800700ce140c280810100073f0c08d8fbe800300240008faf000628140338ef924220612002c101000d000e108800900023ebc00281251f4e001c07180671df2018c91e8003007a1cec7d6838702850016046808b1f6237ec7d440018016001c07181491f66052c21698110016001c07180671df201d410880010009052e0058009024a3e9c003814b03de0012108c007024a3e9c0f7c1e3071100160a48fb3001604947d3800701c603340338ef900c6210c92b923d115e1d1c3ce800500fa0a0c259849b0c3a12bc7dd414b824a3e9c00380e300ce3be4046808b017a3ec47d48f112449002e00380cd019603143e24009824a3e9c00380e300ce3be47db81ef0012052c7d74009824a3e9c0338ef9000e002c7d980ff1f5600249078fad112a019c77c920f030b3eb41548fc0801700240338ef900160a9414f82111f5a090c7d7400b800e038c0338ef9024a3e9c7db81ef001653547d7400b8012019c77c800b007a3eb40a1c243000e032c147400b824a3e9c7db81ef00ce3be4031800701c648f40048fb7024a3e9c00380cb011a00040058fb102863eb41228211030a1d1c91882412a0e3eba120c38b0501084600380cb00ce3be414f828f1f5d061600380e300ce01d477c4143801204947d38fb700ce3be415281431f5e0e2c46f41439cb600260928fa71f6e07bc00380e3018e019c77c8105070e06147d78211011a023c0048fb11f7a092c1208fb92da23eb40818fb30286488cbca4241800e38ec1088009024a3e9c0f78387024a3e9ca6780671df21d1c1b24211870e04947d381ef000e038c0338ef900c6210c92b878f248e04947d381ef000e038c0338ef900c60414060810102063eac7d99233085e4e947d48dcf050906d61218adc830b04947d38fb703de001c07180671df2052e5bb94d4824b0414060815515e604947dd8a6102923ecc18c80671df20a7c0928fbb020a03040aa8b55000e038c3a987328293040c0034125820a03040aa8b55070e001c07180cd00ce3be46fb810102063eac0ba8fb307420e741d283991f5e3edcb27829f0632079430e8996802712cc8dd4007830a052c7dd8071000e05247d7831900ce3be414f892f00c6030428481251f82008407083371f6202340099257121e499c30e93a723463ee2009c12502963eec038850901823f0401080e1067a3edc19b8fb100ce3be400381491f5e0a7c10881e5002612cc7d59217244223f2092c1b502963eec14381251f7a3f0c0a58fbb0a12030403881b504820844a118fb10cc605247d78185000e0c640338ef9053e1ec43cc4241824a3ef4047824102963eec0da82878c3a45da120c185000e05247d7831900ce3be414f892f00c6393a108cfb703e63efc1e29344836b3f0c0c2800702923ebc18c80671df212cc0da8fc110ce188c34441258292052c7dd80071f8608447db81851f5e019c77c892f048212cc092890123a509060a589fa8423052c7dd8509030a019c77c800702923ebc14f863a830b052c7dd8071000e05247d7831900ce3be414f892f018213e410881851f6e508c7d88241050e3f0c8d18fb9007e01d43a38fc12462188c3cc42878182052c7dd807104823f0c27f8fbd09f2001c0a48faf063224bc0338ef9053e08440c28fb728463ec430e8799237648c43a384b0848309047df800702923ebc18c892f00ce3be414f8211030a3edc0a58fbb00e22542120c00702923ebc18c892f00ce3be414f8211030a3edc0a58fbb00e2030428284fd1f863ef419e924a842304140608240829704140608211017e052c120cb5502a908460a48faf14c2019c77c8007053e0c6449782871f81052e00381491f5e0c640338ef9053e24bc7d3814b0c3a08447e18fc1097e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x388607c827b0ab1387e37095990a9a1ec270ec5f50486185270dc36b0f9649d443982570bca5baa68ccd1917fe15ac5f94e19a04a4fcc84e4179953248da050c1790141385e049954482f305e40d681a71f95385638c84549c271ef447e492d83a6098c90442dd85ae3fca006c92d001a0b72708c089011e3f6a707d0db203206a48614e07a1b2405c0d490b89c070fbc1f14df3848637ccb4e805104ea4c6413786810d4137fe2d98558930711ec4c14dfb8a8e10226fcc92f0aa933561e58cd488fb151c024847c9bef1b446fac53f0a7a00d26f9d19f0486014413a85f12ee937b62b5857516fd377e2a691b49bb71cb43a185e29473538c51c86189bab1c7433784212c1253443954dcf80ae09d269dd3890e5d33e624d8de8990b19dc9f54a1f943e051263bc6db02523c6215bc2b707d5319e04a8f80989b157c3d648cb83fe0f744654bd588222f4e1f683e2977b2ef4548864715192ef6325865516012ed62bb857517c92e36132891496ef04c40e94b59a2ca45648974b558e5652c43964b4183a607742d896d69667023418b925695e72cdc59f8575166528263408a092e1a25ea186c679068e097c1864ac98d921b3431f4ac3ab3a306433a8dca95670984787864b2ba118e6298817d0c71204e1fb8aed10262b8c2b3856915ee148456b481387ee2abc1f78ac306d61c3c38f88131566155c29b8af10db62bb4581867315912ace409871f15661542564cb4111152ace1fb853715e2048c55783ef15860dac38786db15da49e43e48b411605204e559852107ee2abc1f98a9108e62acc1f78ac306d61c3c36d8aed15922bc4298881305fa2c0c5a087c91e1e2bf429a8b010dd617ac579481387ee2c0c1fb83f307de2b0c5598ac915e2138456b8aaf152211cc1b5870f0db62bb433984dd16821f244098f0f06fe13d457e82570132120c29a8309095a2c04a30849b226e0a648a64b418a6247b484585bb205e55545804ac995922abc5ac87c916aa2d025accaaf16af575493c4b5587fa2af41fd8b438df2171c3964b41a4c214dc49481772ec12bce26e86730e72204c2784abb884e1a5a559cab307ee1c74469880a95670fdc5808ab307ee2abc1f78ac306d61c3c8df867316052ace1fb83ef15862abc576871f024657543758af706d61c3c57885310ada2b5c51d8afd0cee0ffa556c17d12b529c636b97f894c308040cf48c5ae622312529c4db23e6256a3a2c3fd0e8a256a526c6d51e39286e50d8c4b0cb22caa51ec6e50c9e1c02519ca33086528d61e3816e9437193cb184665911a199250cc1f9076d28460488308941328243094a0f84c2526a4cbc031003e04fa011c017004601ac4cb4a0987b209b430d4a05a9e60cfa4fdc17d2d5249e24c0c9810f2526ce8f7978293431bf41e34997827e05c24c0d2470f5925f68eb8a3892ef039499e4969ae6635f2347c1292ba61a3a4b2c70f07fa4a924adc3fd2f0525661b582610f4925463668377176921b68569089213e41944368f3888df1c7c38e846f0c310c96bbe855686430c941909114926f43042d149358d921b0c3678c208233046471c4933834216a2497c133027600d2490d64723d11ebe0f087ae8eb716bc3ad474382021d0a487c1e12d410e8601f83a084830c94120490187ea586a47ec6752df9237e15297c891af08d4bc4418f805e063a463c3f52ab1202e40583c4900f036c40348c1853e51021a4c6bf06910eae1d683aa915f176c46b48a781ca5e320eac35f03a9226606797e0912f156caed4895834e5222402c67f10090f4e2d783d286a306dc1a8488f81125dfa0d1c1fd0345223607b93ba910f108cb9748678cfe5b2a42bc2452e0920f636d9300907719fcb8047a58ce21e9241cc6772c911ac636c86b0831f006c0c7482d8b6a5bfa413c6752975204636d882c901f19e4a87480ba9325a52403c4192be520161f996cc8fe30fb455947ef8ba22f523f6c3752aa51fae32995b68f8b03cc9dd47c38daa1b6c63847c189920c1a3dfc0f31f050a162cf82848f63016c8fd47af81ce49423d6c1e92f391eae16c979e896f07fca114267896e099a3d4c6c729d90d2636286cd06911e8e09e81351a751e8619c829488db40bc23683c48f3f191c6b346d3a07e321463386d30ade31da3cec6b907a11e6e2d8897c8f3319fc2cd47978dda23023c1d78f0c811e0634695008eef173c9be477382ee16a2220c3f508811d9ea7e8935250d1d86878934d0aa51d760be8bb88eb74fe4bc283d28eaf179cb4947538dbe53023a5c3fb2bad1d0e286800a8e7b1cbc34e84508e771b5c32485e70cee470489e47378b66435a399c6e128011b4e2908c4d207e52cc642428187e60a0234ac63b22fa0f8a347c129035d1a2eaa6904110f91a26051918905e11a1e36b86d91a7917e62fc82d28d0b04641be466586260c241f797b48cbb0a5419c83e28c8b44541e591248c770ce414b463989ba2f4c33242c18bce0b02251c4a30e5918de903969c8c671ba4318c6d524fd18be2b38c068c5b09842e4c6db10ee1c4c42587d33026181a2e1c14f077916fe7908b428b0b16dc0ee81d307e25c3a273d1e1000d12c60f1821489571b341bb837512f6531a254c6f70b961a5439444a58c8e1b9492e44a3889e1134a58872a8343066c0d082010b45127e04c82d9113911c69c391c888db) (q (ReplayFast.packedGroup 6 0x2164371967b0cd60f3435d49c581b25ffc6b349bf89ba38624dec0d924f926ee038868701b234f46b2852f1ac619cc26e88a5232e16ec8178d610dca17ac9899572936b193c5b349b1802e1be49ef93550e5101c60388ce48dff17a426e852f08f65fe4452953b0dfe4c4a4d5c3fb07a1268637286309333313c4c7cc41131715ac621496d941a168a06cd03f01b1258e1f894a481b303643858953a8ae35aa4a6cd4308f635921a6caa104ca2b4206cd03f01b20d344a3c5c70eb5250600b85c7127a376c4784919992a310c56689a31a6d2416bfd8d4291e3171c39448eb88220f121a6c70b1ad61c2cadf8d5c81b31c2c3868d5481ab58a435e86c708221cbc1f695112b8616b450b85a2818f171c2f1407199b215ac66b406f8b8e5d8447783b880db5c2c0ee4017a07e005a035c36902463de2030c235089d005e00b890500c21484b4f406180c215bc47840238cee261200bc0172b5a008c00b898a8047005c524806d0b66008c370806f00d6251c475406d8ade0182013c67321c90096ae286d2802f148400b834d004a2504038806b123201b200bc0250a42018401180d901aa031c013801712a628b47f48227129a389c2a785af246a174c27491551481254e038806b143a389c48cc54f09a10096037806b002e00944a9891904ea240a48cc941090a2464b42406d8046036406a806d00d605b45378443294d254e4a086e1004601bc03589479232251a4a6d7492fe1251ebc980e89283250450985212a7e01824a0c5211439246600b802504de008c1f98017004a4ea4a6148ff8e1a18c247cd04f1e2e0a6c82548eda6c602ba475c02300da01ac11a817291cf0754471d2fd255123662d78a4e91ab23840d688e891430fc4a5148838b0206021ddc3fd2dea45fa093c1d7289a074a023c6771e41008e093949900460eec1e195a900da01ac441890511b223e447f954d0dca191c2f397cf10fa21ec46a87cb0cfe011c82e88e30e1e0dac93c8739024605b48d688f10b3614b44764883824e008c1dd83c311ce23ac45081271442239c450888312a5239e450949914492286093949900460eec1e188e714ba29cc32a88a091cf049c01183bb0786239c475c64f0c96299a473c04700c2008c1dd83c311ce15bc4b648e78776008c0238061024e0f0c441856f14cd220e1dd802320ba0f0c2f38261110619dc3034883909e212c3e988831e1e28f44da40478a42011a450c1272932008c1dd83c314ba258c53986e70e02417443e8a0f1355049e02388a1024d233e1fb830a824f011c01183bb0786049c4678905128223b2467c3bb00de01b44678919077a0fec473825711d5239e473802307760f0cad4806f00d603a453c83412b9523ae01183bb0786011c09388cf14265264539896d2b52005c012826f11d6179453c8a2d0e161bac296905d261a26d2475c6810776233c48c80230786011c09386df0da2184c239852b12da28b447588230fa649d482e89b491d7284c036806b11d5246601183bb078625b4023812714261b7c036806b002e00941b386cd128e28b412b826f0a5a0dfc34087d10c26208423988eb8a925d24091812902da204c8d348cf877601bc03688cf07f60ef41b386cd11d6251c12b837f0fa6221451e8918928f01bc03580e92dd25b9248cc047024e5264505856b144923ae02383bb00de01b446783fb077a0d9c093949912c625344a9864f0a5a565436948cf919e0eeca4c89630dca193c82e89b10da6237e3398630919f011c0939499077601bc03588cf11be049c290806120ba23ac51e887d0f9649d42b7899891d726c450589ab2d1229b2467c8e72932011c21887f710fe28f44a08a0a808f008c1dd83c3008e56b44758947119e011c13089e504ba2464340825711ce01bc036806b11be5ba4a6c86cd0d8a27ac1de864f0dca57ba467c0230776251c1e195ad008e23ac46789eb147a21f43e5927520ba263a467c0470df6525c4f295ab0caa56ea1ddc047119e0eec81f89f4930b1c34438412780e201ac09348418cea21024bad2230f59233e01183c70e062286290834c87772684011c023077625d494480d5018e01b40358e2702e604e411c47a98cee18c21ddc023235601c4037806d00d6284c71381730272082c4b691ad145a0eec4c287a907f626ec83f90710ab64d8445047a98246239c8d5957d13090eee09c88cf12da048c06a806f00da1ea482e83bb136a5d8493c91e51481008e2a180230aea0184036806b1379008e8d5854300da01ac5168173004608a4ba449bd937a05ca4bac52112e926f6114802292eb46ac4ba8fe900da01bc1d983fb2b5a1b54105804711ce10cc3fa95c513e125d6036806b02e6011c4ba820b00da01ac0b88123235656b437488e700de01ac4a383691ef255a4a9c969e937701c403785612eed262e4c585770ae227e24c5c9dd0ad62762313d1030c4e442a4a0c5751281239e4df89bb11ce15bc4a0c52100c1239e4e888e714ae1c1a473c8e71c6601844dd834d0e0627444a09499139228f41e3887d20ba1f2c4c5927924ea048c4e2814b0aea26f2719c5211375314e02e8c529c63095cad94e2b9c5638c46e486571ad138c6328864b1ac938ae5b68b9d0c922e8259dc6e50dd22cea713c06b1f2929d66b18fe517cd24d619a89348d631ac41c086b30d7229d2712c5b70ab1) (ReplayFast.packedGroup 6 0x1b543454b579dce1b5406c871310ca1f4c43e954d19c22d8c5ab8eebacb2311a5b1c6d51dce0364432887d2a9a33847538f2116d203643ce8b629d4f03647534ce181b233746708ee98fb22b12773c79915091aee77280d90daa219443e87130fa601c403787992a9a2a142df86bb024649e4753cc450f3a312a35dc07100de16cc3cc86e101b253342ac852b0d8e1b3c29d97290d760fec952919904160d042f185cd0a4e22349929239145a3a9a542caa11e422a12772cc490de63b94038882d13e13b9656889f119be0dac36a807101b2352403786e71aa21e742988d610d0e464a76fc7d91a951aee06c83c50e5a338435d8d529dab193c6b047858f0a1632767c2b52d353ae620b9501077e047c22944a38df20efc2514eb784c22db275ac84510b25a6a759c0d92f1618c23cfc0d90f3e18c2758c5312e8126ce2dd89b29d5f0dac7bc4ddb9bb61ca2037c5b30a6e01ba755c17d230d3a9e56e83089d4b5ed41874c2198420c3a6eac6f91ba9076e2db8a6f0aa614ec0ed4b55888a2d5274bc4171e6e343a629c5cd0e5901b62db8a6f0aa6156429d85390922314c02c806c9d2b1cb4b1c872a9d234824bcc4e8f88e63892745c1390b6e08a40ee96b11c49314e62984909cef356c2b78d4a9cdb552c238482d8b6e20b495f8139045238942f1805926e2049a733c5cd1c925c8c6494e6187da10447c78e6106c60d7c4e48c930e561cbc36485cf17a647540ce802f28613986228823119265aac3974e5b8b9e1cba724c3631c9119a61b1835b0446324c33480e09caf1a743974e4f88223e3c00389011c9e086c4988e5399261caa727c4111f1e001c480821b19261004726c50b0e5d39264e48c930cd1207e208881f2c51260e4c18ad68dff548c0ce837b2c5503562e380d480e340fc0388d3d1a86310433b86fe9c871b9c3184e4181ea02c2038d03f00e1387e06682fe802f005c70f4c67802e319a70bc0171c2d37de00b8df69beb005c6fa4ddb802e376a6fcc0171bf11ec600b87b096ab005c5aa492f802e24ba504c0171411254600b89508f47005c3d14743802e1d0a25bc017096d128e00b84a28957005c25544e7802e139a108c017042138ee00b924a95bb005c56e411f802e047a005c01700150bfe00b82fe9c67005cb5f43d9802e0f62713c0172eb5386600b916e9c27005cb9e4d5d802e5f026a2c0172fb534fe00b975c9a73005cbde4d37802e596a1abc01706ad343e00b972499af005cb964c99802e5cd2649c01727a92f7e00b9758844b005c1124bb9802e4de2566c01726ad2a8e00b96328bdb005c2f64a79802e4bd2539c0172d5929b600b90c494cf005cb534a5d802e591252bc0172c9525ee00b897a949f005c7e34a49802e4b22520c017286928b600b9422944b005ca164a21802e50e250ec01727e9232600b88c89427005c9df421d802e0872507c01727d9282e00b93d093f3005c9d749f5802e4d424f5c01726a9279600b92e893bb005c95949c9802e4782070c01701c1146e00b851a806b005c01a49bf802e46024c5c0d9178a26fa482cc991bfa356a45ec64710162b4a038c0711901208e33f880a903f59cc39546f38ce6358a038d03f00e11a1e2f58d6280e31bcc3438c4f120a01c46a7481d9ad249c4650407180e225342968549103a208c8f687d309b63284aec85bb0b8e35ac8458d568d0f1bcc4ee868701b219dc432887110fa478c40f8983117a262a4c1c56b15991bce4ee807107e2519411489c913ca2a8c34380d90de6048c9d180991305279600b807107e251944c589e50d861af45258a01042127969b1856b28ae30145f046f38d0e03644a686f29393005c2da85c712621fbc2f649998b8e57624a0c2572b7501c681f8070879b171cbb094c90b4d01c61e680711a7a19dc6a18c8101b2171c2d6902f1a7e2f1464986f9128101c6640801700e20f342e3893d0b5a149c28f972522de1cbc36386932ec2168c92485e29233005c1fa85b1127a2794390869f0a4e147cb928ff880e332044ee867713920f344ee80710d0e03644cc887111160dac8f1926110b227ac4fa86f9123127d62d685c711e21cb434183fb213a42f41e8491981b23f3448c856b15ad27264e48c8093e335642b78d48939301c41e686870b8e24f481789dd13ca4d8c4f89169139127c600b86f90e5a10a42f649e5802e24f42e386c10d7a0c9c2f649c993ca036444592611392344c2b58d0e939327ac15a917f139232824f5cd6b0ad635324f2c0d917da2fa45e28bba93bb271c6b249db856a0e224ecd3950b4d2746341909c939315ac64a4071a07e01c24e2c2610bce0da46a39574937f202c6ad49bd882e11022dfc5bf18551e76445926102fa40bc1e285bb07f61e745dc49bbad0e1d724a9c2d32f6a0cd439548319016354a30fc61f29b51e7e3738d488dff3c845af46bb8b761d7230fce13109d0f3681f83cc8b0f19543238b68879b0f3469c8d451aad0f360388687137619dc1e68d4113b6350c26e85e9144e0ad45ef89bd0cfe202c69f43cd8d0e0f3481785bb0a5e19dc06c895309ba1bfc2c389f71062202c42f867f09b22fb21e6c6870a5e036435d879f1ad635a42f484dd0cee289c15c88a5079a187c8c9479f8cee036437f879e8d7714bc23d867701b2271426e85e9256a40944df85bb108a212c341872923da))) (q (ReplayFast.packedGroup 6 0x81c1d3c42701c10a3638e86a0849f107420f80e0826f2c7c32a8c3c80ff1a3403f8ac9074e0f1203fca93150a40bc28586fb159e0a2c14686e10042093c238863d0d9617dc49785571bfa0f14214839b075a138c2e980e12efa1244499807f026d1e8e2db86cb0f46154a127c0210b7e584c1274a93950a2a4c34686fb0c7a4cdc29c845f27fd2a4e2d986cb0bee2a4c24893fe959f190431f85152e892b361858dcf061d2a165428acb0caa1a2a565cb610ad62d7a55fc51f01c104de112813702d52aee025922895274a442a94a858cb2194c2bb8b7494eb1ec42ab4a678af2194ca8c49f18a1211c24f4c20701c1274655d8946938f406c28c950093770dcc20595832a6d26d6119800a8d1319ec344428788160a1a4c1c47f125d251e477851a9143108445044a3882e128a48dc56f170122f63858d06882b105407048b786d2583a2a2c2570a8920de5668d369063048c26d86d28f3f14bca4e92788ee719dc38946f38b66178a345c9c71a7916fe38d86a08b1708bc00344d982523de21eac98315950d362089629103e46c410092a90fe10d2e1b98205040238d41de4325ab020ef2036d03f00d901c62e983b680db01c4370834d00da35941a58411078a0f5419282630fe235ac62783e119422db47158f3287c310441f686f920360f84a8043d580da0d340388d65018213646ab8ca1189e35ac1b484dd1d6e0dfc3e7885f13a25d421a5c6bb00db0d3403886e100da0fb420883d5064a262c1a586f920365404a9b83e187c241ea1a5c34d00da1e7c20883c507aa162c06c86d510e221fcaa688bd0695162e1a6806d07aa0fb43cf84111f1e1b5406c8be710e2478c62484a32cbe326a192c4111f1e0fb437085b30e4203543f8858b1c923fe48c1819d06ca0c922c5c41107da1734bea872f272211421eac071069a01b420892a92faa0fb433f87330f3239821a5c6d501b249f464e406d869619dc1a586d5069a01c406c806d07aa540426c91910de6162c445887710e249843dc91e30b7e1a2c3b9914913e11dce62282091aa91a2e48d89f117c516fe4c989f119b5162e1a688b713e22b3a1eac06d06961b541a6807101b216fc345888b24c220c41b7858b2b1e311429b85af0da617a415a8a2707aa134c3b9458b97c616bc2c5483181b2325c60f8bbb0a6e16bc5fb468b81b2336c6438c2b0a6e16bc65e45bf916201c4060867f19b61a2c418458b81b22ea45f18537197901b61a586d5069a03642df806d082e406ca8083c50b761a0c26c9191106e05f443b875d10961ad435c858b29061b4c6b382651af1162e35a858b17d520de1a684d92a021a0c06c86f3152620dc56a46f3aa021a4c348841700e21b842db83f52722001c10d8a1314ce09c4010800512351366a808693082e406c4b989f9255101b62df834b0daa0364379806d02fa136444592612f060fec1e28bc5117b0364625958f17d1136606c8c1f171a2eea036c5bf0de60d2c06c84d900da2a4cac78aa080db01c41a683f5027201b226cc6d501b22eec4458c9f10b21362379c34d116216fc1a586d500e21b8406c867f0f3222f40be89470dd226d4834835f07e619fc37949b581b2161c318494786be0fcc33f86d501b2307c44593eb24c20abc4a38928917b036455888bd0c651bce37b902f078a26ec20c852b115e30822dfc5bf06951a1e2e3873686971bcc1a545c18dc217021a5ccdf13d21b541a6807101b231243438d5906962b4444591ed136a354429b89f10b5e32f464d49f18df2406c1df87770ba2272471349b5938635221a5c6d5136a2f9c1b5807101b216dc6b182b527d629d40bb83fb078a358437295730bd6134c26e9193069635424dac36b00e20364060867f07e60d7c3cc8d5115a205f444593eb24c20abc1e8894783aa0c3c1fd930f01e61142343ccdf13d21b541a680710dc216cc6a486e7128e2b4483482350e6e16ec2e685cb0b8e3ae46a885271416326c2988e970d2e418c3438d60928f20b4038481d89ba14c40be95a70b190d363cf89b5069a359436b8d1300e20364627881d1316357c56b820f0e261f4c4a38bed2bd23284aec89ef8b7620fa4a3cc4f103a1b5c06c888b23da19fc1f797c31aae357c6a785bd211635aa40ec6d713ee03642d9894713c6353c6ab8905024614c437c86f71039278e2d994cd0d8e24124dac34d0d77359433b8c4f19ca1b5c06c87130fa63c3c5b6434d869a1aea4c5c79904c524164778abe869b0d343cfc6770de50d361a6879f136a1b54038898b13c62d4c4f78f210daa03644828ac507f60f145b4490581b22f94ac7890493c701c44c582631509262e36a80d90cfe1e6438988650ff621f4aa68a85131615bc76f91f89317278c4c5890493df03646238ee9189526d64f8879f869a01c43cf89b516a616cc47789ef0dee0f1450084210422008475949ef8b6623bc37095e101b22fa44f78bf70d8e2afa5a9c0d90c8e26824dac0d918861b9ca2986308f3f01c41a685b313d21e7c47789b51ac21bdc55fca01042123be2e688ee8f3b0fc4745434d869a1aee6888677186e3c845a9434d9dca19dc77286bb069a16fc06c8eeb122a09945f2856f17c10d3635d8ee500e21b5406c882d00de0d34432887d2a9a16fc753891504ca2f8c3ce8be8869b03645508a93157e0d3448a46bb9dca01c435d8b568d17) (q (ReplayFast.packedGroup 6 0x14840108e130235129e01083c50703106c20c8ad484130fb441b41ef894e174a09bc0211c2645a409b81ef0daa08241c086551762305c5eb95c506d21f5c3fa887d0fb21f6a1c0c1ef0dd229fc5898b05162e49ac1b4870b1f9a22fc8df4209826e07bc32686d5070219545d8820910e2478caf3852123ea2a621c0c13703de1ba436a8a7f162623ac5828b1710e2222c1b485e923c60e047e68739117f048c5858a6f17fa2c3a0f7c07f1786195458341378dfa01fc0f783c704e21b549d98a8d150a2ae436981370e160d1c3ec88be9573581c12e87d31d0e1c4a542c07f03de1bf41e3864d27662a3455c8b2917361c2c2908a84957301fc0f786fd078e19349d98a8d04e22ae42908a1a9573563c1328e86951b09c403f8b310caa5ebc5468ab896632a0458d8b3904ca2a360518ff283df19340f786d5151a1954104887123c6581c290956318e52c7e62b856b18c52a363268521143623ac542d58f1237246c5c94a1b964e15bc59148eb8e1e1c2c4758b4e84131c3c38588eb1a0d07be50d870b0daa1c4c3f287bd10e221248f1807f151a2a1410486552f5e309c55c81ef06fe0e1493a82af0d720d9c0918c8b14de0fb465f83e9159705dc45242098e162a0458d8b3904ca17a410481ef06fe182c1c28b2f055e0d9c239812307da0fa41f1855527f22c7a546c70b00fe2a3432a97af184e31dc55c4a8d9636301459c4a8580fe578c6544a1b80fe333432a8b3c8cb3584c64c46538dce1ba465b464d8ca6286c32680d91596194c6b08b31151a19cc54285b30cb12a363298b6b0c9e359a542d6dd0ade352c3278b608cb31b544388cbd23c61b2caf382572dd51936565864d13061962326cacb0042193433f86590b662a146b046598ca62e52326c6530982193432c8b9f0e162a326bcc35f1c9d35c61b486731f9924de2d689369acb314c1854d618ca6161a61ed3f100d924de36289369597194c5654b3180fe2cc43278c9c8ca730f43294d3d81e60c3a55bcab72d21194e329806c9a232e345374c49856a05f4aab4beb8cf619cc5f548cb8b8e232c3964c4387da1bdc20887f101aa58a439586ff84021bfa542d70d2e32344469e465394ea0084709865294cf4ef40ce4653950a194c4c18a668ca7194c26086590daa2c4c5cd8a8b0e163962542ca85187b00847094b1f83fe460a0c5c3ef0cfe062c185830f0d864d8c9874aa38ae215dc6b84a758042208a2e1c44d089e087c4e4412781b658b203fcd7900fe19f464d80211af226c403f867d2e32384c55186f90dbe049cb86826d0f32337c4df892f14e630f4368814f0c1e170c09088d9085210840cf49b19ac61be45f38210824f01fc37c8d79154619f49de961f14ea26c434897191ac6008470986df163e105c21484212dae3594624848b0c1e005c368854b27e2049c1fc4b1f8df237e439681510ba529d62d783ad0c1e29d2551cd790df201fc0108d61091612142418b1f14e619f4b7589b118861b2c2fa90c12d3a053c09983bd024210a4210872707a62a8c0cf4e618e1e1c2c5e749378d96171c49b88f09c671b9c3728c649c4f279c9a487289c3f03d49ae43b58df20efc1da4dfd86ae08dc1f984509b9f1b9c6284d7980fe00846e78d7916c61be401084ab1ac6384c3968df9040a2b526fcd44f077926c601089b10d4137b61f984a29b9f01fc37c80211c265bac33e85f519be5a146bc897b16c6170a6c0cd630df2149420b901b01c208141de45c38d9a170a6bcc07f0042384c5654d658042387c9294be5add617d436686f9082e0efc5f24d63884e1a4c9ef4d618042185c30d86cb0be617d438d892f0aad35662da91dc9aa357dc9ce4d49a33e05d2680c0330062007c90586811a0117de6f685f6963f17c437d80212bfa122c2419611163d10ee21d87209a7b26fc49794cc9a23006c2458c4314eb5c6436f80210c261b2c3628a748ccb5c34332861a959759a46888acb0ad65bea546c6d50cb2193458a8e591519344632c864d0ae22e0a680c02112f60f643094ce1890a457266fc2912d3a557a64dc4851891325e66f8c970ade326a66fc5750ad6367c3278b7e993f19cc6bd4c9b9b02193c5b94c979ae6193c5b74c87acd615d4b3f4adbab822b6a5b0cb610ade2d925cac5791729314e987830e98935c6401086130d9617d46fc4c438042186c30a848b07b130de3668c36987b1b7c01083d915ba531a5f2c3b505225a741ad8be4986f587c30a4c218bea24ba5cac6590c9a2e525f3c6f90852314a4c1c5b30dc204e4114882d1c4a0fc4af096b103b91fae537898327f111fe23f8aa28c8f16b4390407f8c8e01fc29085868c8f01fc32387eb00fe15bc5f3464780fe191a139c033003e09ca60fc01b015d22f638788bc97d3191c5f3856f0fd5191ead0856f0c8d1fae3f58b9297cf2e043278da496cf1a4c56a465ba0da14445c646478dfa191c32d47eb8c9e36fa2c3c7eb0b0e1fac76a8b6697cb0a243504be182de05cc02795a4978b3d4cbcc4b8d8a6e16bc5bac933022216a25b4c71f12652d8e214842715a90eb637085370da101fe03f83c5205e008428e852507592d7e0be88a496af19cc6804b53803e138a58fc6e1137e38ca56ac51d15a314940704a938b461c5c368411b823617dc32a8c8e8bef2dbc2b78b72883b19fc350411babba15ac2ba811a875b) (ReplayFast.packedGroup 6 0x1b4c374811b0e020da47bc812310fa1f2caf382570c0a19ec3378c110aea2fe46a488738af22faa302cd87004617fc36986e902361c041b48f79024621f43e582630c661814b0388731166361c01185ff0da61ba408d870110fa1f2c1b48f79024618cc3029607151d22ce4d18b7890e71ba46c3811b0e0221f43e586d3004617fc1b48f79024618cc30296070e1a2e3c6c386d306d2046c37495d51ef1181660896990aea2fe42d78a3b2b7d17fe37488b302361c0443e87cb10fe008c6c386d50da60da4bf78f7902462ab456385ff15f6268c6c48a6f15c236da2ffc36902361ba47bc81230e0221f43e586d52f9e2a744d18bf90b6629bca6685592d3214ac23988730bfe1812563cac706d2046c3748f7902461c0443e87cb10fe08a4a578c1702361b54be78c0b15c345a44c24ac78dd2046c380887d0f961f7443d87d5110a1fec1dd4aad9b0e008c36988b322d22ab41318d20955b45a408d97ef0dd21c0444287fb10fa1f743e58bcf0236398431948b39b0e22cc697438d8e0221f443f8847071922ce6c3802317b6046cbe786d2818f16b406344db8e1e18ca011c6e902361c0443e87cb1ac2361c37e86d32fde095c01184db155a268cb818535078e2de414988b31b192ab66c38d610046136c08d86d32fde095c37e97030a6a2a3c1e3829311662bfa26dc6e902361c0443e87cb0da6136c423887f155a268c69b4aad82362bec57085470cee0e32011caf50dd22b1c08d870110fa1f2c6c386d309b6048cbf783691ac21bf437085b314de53342ac852b08e62cf4374811b0e0221f43ee884710fe1b540118aef0e2221ccaf085ff1a0e2ab46db4aef82363494302402395f6008c5774af5958e046c6c386d32fde095c374870110fa1f2c37e8af91d662bd44d18d8325065c0c29a8341078e2de4149914a9d6f22b41894af59b0e35847598af50aea2b82759caf90d021ba408d870110fa1f2c6c386d309b6048cbf782571a923a9e37e95bf2b5d35262428d2b8c321b2c2aa4d25871a5a5a57ccd871ac2348433b8af91b813486374811b0e0221f43e586d31a422b644d18ea69a431ba408d870110fa1f2c36984db024629bc374811b0e0218cc43f86d5130a346e6cc856f1b652b1e6908d250d0235846c38ac70dd2046c37e86d306d23de409181291a360f1c7b78d488d6b1ad42a44d259b0e34bc6c386771ac22b1c37486d306d2046c7bc8631024604a46928a6f1a3534866c38d211b0e15bc6954d619d6620c6374811b0e0221f46c387cb10621bf46b04eb39d66361cac44eb39b0e1e64753d54f1b053a5e04a809106213a2e33f8fd49d0f1b7ca9044d986d21362733cf6311925f440704e598d925ed41d4872a98a31c7c38e910e931f263c2bb857118a138ae37e8b3c9c4315e42b88d9e967b3dac1e38d4895472cf4628856f18a91a2e551868a9197232c36844f589ba13d26a4c5b30ab238ac7108d489c5753340ba81710a7608840aa4e118e0237e643e86d52b89377e2d795e09b0f046c3398bb49acf0fc44164d618b6a08a451a940f03ae074c2f18205289a006c0aa4d478a6e470c8364bb58dd21d0638586308777579c08d83bb0e82581c5da43bb962e0eec5a74c179736581c60b4d379b122de4666c2612bcd1d0637495e70e820a64b304135827a04d41ec4ccb8b6e4fc25cac29f17292f3eaf48bce977f0b1ca42441f996a5f3c5df41938052064a1a5c41f069509f636d827c997b104474b45878b0e38aa3d5c0e50f550aee35382ba91971b2446547eba2921faa231c4631bbd0b7e16f8e12831f00c40c74935811638421d4c3db126904661d4811899571b6c93e42e78db60b9a3aec70f0eb92f7e38593d6871b1b5c1c643a39f1e2f7a01ec03d0745221e06d888690cf0fcc43342bb8e220aea24fc341093d32a60778d8687735c3c1dc4bf38db6351a48ac70f12292b6e56d96ae979f0eec6834bb587fa2f3a56dd6b3176a15e45f94ad995b615d456c4c9b8cfe1cca5c6d16d22e612e47d1465b971a138c06e93fd0cb5232e36788cb2ec1325e36884650a9a5cda647c11b0c6131de817841913f1289621284231449286650c872c8c0b1b54438863110921aa437386e90c0a32d2629c22f0b6a5c4c0889798980b04e48cf88d697fb00c42714be982e6193471c4b358dd22cd25ebc411080d2c3e5eb8b0f194d2f5e2ba856f19452cf62ba95ea951b1b9c3748cb48c9b05d40878172823719342908b3d151a046c33f8c9b17d12e7e2429684880b10bc2024b95863252e2564c6cf0d924cb45644b619076074436586cd0d8a048410282030e592cf653a811a96631ba43728cca965315d4aa74b0f8ad632ca55cc6731b812a661f9867f18a60752546c64d0a42046c33f80211016325a0c9c3ef0062006c69b8a57058a064c0704a85a5ca169a45fc67f0042232464986a08d375bdc2e9431f8192106c10d831f000e080434d411b8c9a22fc2908a8502362fa2542c67d19351a6e34d872e917f193429088be832b14fc2e881950b5525ee6f4862511d740acbdc8f3d210d22fe08d8c96906f1c3c3858b4e8fb7577464747a38e4e399a329c6e50ca51ce64bd94c6894f5734bc284d088db33142ba8caa826f14bc755411b8c9a01fc0108137023616dc37b846d04c628044a3446d894e1a3437b802108da1e8c31f411b8c9a)))) (q (q (ReplayFast.packedGroup 6 0x23d440287c5131d23d603583910a6a599408d8bab0cf62c8a3e2c52527765a121c8c56b0aee01ac1c88c950a422c3a1c8c391004601ac29a970305261f1429a811b0dfa15d4a438aa7164e31d4292968504fe4eec402900901462eba3e2c3910f8921ee28f829a8f8b15dc2b58c0e87ab4c0c074439187220f5226cc5d119250f56035802302361bf42ba856b190214d4b7585252d0a14742f286c52776201465e872b0d062dfc5ff862b1b3d0e4603586fd0aee0e4429083d48723046c37484d8849b04a45264141825252744d1406b973e23d4340802307e6093408d8b17100a0d7c45687c508a20fec8bc86e906d21c0443d87d507220504035816c8f8b1f140568d2a962f093458b8c250ade308a58bc11b0dd228f63808df90da523d658b824d0046046c36f867d0a6a23d42bc8a3d17d62d3a51ecb25189619ec51e48f58a6a008c33e8b17049a046c36f8b8f0e0221f443f88f52cd62d3a47ac6d5164a19ec47a473f9fee43a439f8f56969f2d3c5d486a70dca32725d4c70110fa1f2cb0a86b30c6128f637286d5147a18c443e887f01b215e447a4b8f8dca1ba466248f5a082261461788f518d52d3e5a7857901b218cc5dd4b4f97821ba4a70863302461c345378c08964b2ea42bc8bae962f046c29a8b3b164a2c5c318870d0d661c2c7bc812314de2e3a58bc11b0a6a2cec380887d0daa2d3c3398b16969f1c44b794b259e462c8e318870b0da509365cf85b30046093447bc3f30ea5185e72485cd1cad093629a85b30a4e093413d808502761562126c0230cfa1b7c2d9903d0136235c09d813307b2185c23987370a16165c0918d11276616ec08d865316462c94757824d19e62f245608ced04ba23da126c57119c6093466d4b258cfa1b7c2d98023207a1cdc2dd850b0b2e344446b8123013604ec09983d90c2e11cc3698b25169e2eb45528b4727892d3e2b8824d18892d1e62f817d15492c96615857118592c8e5918eaf169e2d141268b4696471b4c591824d16492bd61118af49e7b0fec99d4c9d8c6633142bc8c9c9897312c2bc8c74988f311c2bc96589e7317340704c618e3e0c4a623cc610ae2311a79bc20101c13cb612e97ee9e4719ec5824f1f82ea05c40fb81549e3b09ec07c816e9e371a9ca854325864a51ca78ccbeb0aee59fa589c67716253c5e2d685a4962719ec5894f15814e565a0a9c6f902a53c4e6d48db92116372a788c541240d3c3e04a8f0e9bef0f646fb4f0f804202447874eeb856a3baa12ac2550da13c3e00280e92e2d095612a89be83df1a340f743a788520e9a0a9c42902a60ef2781d2b12f753bfe8e685d301a60bfa726c50d1c993be654880a316313bde4e493911cb50a6687d8f6705323dfa779cdb909ba372a75aceb529b53bc66818ceb0ace33d2777c36f2fb91f5e15a8fe511562f7a31ec67f1ccd07be37b902d0e5618f410381ee81af21943eb80d69ddb19ccbaa4eeb82fa463a774d45512a51a5e20c869688db11b43184ee78cfe032c1ac83351ac93b965fd8c070ace304a59ac6e716692e662f485eb17313b7e5bc856b17093b56acd8d8a8e8b083c3a246ed8dda32ec3758cd08ddb1bb43778dac9d6705542e885aa9cc3028c6034e2bab0e360a6dbcdaf1b8e159c6c84da59b862bf41078d309b27159c6574d8d8bee2e5c6c3cb870ace2dea6b0c1030a511ce61ec873895ef2bdc571856715d9352620d819a96eb2dd4271855d01ba4ff42d24629893618a24a6c4751299305e36b92b888df1c74237861901260f6231dcc171b95107e6d68d8f0ace371214bc2970c76107a5fecbfd2ea50f4e39183d29a6f1c3c3858d0c84f3464413c872a833f067c0ff8d2f84021cb2692c5d102fd348637386e51b4934563548bda88db1b94374846c864f0c9c0704cc78ad22b8a65cd64d2ab5305e68482b5183118a62f386292806181a608cd15061511d623b84751b15302e49d82b513712fe6a8d85aa97b71b5cadc4bcf8e1a1c3c67d48a39146525251dc0a3294102860508efc8cdb3cfc3368a3a96e3194454848d591aa176225ccde91dfa12e47eb800116e206a4819412f820e04bcb674b71a08612e48224b5b9e260a6478a473d8cfa17d430c429b9a1e1cf2050c0a1053623aa59ec5b323952bee2c18d9295f32be4311862522b52be6894862122612bd611b8c9280eb0c6403a4aefa1c6400416d911495c3106417f407581da0a7c1aa92a700e92b1ea2b8daf1b2215a46b54aad85e62dc254ec0eb042d28ee79f8f9892f342447c648b389ba2e42418d15b226218948b245138b621d4a09ec48b027a23621e6cbe70df216b44cc85c711e2276428984e3079a00c40cd46058df223c21ddc5371a8e11842d440238776008cb9f86048ff71c3c43846058776008c65c856f198d0eee1dd811b0e1619cc2ffc631113e194a20fc33b0e550eee20f80230e1619cc36a887110fe046c1dd441f804619cc08d86d50e1621c443f87010dce194c4bc882287771c04373841f2ca1008e6c386d302365fbc011825d0dd20da47bc860507762a3c0948b788777361c369836902361ba47bc8123077638ac2ff40239b0e1b4c1b4811b0dd2008c7bc81230c0a0eec2ff86fd153a04a459e8bf88c0b20c41ddc6051b0e008c36986e902361c0443e87cb110a1fec43d87d50fba0eec5ed960716b518166c380230bfe) (q (ReplayFast.packedGroup 6 0x11c589868689b701ac037843d0d5a20ec5898b1d09b62c6a41dc43d00d601bc356867705130a24413c25f05750a265d286e905111ab68b486ad102b3c84be78b110ade2c32356ca1b08221b4c1e28653102a2ebc2b78bac8d0f5f3c58484db160d10f6473809b0d0e106443988e70d5a10f449f806f1076209c76f493f86d20dac597483b961a15ac58546878d5a10f4473809b00de185c49f869304ca2c342b58873161510f6473809b087a10644398686887b1ab4473843d16091ab6037806b10761ab437497af2e7e1e94b28483b91ce01bc51e8261013624fc20c88e7013601bc035883a927f01ac30b86931077148441d88738e6e1734505483b80da123423b910c8c2f1cbc2e585cd13920a34439443d81361a1c9d9843d2322185c002443d8e5e10f42e585cd0e3a272443946878a42263a144c63105761c3c12f8ba680df01ac03782890c721e0448d91690d0e22f436a86310e261ab437287d32c2a3052343cb230dca31ea31cc3ed1e76128a144c06b00de0a2431c8b131696136c59c463980d618e434386e917865ebc645867b12291a1e035863922d218c45d4883a8c732ec46138c310cf6136a144c411078a45a43f8863905121f6a31ccb312d2e18c2144c6e108223e3c1f681970b5e5f0c77b828908a2059453743ad8a621d72037c06b22d2239c037950120360f343c086830b761a1c49f83ad17362a2c5c08b8b173218e21d6ca7304ba0eb249fcd071a0a33c467b881d8bd6051a343cbb115521b4c6188eeb18d901be03588e70d0e01bc49f8b8080df20744f98a732d6e1f24930806f127e2b9c6d38cb51b2a05f47774a73927e30024f9ccf1127f15c4290806c903b1484345468780d6239c5d88aa90da6309c61882b506de24fc631881d0d0e31b249fc06b163d239e1f684110fe23e3c473835b06c639249cf80dd2faa0a6a473c41107da21ce11a845090771c3c5e6443d8e660a3421e86168b8b339c2b58cf087ab0d7c0ea88052ee20f52193cf010b6a17141934287877e0a1a39fc40b10e5144e1ed8a7885770aec68a863088df11ec62c43ad877e44221d5c47700d909568cf81670ab108961138006830f03f4b48413daa9647aa09bc3f5294902a61fb851280d714d409b813d015201acb8196eb0d9a3d8c50483f71ac64fc428e863d1496061c5b0413dad0a01ac054873f2e065bac33e848919be04f4b7384cf1e1d04f628e86cd1ac60f640a98ad0815301ac4738137027a1e64b8183f70a2619f4b3a883b015259ba0a8d1cd18cd04f633e806b0df2239c09b811b04c624fc665813d021a054430c8c51026a048c8068a9482a324fc24588e7026e098c03586f9199604f40868d63059e1cfc08d86df10ce4afc36586cf15b604e46b186f904aa054477f95d726fa0eac1cd822502dd04f60c79149027a0f6423783ad090629ca49fc6fd1902239e29088e68f3b1e7441648e791ce260c09b48e7ad0a04dc11486df0cfa5be403586f917ce239c8eb92092e4259ba473c93d0b8e17b2126c70d0e16346a09bc93f13e604dc035811b0daa2e7c4738ea70cb60434445863123da1aac37386e5049a2ba47558d96927f01ac5f389f30df2046c6b182110fd224fc56dc63114531b9c3728a2893e704dc5cf89f3158f19cc75349f3826e2e7c4f989b100d527ce3398a2b0ae227ca0a8c0c901ba0544214827b02da46c4aeb48e78df21b7c1b987e9084257649ef834b0a32174c29b92db075a588c6fb85f30916239a54aca4d0c621b9462545778b5e15da473c92f11b115de0cc83ba849b33bc2bc8cd8826f04dc36f806b0aee5c0c6b18291158e247c08d88e70499247e387870b19d1239e36a88e7152a1b9c380887d123e15bc2988c9f079a5714715491f952a1b9c380887d0e221b5448f4a958ce635d248fc6731c361b4a09bc6df00d615dcb818d6305222b1c08d856b026e0934387870b19e504de2b58a95123e0f3456d87c90fa647b444287010dca0a746d5813715d12b6e33986d32e722baa563c6f906e60fbc210960b2bb257842ca8324952b15d42b586731b41247e3398cf291eb14b413e48e78ce633a2126c6310dce1b946328ae9049a35ca2bbc73f0aee14840358d632e060b34b42891f02363464aa180048aef046c37e8f19158e1c2c31886e70dca352c2bb8d728533126c87d82991ea904d636581352f7d1cf683d953728c21cf2439c3bf0501196e6888a6f27f2118432d486790e659aa1c8cc1f07211f1611785b507ea2f1239fc53517ca01aa39ed581076511b6b3c873c88a707ec5094391845e16d46298e9085e308d41df845280d70bc4035802307221a0436f91cb100a5c0c0e6886685e301ac17883911af2008a1c8c06b0046405429a839105e201ac131810d0236321c236439180d616c47e8802285e301ac17883f500450bc633e8e8680d701ac08d8535072259941788e1119590bc601182f1100a1f1403597030dfa239c11a8c8085e30e44035967f11ea14d4b81829302361cfc1788adf152a09fc12e90ea8e7f046c5da8b7885e30bc4011806b02365bac29287c50a4214743628cbd0e56477c68c869d00090bc60358535072223d4b3f811b2cca1bf41788ba915b50bc629a806b2e060a4c01186fd158e2fbcb03825d014608d43e780c70f7235b427282f109ba0d0439f4aa784fe3fba47ac06b0046) (ReplayFast.packedGroup 6 0x82c05192a918350ece83d840b07da51841d9828707da102c03082270df629bc20f4343ac2a2e82158cabd025232ba12dc7310301030e3ac84ed09fa023c07393ab0186084c12d82b10686462a4f4c50b13d1048636586cd0241233e33f88ce93431b5c4d04a878a622a1a591c08d26cd239e52297cd12e1139e4738bb68457139c11580e0963f102c1df86fa963b09c47498b1baf662c5cbd8953d176d2c5e5ce97b11831163e389858f0c612c5633a909a93bf2c546a689df1a960364372811b11bd23f61a388fc962b40fc6a74b1382365fba4efc9df1c2601b247ec25d11fa4a7cb5b426b84da09ac01a4af78ce6245256ccad915ed297652e83ea961f0fe446e83ea8d0b19f45844247848e1a12585cb0b161e3e7c1508f66961f0aac14f91389617453c7bf82a322412c26ac8951a8adb2e1c2b68b96953f2a7c5d08b6d152233e45c34a9f81422af454f8aaf15da2b5c580825d093609fc87347ed8cfa56443f64b07a5520fcc54547ed89c61574a81428b8fda0a2c5df4b0580be0164b804af59d1e0e32167c263059d2ba61c0802295bf36ec660827f17212b6e0c894a50d86473a547ce6d2391249e02b944d2562506ca5243dd87ba5062280c76f1006159428089271e5d2a262a091bc93e327c43364a838d3a3572540d1cd2d5529fe5478a83151229fc83e8a8095970ddc8f34abfa0620e12554d1290a0244b254ccc0b14f92a5636d96ba951b2b5c5f683470d1111161f984451515186634085f504d618624dfc6cb1d8e26fa545cd3d1ac90e261b58388950f16f479a4a73932e409a526cd691b5a15a46c74a3d8bd63cd250dc67d060a052cb8c8c20942319d436d836b056a3f94a7f866693e717ac5ef49c58dce318a4dec6e70dca367a4ddc6d90db631021a4c349241a184a4d0c6d90db6315a4a8c473182d0ece93d83b2927f2f9c11a8eb8926f0fbcb05491f84c22e8248dca910c962c0247fcb030252364239ecd8f02522c0237dc73d0df626ea473cbfb02522a7a465c2612b7522f64e385d3203518a613286490c5122de509830e9153015c05948a598f2549c62e47b18df21ec243dc103157d0c06180810c90cb388473b47f79e3a05c23e2d5bb0da51ec621093ca8d4f0254508447f88fe34fa300c3c71e3d06360c683e88bfb2ca471545c5997a1caa28bc5150a2e1cba2a4c5f71e422a8a26dc7b108df00ccab043918f8a0e449044381857617f402383cd28f20d7c26d82251c9e0e0433f835f2d22215ca8443cd84e2011a1d5c6e9116e043215dc11b0cee043412b82ba821b0eac086806b079a1a9c03f846f0dce18c4385856f1b8111be0358047021a0eac1e686a708de01fc14e8d9d15ce47e41fd8da70e1618c41e28d208a373484318446f9a3e15bc69443cd8d4e11bc03f83ab1c860f32237c10d00d61c3c2379696879b01fc1d5810d00d61b546d3870b111618c442c86a9079911be37c810d00d6266443d85c4875701ac08683ab0ce6369c2b78ab8875701ac35388a913610bbe23d8548853b1b543fa87f71e36219212fc25f05dd04361d5810d0d4e10841b9867700fe0e34239846f106e048c46c8dff053a146ca3981770ade19dc03f838d08e620dc09188d90c022056386870b1b31180633b807f071a11cc41b812311b23c8436a863111161aac8f68b85230e2df228dc67700fe205214ec67700fe5f3c790842106e61b546d9851b0c6251cc35586e7053a2b2c5c2451b97fe302437388fe88df19dc353807f021a1084369870b0c620f1471943ab88de1a9c03f86772f9e3c84086838d08f60eac58585f706e6108470182c50fd22f9c28d446f821a1a9c210867700fe0e34369870b0c621b941e2846e821b180445286770d4e01fc36a8f21106e0e34091847311b2043431886ab0dce2e145a28a8716be2df2300c8a50d4e01fc33b8a551e421b541c6847b0c02247c318888b10b22de42fb83cd8d561be436a83cd053a137462d9196914b1a9c03f86d3186622f433b807f0daa29c431884730d561b9c9fc8c2d18be2d1c45248bd8cee29c4318847b1b9d21ee3708537126e232a353c04700450e3636a838d0d521a9ca3f487381461374810483b8e1e2f6a41bca4d0d4e1acc7bc4827851a149c28f8cbd0e5e177c22843ab8bfa0eaa3abc64b0ead09461288e58877716bc1dd47a98b5e351a0a9c37702a51e8e36d95848d5b1c349bf421191de0842343cc77078919960628dfc831703240c546398d02199230bc35f15310ed620b83b487c30f84a9b43d58db627121bac37512a100f6262803c8513077408896d6808f046c02389bd0236011c144867f06be25cc46382250836324cba8428980d6046c02383d504c645a430b82891e422cd431c428984c645a41448a1a8c2f098c8b48a8d0c2d18e641b86308c2f22f431844539e8e1ca21eac11b008e114c78083f50f460f52229cf010c2e106420d8a0b07ab3c0411783f50a4e21ea037c2612fdd011e023880500de105c80d89c71ac6114c954406f808e075440283d50c7201bcba8868d106e2cec3d4463980d6011c26d891b07ab0f5402344db92e65d443488af5255210f62938d0e80df104416292a92faa3934509404780d601bc023878122d218e421e883709b65f3c6558b1489b72684595443da2d21e047908c33104e26845d94047887a01bc03586ad09b6))) (q (ReplayFast.packedGroup 6 0x129ebc7912888d7058c86743afa8f2136a1a7c90f2145092630e811b0cbd068e0ab9070822f06b491595fa8073040c07b80fd223e40047b08039118225da01cc0fd1ec200e40d1978f022d068e7b08119a25212fc8974117a24e038e262912e8197131c8974039807244c408090cf022e03f406584a7020603f44728103223e03dc80080fd1ec21d243aa80cb0232499c0318101219e038c32681a3222a2ccc3d58aa9034a06a4106c3d72145068e066925f2f0a54549fc912708d61a047324119a37603f425340cb81ee400489580cb2252068c2648118834744ac06581a32251032e3a38803007244c407e8f6100c603dc80080890202433c081911f09f652dc654855b0195068e07e8f610206447c4608527007244c4a1989df0c6a1c1c5b2856f16d904662759126822f079c0f280cba25a1c9c892404389d644aa01cc117224e040c88f831d01fa3d8403180f7200200e40448101219e038c26184a10e8e010c896850503ce210a021c0e3020603f407b90010202433c08b91271ec200e426184a100861d243aa911f0196046485181a90f56029488a82d527b904663a487550e8e045c8938103223e0c7407e8f6100c603dc80080890202433c07181191952210c89281e320e213ac895859f2726068c0d287ab07be445208cc50309fe44a48a3912a80871d3c3e387490eaa499c88f831d1ec2018c7bd90e322ce010c170905109d606940d4834f2256428c1068111270a0f5c282912c822f040c88f831d01fa3d8403180f7200200e40448101219e038c74e978f2252140c25e84a10e8e1d243a78ca910861d543e3912503ce07840f1912d214641c408b90e300860b841068f7b069d045e07e810102ea045c07e810101920314a728119075e2b742328249237a005c2ce85408bdf38742f746899c6e1c8231ec6f52be111e629585a90a650ece0118d3519a60ff4686436f83ca210a0d7c1af1a660dbc68582ed160211e42788d8f068637141078c830e7a0ecc3478177126e334435a8bf086870d0c23c44f186de342c23c83ef19061b6c2788dbb0e1a18f42d987330ea619bc6d68dcd1b92261444585310bd221644088dd519a118f66e284f11b761c3464186db1b9a19cc26e888b23da568a278c6e108f20dbc6ef8d0a88f32e8464186db18360bb458081af1a660d1c12e8479250e082c1078dc5018e36ec386868888f3306c641825d035e34cc1a382ed16021fd43da8a3a85db18f46e2836f1a16320c4c586db1b1e0bb46e486df0cfa258c6dd852f1b9a465c2de8dac85db0dbc68584f1149618f44c58d8f19061b6c1f88a771b9a098c38586710cfe21dc42586b10d7a0bb417f80cd15aa399c6b4825708f11ac631e8dcd0ce20dbc685898b19061b6c3858877102e1e6ca4796831b7513c631e836f1a16262c6c786c3291e19dc6e6879b0e1636ec5ee84dd102e13c231ecc830d621bec31e8dba8df70fec1b78d0b18de2942358c63d1b7616d41b78d0b07e206bc699834327e2306c5618dc904ca1ad436d92a50e26082c3e9950d295d18f636d870d0c7a372433b871310e21f4c424834327d20dfc35b860b08ee14846b4463d8b6a0dbcb0e8d0a86df1ac40d78d3319060dbc31e8cd107fa0ecc29646b1835e34cc31e8cd107fa320c58086b11b8a083c3a2843302fa1fd46dd87cb24f2048c537873c8d630d0c1b7463d9b9a19cc31e8b0106de320c36d81af1a661c3c1a18dc5041e2b141fd89ef2bad18f66e6867306de0fdc64186db035e34cc3878d63122a222c12b91ed0a5a0fec9ef95d70d2216ec31e85d10df514b636d870f0e261f9448a825705d24cec1a082af119d0dbe60d8c83035e34cc5d088fd1b990d0e1b78cd11b9a320c358867f07de1ccc6c7834307f614b439686c90d7a0f949b1864702ee2c046dd967b2aca268a296cdad0cfe1ac41f787331b1e14b46e686d90b76171c8cb8dba86df0dbc6e686b107de1a0c1a183fb133251d4aeb96091b7605dc2dd82af231d1ac61b7834307f606bc6998a771a160ff46688b430d261a445f38dbb190637346d68a6d0a621b6c5af8b0089db1b6435843438686320c33f86e10b66272c6859363160236b4276865b1b7513b60be853112521f8c41991871b990dbe33f86a100960d641b78d0b035e34cc53b936319062c0427688c917ce1734668872f0e5207fc3638f171b7605f45298123299a1cf2276c0dd0b9634ea1b7c67f07de1ccc1a1c521149906be0d78d0b08221cc49548227043e1cc433f835f07e65d4469c8a8a835f247c39884ed16021a041f98c83035e363c39997c31b8a36ec0be83430fc620cc4d5434386be4f843ac8928835f1cc42768c830d021b7c1f981af1b76191c6e285671b5906be48f8b01068633444d187d10f161f24930812906de05f40d749ab938636b248fc73109da1a042e08d8f07e61b7ca908dc5044e29dc954841908362b542b98d6889db320c6e4867709d91d661fd82af160d1ad63858dcc87070e0c55587d10c16208435a473198360d0c668867b19061b6c6e6870b10e2478cb038ba0876719cc6e643438766342c64186db0e62306c33d870f10ea1cc460d83b31a16320c1b583428e6329dc6f641af935606ba37dcdbb211636b2276c91f1229107ea9a8d6304a2271c80d895304f20ef410282452552284c40243b3877e0eca0d7c1af0366) (q (ReplayFast.packedGroup 6 0x13c894412d8346229c4408747100604b488f869d22625e14895814d2252132422f85092cba468a0a6c45d029904b616a805f05b24a5c88a411788c245ac8e940c3812e229c8e984030b02428c032c00d20a206ac08487470e921dec3aa8181001a41440d5803903da07ac89691250a22293c51081bc802b078c0069051020e01940d680e70082023c01c8e9b1d3e57ec08b8771248e47142ea921d0f2604b409584eb0a86449c02984cf091e5aac22b912d018600520dbcb53246904fe0069051034e042409f931b1ec206a60ac9126801300e471d8507001a41443bf92f70012447c524832f0c8900260069051021207843bf81810b0200e471d8163226200248e991288013078404580690a0600220b1c331067a447c022912482b3118402984cf23fd04fe006905101d64f6c1cb912d224e524c27091290b0212f448741158b021382088c20b001a05ba02acb4d2251011607792d48087225c652931a801b010c894850902224724021912900aa0114006846927fe265a088c5210019043e01f84a0808701548938045001a175425a80430a8616cc2a88115021e41c42b09791104a200c3b78501296e1eb4896820d2255043e006804300aa4fe489384b5008a175401c81572b02433c85181591ec200fc07580770e9a1e543d786b080870154893804500724d748008043007201149ae9001093200342ea811120e215840878aa90bbe433c09f97d3214504fe4c087ae8223015489384b5008a05647b088a70e8e200c44b912d272606a2087c04500aa449c25a800d0baa15849a78809238a20a43d6857f2146043408894e280ab011400685d500725e3c8948069111a40040448055225613ec02e81631ec2229c07285410e8e1d342ad85610f2a44b4838850b0bbe08148678cb90f5e428c04993fd01c2093c18a836f22490176bc79129097a068a02ad78f2252467c7b084bd233e3d84022888d20025e3c894805d114e1d1c3a6876f0f2a20a402a8543027e043c0889071214615843d64055808a00342ea97910af641c42ad810f02ae44b41eb90a30f5e433a022ce9d001a0114800803900aa23b20d1d19f1ec101160db90a30346433c0dd8f61008a449c006809301ca06942ea80392f1e44a425e88a70e921d343aa8795042a4f6c0f2912d224a142c25b89eb037b44543d5911e836f068c86781bb1ec200342ea87af0f26499c06588a68347011489381a5001a06dc85181a303d2177c8968c4d0ee21df4bcd85810b06138489541bb808a449c0b1c039099e05640b1827a808b011407280e708d63d820c1d2a3225d01160229071030618740d4d0a3001a175426188a70e9a1e543d78157219d060e0229071034a06dc86784eb225605647b083a1225a04c62cf84e4808b01142b09129001a13ac895804f8a4246ea022c00d034a013c4048045225213acae6912a809f069400685d5238a1e543d684b1214606dc867404588b212d402285d51d3a225c24e94b7225a02fc281912b0bbe44c486784b126961e4c923869d0f5a447c85182d9142e4452006c1c509e2003486781c9038e058c8d58e9d26d223946c6400d8352449c09184f10d1e06ec0e281cf030613448d584f102b241c40f191290ac2013c0d4912708b201a40e7900101ce011404481c50376025c34784b31d3a3634098821704764cbc08590a3050a06f40df800d0a9908ee11d82590e7209d48714183a00206942598e9f099a474c8d58f610b02229c1d08747225a1dec8a390a309de07840c1818106e246fc10bcaa31149073e0e781c4801b078c8948561225a2aa428085d7001a1e3c1a28216838b13c40dd89972a3506ee0e2900109e206ec28281c52002073e02a941b26563a740e74505821e29920e2c1a90086449a0ddd12b0352449c0dd80550c8106ee897802120e206a434784f10376157c2b0912d225213340e2817313f24d8434b8a72838b44ac0d4912709d640040e28172837741c489581a9224e1a3c2598505099a44a4a5b8809238a1eb4851865f0376190232fc1a9224e13ac98190008a0b41c489581a9224e1a3c25984f11ec200fc282864d0e8e1dbc3d6865e8c9b3d8403d88a711ca240c92c90008a0b06a4893803f0d1e12cc2759001038a06ec86790a312ea12820d4c68f0966133c2648f61225206a483885612f0a44ac26294b72002202444691c5037614120d4d78500721a3c897802102ae433c2649129099e3d84259912b035207f435a81a50c9a44b428580e11ac6503a35ad39d0f62503a0d4d12b09e21a3c0ab90cf099244a42678f610966428c35a888d200213140d4855b15b244b48fe8cb88d6b00e4347912f0042055c86784c9225244ac2678f6109660694326912d0a1608140708cb90ba6109c2d896270b5119362ad864d27b5051628c80e08023200c3b7849d00220512358d35d20011a3e27891ab1901197ea9890a28c9b1dd4a5b427b84f605ca30ec1591ec113c627891270c3a44ac01c813926ba190627590008c3b13c49fc84e489e35e14278454da6d2447a278c0390f821874267854f0a9a01742784635b01215f2278d12f023644ac74e91ab09e21a7434c88e50e422e8ca2688b3026604e4800893313963be230ec0390f8214a428684f1a25e46ac3208af9023613c22a0c4bd098914163d690a289b712f42b084c5a5a2229a25fc69d223d) (ReplayFast.packedGroup 6 0x7f44379129096a277a021c01520e2018c88f8043222a0c8c77d4043802a41c4031911f062a013c8938041001a414404a869d22620ca4892820310de44a4021800d20a206940d68ae52001018e01c831b062e0c7489291152262025497c4015801244ac0279127001a414402095fb00ba3d8400a9001115a00348288107001244ac27e84b3099a004c894405da38a1d3405c804f0306449a027c05d009e01040f3800d20a2175c0d1803b094249a4a92404f801a41440d281ad111a4002020c009225644b402084fb2252013ca499126809f44b4004912b008213ec89484ff2262013c006905100c63d8401d84a10e9a1e543a387a7017e13e401c84eb09ae1354800890f0122428c1008c6701c2047c88a8163223e0694a09930f21c5018e89680092256010427d9129009e003482884cd2682449c2a38111040a4d1499b8709006251148978d4300fe0552027c4b32682011489340418082032c7b0804f233e449a027c041008b13048974041808244c4027912503ca44b4004912b011e00348288039008a3d8401d80eb0942018c3a6831b06421e5488f8c67012e080480090a305ea069c1cb96b1224d01160209131009e4494896820b001a00e405280ab008a0c84633820502dd02ae8968069225200348289493099a4cdc89394450a8e275a052c0ef097d0116896804122621464027912503ca0024895808f001a414401c876510861f1c3c78097200202440268045034a069c05590a305aa0804070833106a6447a022c1e5001244ac04788430f1e011204bc1e5001a41440d68045808a12fa020c04f224a0794004912b011e00348288329012e449c05290010082039c06181a300c7018c05d40c3812e449c8969493225202de25d912e814b025c893912d00723a7405b84b30a165ac4052888c816f013c892832903ca0024895808f001a414405b8f6100c600ec07580bba426128205bc097224e44b401c8e9d0a165ac444684cf014b0fdc33f91a50a51025e027912506520794004912b011e003482884730a8e01547b0809700d244a42759001014a4c0c71284cd13ad025e004912b011e013c89281e5065201547b080970c82029625988ac812f0024895808f009e44940f2832900aa3d8400690510a8e11cc896809701ce03bc800911f009a0c0c89780a50ffe200c1339129099a46a445790e30c3615643db40a5801244ac22d800d20a211f4301935321c5025e004912b011e079419480551ec2003482892570ebe4f043b692430f1e13ac800804d26065c6c0d282d5008a4c6c88f800f287a0af488a405580c6130c0759213021d013e105800d02ea013c893912d001244ac02a9131236e1902032c109214501560279127225a081c01c850b145a0024895805513d602443204055a22a0c8c004912b0cc61a0c0069051224e151c89784c100aa44a426685bf0ab2350202ac2670c42298a027c1a3009e12f4253404f81d60034828803b225a081c01c850b145a12843a48755009e40040d680a515de04b4897404f8e9248743a387a724ce03ac00690510076018c10380390a1628b488a83fb001244ac04896b1111a27d44f489eb05aa069489888cd062a447c15e8b23057e504c00781e12641004e79785650ef220349a74009801a004c800804f009a019400491270996045a004c097034a0194233850f00aa428c004912d03da0034828810926361da43bd825a812f004c800804f009a00e491a406580264004027804d007248d4004912d2252013c006905100aa428c08481a5008606a2027c009225a004c80084d31d3a3d8402780ed01d6447c86795cd26a644a425e8065039a072c9b440658ab60034828888d021a449c2a38635112d0026004801f0ab90026bb191270a2200348288055214604240099001007248d40d2931b0ed21dec00490cf24be16040c080b703d21dac838815d1ec10026006905100aa428c084931b0eda0024102811080ab004c80080390a0e01540d281b680ab01542d08013200204c4896806502fe07d4981888d219e3d841d0912680cb01542cc800d14de00e4009900120a2019491a93b3111a4c3c00d9127021a066c2a38ae307de4c8a032c013200204c489685070372433c27185d7001a414422b846108ce449c8948547096a156c05d405580264004098912d0a0e0034828856327ee474c27481b9224e44a422b90cf0a8e12d420440138026433c02a912d00ca04c485140658026433c02a912d001a41440d6810903c2044410280090eda4c6c09f91270f2213843be888280131e4c0044013812e0034828812f1ec203940099129097a229c06190a303560e5c0328115224d030e09784d3037644b42cf90d28027134c09781bb225a3d842338013018504be5a6800d035244a40ae9071096a44bc8948459001a41442a380690416010404480391d363a7c083856102b244b40fd81bd28d653ac05f8af92d9e04bc9978c670ee21de41b69115100220ac11f847d094a15f20dec547101220a42bd84ef107d0566aef91c7112d015626981bb001a414407381e7035a175c10a81590f26449c92a889700a906ee7b080e5009f013c895414d801a41440fb81fd069e433a027c00d20a23d8401d80390a0e013c29484b300ee1d1c4019785224e225cae69128809f141c7b09625001a414401d9127098601dc3a38803112e))))) (q (q (q (ReplayFast.packedGroup 6 0x1b7c290851f0bc22c2408b812b02420fec0fc9081025a1a0c3a1833d004204bcb7c83f70856403416f86f901c604fc372813113da273a09fc967122a26ba098c0210dca17ac4f68917131a25141b589da81c70bb453e85eb01c504be36f867d21020fec01d92d7207e095c105812f2bc20b7c098813f1026239c4dc413f804228a44f64131931a22d44e097cd128904be010900d025e008c098829d086504c6aec88b8825f008449d88d314fa21cc522412d8cfa178436f812b0242420401d85270d420bf4a14412b8cfa1b7c8d34121abae08d411082290cfa1c7c2908117007604843508aad05fa299c5874121a07e148411a82210242149c01d869d004619f43b185ef11ca242464941218e5a0594110844900761c7c29086850a4e19f436386c50b465334309812100be1a84247802d192504863648aad05fa48a49bd93bd04520adc1fc403b8cfa4f3401d411f87f24fc208cc5350d06324c035834314fa291440e8a308077088411982290cfa177c2f093c900d6147c39687291bb628b434e86390122008401d41178eb62c244b640e38d060874396897114fa26e454c83fb0711028605080e31bd1045656b8ce5189e5f346ab41118222407c25e8f0a822312ec2638f088213103ca5440efa77a5baa072caf916b1038e0d78b8709362db2065c2451871030e5578b0315fa2af47998a90817f2f641f540bb96363a1205cc1910b62578449886c30eee294478a8a24816f1ca41c886c7064d02ae135806a814b10841b982b6812f09fc0044077adb648a452440738d96183c2ab40698bfa36da02cd03f16e601646bf8d850cee3c8462a40599b0a046c6c2806b04ae016465397ef18a9019608d874080c70d7c1f98753255208c410f8c930b7d01666c1870b1b0a01fcb36805880bb0d7c33f83f3082e271c80d86f91ac64aa40fd841f116d016631886e71add015636d8142809f046c721404d8b6a0432024c5c90f8901165cb8d2d1b8e304c68188fd18f1010e14a86f7265900f60748637007a010c7d282a52221010e15582a71eb500f68a88f850552440201dc005127500e68ac8830802b46f430a400d819e0804090803480130024893804509920102004c0410966003482880491ec200ec00a90cf001244ac74e845b0a8e44bc01e90e300721d24453807b0c9a40044728057008500e600690510a8e01247b080092256116c897803d21c600548678039243a13ac800930f034a06e4032931a8083011402791c9003e01348938009225600e474e84eb00824002027c50900890136022845f239248340228515205d01268cf9127001244ac02284cd115a1902022c015219e00440ae8f6102320034828803b009206940228009225644a422e8069002a433c0478e9d098a52dc1d89001101a48740dc8751214601ecb5e810901da1cd4095911f04b24a848718057060501260228015219e0044004912b22520034828803902ba3d842a084bd200252dc4468809224e20a42a3857d261e0432022c015219e00440fb91290012003401c80450ab644b402482390a16434c53791ab11462b64687804d029e1ec4251962716d1013600a90cf03ee0034828803902aa503c00d90a3035648d48004049a252156c89680150bbe433a022d129002a433c00881f700120114878940f009216c42d440498ab644b400a90d3219d011600a90cf008a44a42ad912d1ec212f40249627009a4004048842713f1013600a90cf001244ac894845d09f600e4453850b21a61d1c52785810e4e1ff446684de809344a42ad912d002a433c86985b12e3e358c4fc4045802a433c0ae801080270f7cb644011801a41448388107001244ac89484fb002a433c74e8045224e13ac80080111222004c896850b0bbe46c48d5892721c65a1489789030c06046c5ce4011801a41440838009225613ec00a90cf009a4c0c3df81a5214607a425a8561263600443b44045a0e244a400a90cf0072011480080491ec2133c02a912d03e2013a02ac5df2d55013e2b0800d20a2002489596cf0ef2203405b94b68093002426d912a808b41c4004912b225213ec00a90cf001a414474e888d0372428c0f48045223e467c7b0803b01da12f42b0807700221d1a022c88d00b2010e18192a08083506c1839235289a548200ac04f224e0024895800d20a2010402190a3002a0444024804513bd0056004912b011e013c893804109fa079c00a80551ec20034828854708b612cc2668409225101260fe85bb00123a742ad940f2252142499b84af08d25054ae78d510505010e08481a70b064c6c86f8894802b010401c801500863d84024805d2c0644a202ec55b00810126266855b2251010e05c8315001a4144027912700920024895804109fa017403984b300ee1d1c02180632251010e259800d20a200e4284912f2bbe0084838804301c101ce027912701c6013c0398315001a449c020820b0072025c8948509266e00b4070804302d5025e0069051009202e403b8747001244ac27e849900c74e84280907100c6447c34e8af9225d010e004912b03fa5d5c0a640158172013c89380151ec2010c07189de80870034828804f224e012402084b300ee1d3441485d7283d0056004912b009e449c22d8041001a414400a84b3099a37ec8944015802a41c4031911f062a013c893800d20a2010c08490a30126) (q (ReplayFast.packedGroup 6 0xd6434986a0842b085481f8cc8842b25fc50d8ae9198508369f792e50b6254ba101c6790c51063e0c783f883fb21fc08d870083eb179c66682610c963fc20f6c6db05d22454389834104ae1f94b77830a83035c3433e8011030107ae1328679122907a612b81a883cb19ecab341e38dc22cf20f0cd0108dd043e261810e839f194c37641cb83fe0f720e4c6ff14c1071e3399682838b032433241bf825214bc0be89fb13fe124a0dec47b09d906ee2da8c052bd906e617082e32c0106de81f81ab964206ac12b8b6b0ce62db408d80d9035106ae5b6806b00d906a636a858e834f19ec96341a3802201b20cdd0230339064e3408753115e0c3a0c8d58b1991060e00d850d06be0fcc954819327063a920c0d7510a1a494c47180cc82ff095cbe640278bd6009a0bcd7d91ed901967958f31054e0a8479295071e4d00964ae8065004a208c63a4025804a40fc63c864f164d009681f802482eb358c504815315a9009663c86d50dca0094380415d8ce6527a012c02510f90196032903f18f1053e1a585d280cb2ebc33d814f18ea1b9403286d2829f053c6398ae900fe053c6398baf164e05e43c083c5187610841a3806f0c3e1b4a0a7c95d1c2505364a0810c828f10841b9962b2736582a06ad0b12115031e76788ab2dc101be06a8b49207e340c037814f19f901be0638c89185e195403740d59692031c6178cff207e051a063c0c723fa340a063cc2f134a01fc06380d519fa5f3c4118bca81ab053c063c07f19fe1b94380887d108e035402c814d04ae01ac063414d80fe1c0443e87cb185e0dfc3598b570c61035661791fd1a0605740a68cfd01aa30bc03f97cf17962694aa6882319fd05360a691fd1a0601fc617974b173e33fc12b81638dca2afa0aec14d134a057450d8cfc82bb47f4681807f024630bc33b8a5515ea056612b810c829f2694709414d829a40fc681414d99ba15c467740d590fa0354a694147828e008c68141479a06193c64481471e5a2f2a0a3cd03191209fc374864f070233f4a31966107f6269403140d584c22d22066c3f306be2ada063c2c119f902de7308aec8063031c01880cd0c0900c605b8031019b02dc49e8691136900c60fc80310b8e16b447886c70b465d84972842b01be4b941148bfc816f24f42e385ad0e5a1cbc36386910d26168cbb0821d25ca2ff2018c93d0b8e00c4063822319ae08dcb9580e0806300c42e380d50b5a037c06680dd0a0e143405b89d88063171c06a85ad028e24640a685a30a0e246449e85ad0b8e03540a3814d0b460fcc271803103365d4c064829a829b1b1c29f8d490e59051e2e385ad2ec2169c229853d0929050e6dc8261172104fe13289148263033c45e88b0825b1a4464985d11c3104ae2ef8a188023148434280110b5a19f402985c70b45014e29b8a0c80832c0c26e8af0807738e4ade40118cfa014c08c86c50e0619f402981190022148400f85f1095a00ec2f1801d0b6616d4020812d00d65a14446973702da05d4ac0812b100a0efc66f8a9e825b014c008803b0bc61c7c00c851f0a4e010402d816d02ea0a6c095c3c7073a575a08cd6df0c29014e290867d002200ec2f185b30b6a149c02086df2cde014c309903f091e59e4137897d02da05d408c83c7074a0e6423240538076148402080110bc616cc33e966f0d8a17cc2fa87030be212b4307866d13be17945848cdf00a60d0c5b68d571ad6137482f86830d3a051c2ad8b0a823325ccba892f92551014ea2b86e70236036446f40418a42004401d867d0dbe010430a96850d9a1b1402986f32701010629080510a4e021201ccb0315da2abc5789505157900b62f58ba280530dcc1924011802200a433e85cd0b96232450786a0802340fc01485cd007200b40208029002254bc08c96d322be26c41e341198a4216ec008802d00820b7c1a18119025617ac0a38d5717223034638865111fa18ac67d8db1198104ae16f8521268a004401683431ad62e8c24d865122e9046669a8d27103a348a020c0290b9a04bc41380398d26282a016c06b005200e433e80cb05be172c2e6812f0a4e00b201cc029027d00b66498cbd01c254045024029818a02540498029005a3c0430b95010fe222c2016c521207e0b7c00c802b005a5b9c1378040805b40fc014867d0d42148416f85bb007600b41f78130805b1b7c33e91a48053033c81f802b05be031400c85bb02321c9c12b826f0d3a00ec7c485211fea04ac0168029129615c44aa402d945200848184029a4ea264c2b8899c802340fc01c80d10056034c16f8291005a1a0c29091c900520254049812d017e1fa471c8411078e008c4c4801114ee09fc484412d807204b434181432ef25b9a0a1c039025a0b7c29085bb007619f436f91a502630bf4035812b805a034c8e48091012629dc5228a3113ee25c440989b90a62126c7ec89fa808303440158291005a034c8e480c5003202140358a771462242414c89f680731a0c09681310286351428f85270b9a4b1429082df02560d0c9a283c7007201020a1c12d0dbe19f41ad8521007627742ed820526e62f82098c521026204fe095802282630d6c03591a9007619f436f85db13ba4dccb26412f8b9617344e4412d8d063e42095c5cd1ac6282a090c2b11851045e6728d6b17da313c5b680e38bd62c5201dc5df207e00ec12b820b0cfa) (ReplayFast.packedGroup 6 0x545c3f18833278e00c4492418581160234aab826504ba004447d4125a40a049411587bb14f6049452f8861046e24e40c281e3142908de52f88630f7a19c44838089011a097a0c2c18511a2022c044878b03cb4f8c4b7418594f625bc0f28185024a16d41fa823714d2297c43187e52a2e26dc207840d20d21b0c53c4237802204920f2c93914f625bc09281e50457004453441e58112023452f89ad101d06164b78125045e4aa40f289b7024a162c1a083f5010e02240468939120e09740c2836707ca2f4c0c4832b10f50796a8b87df23c6079449c96b7120d0796092822f25510496043808b011e02240f29205148608ac50a93c7105e20d48f1878d046e26dc1f68411094625bc4c393e311a2241cb038125127108de047808b03ca4814521822b142a4f1c41a87e52a2e25ba115c1e5240a290c045808f01121eec2e088d104561e142988a2e845708ac0f292051486023c105823722f628ba11bd20512de20bc41a91e30fca545c4db8411050e261c4839607255224e2119c67314f507960458089045648144b78237136e545c3f087e3102e1e2c11988d127c606cc3dd8a15024623640f286e10b5e472c49c41e588e6023c0f2423392de08dc4db95170fc2217c119823b94d2297c53d423387ea1b7c119423787da28bc3dd97c30ace2852119c7bb294908ae9028a58843716c49f7421595c625a462e4209800e08aa0f7c413082907a66f9800883b74a6c18941bb9212025c4c441a996ba2a441078b96828f051c395411f8b72047a08bc117035d058e03f81af022a25ec5b841598be207ba003c21b000d05369498454828b07ec0a2414baee253ec185413ba2fa53dc3d08bd2825f098433b847b070502ae04b8b80813b1e84a7d844c80c327d4228404d8296013405582350e6e06ec28580610ae204bc1df813b013a05342d988f702b201b42918d0e829b0534023415987e6078c1808450827701340a580ab03761cdc11a85b30dc20fb481e813b01b60424100840f0602248209dc14b009a02ac0dd87370a1604bc2d9825511ae04ec0ac86e1207a08d41b294ad06021fc20acc6e10b6640f48a493f9021a1844138846f09220be42918208825f052c05582352c7e04bc026814b015606ec1f988c306021cca097c0ab0296076c026814b015606ec39b8235013632e450e919f0e3a4ffc365810d0c2609c2030c14b009a02ac03083ed006204bc57483f3037605640358da715ce318c6ca8b8119e2300412e8c4882b302ac03083f3029605360088270825f052c0ed80aa80c302ac0a5812f077e105c030412f809a052c05585210b6623bc3b086e10e421cdc285823517c204bc062809d2c8e19fc65e412f846a1cdc285812f087a1142055c14b009a008c0a68031102a00444c189b112aa043412b80aa829b008c0a5814d009e01340a5866f0e66359c086801128f226c20a6c0310e1a1c2c51f89b0809b052c026856b02b2053433b804e829b052c026856b02b205346c48673009d01360a6814b009a058c6d38a2b127e2ba20b1c673029601340b1814d023606a457481dbaa02105c34e82f08353288c49f8633196901360b1814d0296046c01181db0ce607a43458a2318c618c40d4804d1a4107a60f48955131e18c4add8e33009b095c02689d083d329c446588370a8e2dba0edc14d0236369c6ba86d30cee0e342a3883682c7052c386870b006208da0acc0312ccd0536008814b829617f40a687db0ce61bf410b870b023607a20a6c14b0bfa19c42a4414b80de2ba40ac856f0296370438586e7029a323a0a5c06b04ae01bc0ac856f02962c4c0124159829a01bc08d815919662ed46d04159829a01bc08d857913be0564ba6824d0bfd05660a6806f15d2046c65a8bb51b4d05360378ae9029a15e42b789df02b219cc5158a1a82b319cc6d3414d80de046c012814b2fde095c035824e829708548bc406f823601bc09181390296053436981db02b2058a0edc123023620dc51586771436369a0a6c06f0272046c0a681db0e1601bc091811b0ce618c441b89c483b71c2c0a5806f0272048c08d86d500d65d3412b81630ce621dc31881a910be1aa43558c5f154a38cc7a18dd516be30b20b1c56f0dce2afc012414b80de048c08d8ea7188e20dc338823f00d6227c12b816310c901be08d81db029608ec12b806f1d4e08cc3388af5021908ee0a581db004a29bc126811b049e06a20a5c1db004a29bc126811b00d6095c0d4814b158d076e2bc856f13be052c2b7857913be29bc126811b00de095c0ed406f80de29bc12686e1023604341318e251e0a121c23f825905162bd428d40ab823608ea037ca6f049a046c055806f0af215bc4ef810d04ae052c0edc1db047709140d441db8da656ec631406f815629bc126811b004a01bc0868257035249d412787d3110a1c0444f89bc815729bc12680ab03b645a408d804f15ea08ec6318b8104ba30020edc0ab1c4a11cc537824d02361b541fb81db0132096443b804f15ea205c6d384f51b290966122856f049f19dc55c42458ce619dc6d340aba57e16dc537824d023601ac6708257188e06a443383f72c8614ec29c80aa847f01b42bc823283d307a4035423b8352271431841518df20fbcb0584212c12576410081510e5508de6cc856b1af508cea8c806c845323e45ad82a5053e4122110c67f043b))) (q (ReplayFast.packedGroup 6 0x36d46cd85671af9072633e851d00221b7c81e82630b720d3436283048303004436f89e11aae311470986f11a8a354c0db8683030235545f180e319b610441f682630fe20724b1441838cfa147429288f712e65d44b868d0f030628220a7c4210df20044aeb851d029d070ea308028836706cc16d82e11d5906ce74082d91d0504ee44e849f05b643da090c2a305561a7483740b18da609846e5409d9b7a2c0c6868eb11b5d00b601684510df23e8472b85cf0ba22722017c6f90d8e503c759402d8df200b47d0844b0462087c649872f0b9e038401785bf0d920f9439785cf0df21bdc35e86c720d216a42718033013900be37c86f1005a08c410f86f71f42324c39785cf01c205945378227089605a401886bd0d8e0a142ca93f120d209c40588047035e2c6c017813b1b1a08a4090827f09ce3fbc0518ad8805f0684017809d85260b4419f402d8df23e84363844f089a03fc016809d06b61fb40e1872f0b561a4470b41a79b0e064204ec02d0dee1be404e8009089e113407f86f1034e06cc14080b104e2011c0d78b1b04fe3be47f941c38b9e29020d9c0ff0df23e843638d251926396c4e441b1835e333c59f8c29156632320d3c02d00621bdc37c809d0012113437881a7035e06446678b3f185232ec32582611b265f0cbd19108834f00c437c86f70702069c2b78cb4805b1be4226844f1f4219a401641a79b7e2e4c13f8cc2805b1be401685bb0e5e3e8434885c2815706bc56f81910b7a0702016c6f70df2027400486f10dc61b1414080ab0366069c56f81b1167e2cb401681c316f6268c98f8a9083871bc40d381b1165a1be459f844f0dee02741408b190d8a1b8c10580ab0366002456f802d2bd22e7429890151df22a44830817d02ee1fc45a8402d8de22cb437c8b3f0a621c343e4802d17e506c637b86f90de2027400481a70322113c14086c50dc602ac0d9827f18522f1c12e8d93036209c488391b10e46145c31341b18de2069c37c844f0dee02741408bc70d8a1b8c10580ab00122b7c2989015157a028c830817702fa1fc464641a78dee1be414086c50dc61bc4055856f089e1bdc37c809d05021b1437186f1015606cc0d3800904fe0e04661867d0361069e37c86c50dc61bdc3788281015615bc59b80250dee1be414086e30d8a1bc405583810ade2e4c5888b890e1a1b540358257034d06ce37886f7035e0e0437b86f1035e1b142b785711ab636fc182856b00b102ae04e81b3015606bc5c18c0318ca32dc12e8b1281571c3400481c10daa0e0405581c3161a07f4b7841c384fe32cc2ba857919460c144ef41c19976025c5c340ab815632d20d9cd971962025c5be41b180121bdc36286130362145c0728723030906c68d891a1030b45843129156829358a440f83ed224504962858f3681eb0fb425140bd8062370a05ac0111dd9029e32595c6811f355c6b58a871abd02362c992e4811700442dc4013809a40fc0094089ac161654aec40878dae1dca009c01311a204944e9808714b24f643c4885f0f1a023c0468a7b0e1619cc0534087810e00c452140878026234404580890b0202f441a878d036606c4091820b010e079450a40878b6637fca66888d09c2178ca9189348027004c04380b50f662164008823a816b004c05a8939010e04944e98089002229a44918906817b022c0478a2f0a621632043c01314f6004c4b78a59010e290c38686db017a20cc3398890817b022c9458a2e810f004c0438987017a22844db40bd802625bc045808d04664faa043c01312de004c0438939016b004c0d288130116023c0468a7b2a7629a433986a5148616c49f84087824a004c4e98149136e0ff454d8906802704940c2801304c6021a053c66b0d461c4a043c0130dba1bc40539653016a02f4a99974304f2021c09e84e2810f10a404380e1070e022c046888f215e284c07880f5073a0e6c43640bd816a029c00986f10dba022c04680bd03820f0c85741c1827a157205ec6f104f102d6378801304f2029c05a82852a665d0c0ff80bd0855029e00986f10116023c04680a704f242ca053c013014e02d636e81c103861eec39040a78de2023c044808d04f2403a009c08f01120234053821b002602d40e5900f126a54ccba196d7005e0b4a0e5d653016a086c05386dd041a223c378953303965a02106c0b50026086ca8e8c7c816b004c10d80a70116022404680b50402081c49a8fcf2a3a47c205ac21b0026029cb4686f10dba24d4904941926e200bc36885d30112023c046900f01be146428a85f9016a08b2009c0a70112023c106808d201e0b1c49a80130312086cb4740bd811202341e1900a816b40741489006814f086c053822b0116023c04680b5017a166c17d9655216502f6045808d044202f44cf8c8512ad02f6045808f0e1a02f49e34221811602344ca8c85129d02f641986d72be902d6053808b011e02d44d38a3712be545c3dd87e30b3620cc9e38a06816b029c115970d0de2022c047808d2caa254c85940a784560f2437880a707ee0b5436e80b5017a021c045808f011a02e433f82212caa4a84859909305ea42dc17f8425080a431a115c1c327dd06162da93ef024a14840c289431292242c044801112be4bec11685e70c920c3446d4185830a1eecb0c418587e220b41158185132a26442b4899a8457022c047891d1226) (q (ReplayFast.packedGroup 6 0x14c00880151146011433e83750a3a3602022c04d0022588400a86f91146384c0d78d372a8e01147788069042e013c2f582210c5d014e33e8e1d007a337a027d54710ee217c0268bfb035e364462e8ceb0bd6284201ec2eb1c2500be81f83c70046005433e97d9035e00f402786c70d921b14a6381190c2a03bc8d080cb005e039439185ab2bee168ca98871f02de0f8cba9404fa07e008c33e97d9078e06bc0dd803d0e561cb434985d115a100f633e97d900460f1c0d781bb0a4a0f1c00a867d28521a843938c9300164be40ca81ff0b4e16ac2d886cb147205ba01ac0150022320200ac015173e425c50d8015830e02cc029867d00221b7cb8c9691018a00f429b97c3002e236424580a107b2005401a403d830e19f4008969101fa1a843468683026202cc36f804f2dd601ac36581af011e00f42b6404f8cfa032c0c380112d2203f407b80c901660ab4929813100a61b7c9de88dd009e122c3078c972c1a16142a593f107f20294300404f8cfa061c350868d0d26513c46e93bd0262014c12b80b300222a0439683fb2d2203f407b80c9018a1a0c15692532e32472436f86130d9617d409a83d904564ce40ce871f009e54ac25c83b702c601345c6804515da16f457841878166004415681338d3a040c3958729040e0cbc4f491490ba5005eb8c892f0bea005a027c9df01b22fac027808f035d005eb7580170c2504c638180b38dee014c37c80230d8a0c14008867d2e32185425680b3022d023e4ef8d6b0bd6023a08bc6f70de206bc37c83c729e603940048723022302ac0c240b38d8a0c1437b867d2e3212b430a81190c261bc402986f9004606bc8a497c3014200d412183c72a360f4c07240a18aee063a029c67d0b82078c242848300a61b1c36486c50c2a032c5ea80b3014216bc3d4951b277a0682059c67d0c2a00448d48186814319f402986c50c2a1bdc37c801103824d0c2e081e30d92032c5ea84850de21b1c24580b30dbe4ef402681af038204c4906961315020554050854f0222039464c955a822306bc2e0843b26e61cbc341811111d22c2c08b849b016d04460db804d1df20442050c7f70aa605b447984431c99014e33e85c10dbe014c2d7903d0cb5014e09984110dbe19f40f1848b00a6004424281b50262384c0e08133082e106c17f822d06c603f435086830b82067c90680b32c1a0b2cb75806b0bca480c0508038845b03f420b854f08762fa2099c1e3002204c4029848309161b7c395872d0d22174c102960d2dd617d41ec8133001904c604991490fe204c20dac149018a034c8a48cbd1d2905265aa86a10d261962029c4850cfa004436f86cb0d9e014c29d854b08c618540a493f1026206d41da919f045a10fc74a422d9e3e05b421d97870e5908ae02d960c83c719f430d86130d9617d443485548383036c06f84190d2610020a5d1d72cf20df2009c013256d04be23d82610cee04bc35b86b90c165634177414180220fbc9f8808902a100a660386810dbe31a45188e13002200a467a91af2bc236bc38581412f8602246bb8d71197505060d7823702a20f1c0e094f3029500a60088da3180e28c470981af18d205046cd8237005223146914141802236bc0a08d230182060c640414198d21c3c0088da30db6345c1fd83fd197628c4709822b035d00a663481291aee00a46038a310b0205046d48e13035e08dc1168d22828308ec6344029980e19fc6348a31002200c46d48d9b0cee00a40f187330b66348c8d7817d28e2048c4d894cd197614ac36383fd1366376a014c0311b3600446d48c0718d206946bb8533025211ec3cf814119ea46bc65d84212c121be401483c528c108ee11d8261170d08ee63489150ce236ba115cc69170e4f7caeb86831b5e08ac6d482610c9619c43d28eb515660d9c1578e0319e908ae5188011047617446498525045508ee00886f918d2366c0a88cf5037e08b46bb42379b3631a45c3823707f6105c2088cbb19ea05f43cb908d125108de6348b8714620a046d780631b52192c79983bf197508ce12e96d4845b31a433f859b15da368c36d8daf041e1c343398ac510ee20fc1fd885f0b76226c013422b8cfe32042cd97c307de196a10dc6192d91080e3758202841b106c95441818de240bc3468ace812f013404b806d02b240fc6dc852118e219fc60682651b7a083428e866f030231c433f8c0d04ca36f42f4963b0e36174c34c87290d8e25442a84181ac76366c10d8db50ace35f411481af04561a0c0c0422b8192036c638867f181a1c6c337822b0e521b1c37c855325c63302115cc71148a1c6c4f4872b0d8e2fda114c2f7205d086e38d80db148a251a106c8391af905660268097207e05646dc41819b7a19c46388b9104c2029c422884f10a21f4c3ab9275030233020f2d7d5295905ee6da817b1a4d060667d86f9069657620acca45101606bc6de86712c7631c43e188771096029c5c840978302025c81f8d56812f00440f28011041a025c0ac87030f8631c46da81af181a36f469385eb143635f440d878b044233ec131821b15e1088633a836b0fad086e0519578841b40fc52240978022056433e81c92fb240fc0d78b91078e025c66041fdae1a19f412997b506b21a820e4d70d0cfa337c0ba41818302060c00881c90262286c0fe80110e06072a0fec01103cb1b1437883050397) (ReplayFast.packedGroup 6 0xc3c1b0800d00221b14156809f005d003601c970d0d02337c0fe803527e2028403180cf01ba17440fd8205040e013c011800d014a0c3c03286c50d3a02ba032d70d00c6004436f97732342045c56e86d12b3226fc03285b8814b4fc4031932b207e28d2006c20501925c3434096e90c365c042f98b0527760744006403580720044340871f07ee07f401a96e90c361b2c362888d06120d8434e8073019e02ba039c2ad2b2600ba01ac6850d020bf405b85f101660294b868cdf01421b1403185f30d960044350872707ee1c7c01c8a8116ea16a4039939d077a00d205bc68105fa1a8405086df2ee602dc39186d0816f1a0417e80b300c6142c350826d01425c3400886df0d8e26fc6fa8add024e174c346829102a600d2059c0110d020bf4350872700c6142c050970d019e03442e9868d22920a4401a863d1145028600886cf01421c7c28580b3019e564a059c0a10d021b3430a82fd00221c7cbb997850d421c9c1e283f70072029405986cf06ee24cc54040b3ae1a1b3c008837d023a16a454040a5ae1a1a0410e829107ee00e4031801102ea40fc03ac02300e90286059803904a2028405286810d920ab43668615048e081425588c9032502ce366919f2ee50296366977301421a04364821d13f200e400880a502da005c0a591fd19010296b868681043a384c148806302ea40fc5048ad5078e044c0fd816a81431b241568011019e027e2e99149002240fc451403987de5c3403180110d021b7c10e81412bc2008c052809f0bca1b3436285f30be25bb434a82ad015e1a0c050872d084a289456a88c90cb203dc189830f04d650340598799207e00e41e38e0f01560022059c01116ee16e2050c3ef0022028204fc0a500c6050401180110166109404f8725055a174a04fc0630282008c05280b3084a1a0408c97730c2a1b7c10e83ef2e1a004481780b70e521a7404f82ff15aa03dc18783a90da226fc9c040b7a346045a059d7730d02185410e806300220f14059872f0e5a1a448d0811681670fbcb23868102325dcc30a8011239a049452b83e709020bccb4840a5814a1b7caf086cd0d8a02cca3985950e5902ce34086c507de1b34b7680af0eee17cc36580a9084a1c9c4648bf9033209ac31c40af8d421cac4f58728814b0504340821d2e1a0a3cbb980a50d1a1e0a052c68102820874b86828f07de5f0c0318011006b008c01a4075835e095ca7983c7001201d405280af191a2bdc669404f8df2013a057c27f06d22d743e68b50814b30a413f8b2c8143448c2e9407580ea06a2047c5d12bad022e69b8d13189e35ac672867303d901d60d7819104fe32441078abc80e33594bda801d246a076a035c5790ae635f2031c3f312e60044340806300d64aa40168183029101ae031841100e9018e4b98063082225cc03580110dbe41a434085c100c60704038922f100a223410d406b811600440e0835f12e601ac726820880d725cc00881c108362b546bc806b00221a04066408b8dbe022c834407592e6106420d8ad50dbe41a406080a900d601c61af8f0303a901aeb64922f08d9015e3cc801480a719ec02a403da07e013468e403786d217ac42082210a5e33ea001c0450006008c029803d002a004401ad03f078e363402b80088007481401a85250cfa14740018489015e165c01e91a1008a00dc0358053002200546c68075023606bc65e8fa100ae0024038940f011e02841128b0b11d2158405b40a186b6111c22589e5053501c6004821700d2046c3f880711de2023c0508b0b2266429cb7183cb22310286310856101c6301a047d0751e4e1884090907880eb013402b8179227640240049139098a158483b940f00e3056c0af88eb03a62b6202bc1af032209fc6c98cba806f005400884b3240a3202017c2ad01c2324c350832f0e55000e01e867d0c36482c30986c51c4e01ac336802f0cfa186c84b8613277a0f6402b86df0d961b1411582ad019630dc0228015002200dc001811f00e21cb415b820107d501c633e86130d8a00540178011006e011415686df0c361b2c1159097277a0f6402b8003023e28042f2825700d6014c01e842515aa0282001c26300ca000c03840658e5a3a5434d4037805e19f430d90970c264ef41ec80570dbe1b2c362822b019630dc0088bd5006e052403283f5125a074c5a08d2e80cb00dc33e861b0022425c30986c5007a4ef41ec80570dbe1b2c11582ad0bca095c0358053008a00540504037802200bc0e0867d186e186c0658bd5085a056430986c5055a165c84b93bd07b2015c01b86df0d9608ac2f2825700d6014c01e8045002a149456a8e19197a04940ef81fb040a1cac0e986830d3a01d40328ac1156a2a5c83e8aea80eb235477e88eb002201d43818e070236069a032c70d14fe176447488e101ce084c42d879300ca491c0838879243e541436d808f15fd00be01e867d0c36482c30986c51c4e425c9de83d900ae1b7c365822b055a179412b806b00a6011400a8011005e04dc33680a10a4a04b42e240a19ac2494c4ef81b713761a8446a8683014100be33e86130d8a0ab42cb803d008a00bc3818034814303645588ad31542023e13f86eb06d2579c3e787c910a61f541c9406b8cfa467c30986c50dbe186c30986cb2f5901168fe8044809f10a44b54045806a358c02287e9029e57642e88ad4808b)))) (q (q (ReplayFast.packedGroup 6 0x3bd476d82ab274e1d3c3e3889302be39ea075c39d291a4be2009c107015a1494290801f0e2a1a84075801302be39ca009c107015a1494290801f0e2a1a84075810f015a004c0af8e7c8027041c00f84b3015a004c0af8e6e802700fc0f980ed05560c6c9d380130e9e13f442a824902be5dbc73c410f8992057c73a40eb899212cc00f80eb021e600c75f802105564be403e8ed72f021d3a087c01f0e2e1c6437087150bae043c1d08059004a1d3409487950222056c714842f0d1238b401092f8815b041c00f8715015a3aec76881171ce2044c29285210bae04642648ecb0d423b4c087802105561d3c97c87c711263b2208cc0250dc2016476886df0dba3b342ad80e7043219dc0de4113820e1b7c3708112822f041c05681170dbe1b8408981f702021c5c35e87190e2a148411c81572c8600ba08bc01f0e321c542268e150202045c28e80e3044e111465e4117803e1c64461980e815b3b4472381070d7e1af436186dd0dc21b0408b8c8102e605c425980ad1c1a229c3a3876f189a397c1a8939725ca2a4a08bc6df0dc21484089c48d00a6130c76541078e2e1b743708def0226374c2af82191ba2045c64081070bc5045e10c8dd10dbe1b74370852101ce085c6f181651bae175c02c8da3025e17da08ac6e10dba1b7c246809b1bcd044e6f18def0e2e1b74370815f02b6375c2f18dd10bae086402c855b0a8e32046f584c91bcd04460f38a9c820f05946f1405f803e1b7c38c87150486017a07dc01f0366382c70082d71c11038e0808a4e81171424029932701dd021600f82a30542378202fcacd04e1012e02f86df0dc26012023d273167d007e34e80470116014c36f86dd0096161c6f880fb05660214771801f095a2582025c04701161b7c36e84f301c637c408d804b04e22c6c6ec40e381f6580a023c107008e022c36f86bf0d7a4cdc8bb85090066012c34e863f065a4a04aa183cd01c5041e045810380a61b7c37080ff891a3c32077c4c709863b8a04dc04d1299022e04580478e321b0cb7680910032025401590d52dce026c1df8019012a00ac04890d52dce1b7ca3c80470175039e3ed8ed481b31b7c36e86e1042e36344d482610fb636a2045c103009a022c073804d01b21b7c36e8715009609c458d8e8d01de0374071880b0dba1c540d797d9125503be35e8715005d039e02680d90dba2aec045804b2db64dac96284f3139a06ba045c04b0115038e38c83bf01760d741ab81ef043e113a06cc04d0dbe1af436187190dba1c5406c804b06c614841388ac316360ab4251802f197a02bc405872d0fce3a2411e91231c7e39fc1c581b081b3040c06c8abb0d7a038419783310e55036655d80df10dd02ee36f86dd04e202ea069c04d1635032e07f823881171b7c36e8b1c80a740fc026805280db1084aec8be70df2051a029c08b00a601b420584410116014c03680d3163d01b60d1806d17da344c0658c4f0db603640db825d1519032e045826300db032c045405380da328406c800917da313c02981b68117038c5f6808b001201b2045c0e317da33940698d57189e1aec00880631abe344c0458ad702fa083c51983fb01cb0034aeb408b8d76038c5f680630cfe0fdc006874b0115038e62786db05aa034c4fb80e3194201b47098015035e35ac05580371a85038e16a80e281a7313c0728ca101a62fb436d80d90cf621d41b48bed2c2a06aa072c0d301c7011403640d381a616c41fb8c3c81a7005c03640cb807201b2061c06901561c0a060c67f07ee547c17f40ab8de2013405080ab018231a42b48521189d030606980cb01421af49b186f10df2013401886f7035e030405b963b0a6602ac5f987c913462bf448d80c281a71bc402686f7035e030405b80a1006258ec2998b1b01962fcc3e495e681971bc437c804d014202ac65d85690a423282060c011014102ae0508011014200c437886f90dee01340d7853318ba32bc6c580ab16f502de2f385eb1b9502ce8cb8dca81570f5438881f48143013437880690de21be405080a58012000a050c70b0de2363437b81af042e3b54130864b0ce2172204fcf11052d00b620897d51f1e08c47298411013e0fb4016409f88223e3c1188227046a5f5404f86c917aa201c72680e0813f10447c783ed2c521cac443814480eb227409d82dd2025019607b83f505125e6201ac411074652b40f28d38805312a434b841117ae3e3c0e28f3880471bac47a4017802200e4004800d2e1a018c34082d5205e1be4aeb872926fa254c66f81af00460fec21497d702ea00bc464834901fa03dc0808639061e5eec12b881313b24e5408a802909362c2c6f48fd916a22e5c0d48573002e0852011c011018a034c29480110122025400680232ee61b2c36287290d3a5eec2a888a2804712144514009801a5c34004902f0525002603183c7001200d4011800d002240bc0d78065015645840c2862322ee458c0f089e680cb00e4031800d205e004401a80a900e900d60318039078e008c006970d002214d4b7481af05261b2c36285f300121cb41db8e2703fe2fe4088400d913e00e40fe80350d02003403296e91d2e0c2c36282ad11910196006803527e21a0410e806501222b544574065801a0044032809f0a16174a04fc039006a4fc4050806300221b7c05485910da21be4378807480cb1a0401c81fd006a) (q (ReplayFast.packedGroup 6 0x416540f180020eba077c001026d03b60008ee881d7000432340d98002529205dc0012a4102b60008ac8812f0004621408b80023562042c00107c1020e000906880ff00043cd407d80024d8a03dc00108e101e600097ca80e70004950406b80025be2030c001234d017e0008720807f00043684025804a2abc61a89c318d1007e00093392615003e4bc84bb098e3e1a005d03f009a025c007800b003e36d43cc806a803f000400793630015003e638800f1b7219dc0058c0d04ca007c48a826319f5007e606803f19f631c4007801e807f2914005803f009702ac2da8904807f260c005400f801e00e401f8cfb18e2003c0058063001a0024693874b0a59003e000800b0cfa5b141998cfb001e06bc29a8257122a31c2007c00b0096349c80a8d7d0db2303402280ab18e2003c660404b808a012a02ac6790bb9012e6388cfb06d6303466083fd086a2e42005c00b00220134025903f1b71012e026804b207e31c2025c04d009640fc5c8404b809640fc0268a451362002a025d03f0dae01346608ccd23c60134025963b10e1012e026903f001619dc0088db8806f0004af0400ba07e002c01b804d1a4d00de01b804d1b6900de02a804d15e200dc67d800b0f8658ec6de8039181a19d40254055809a58ec6dc8dbd0f862bc43388ac507f60f1404b873b035d012eb63817a806f595c01b8257009a245401fc6731b7900de086803f006e24546dc86711b7900fe0868143006f072c019c0170029002e005804d0065002e1e0800a806700dc019805d001500de019873f001500ce0058b1f19f630346388b9104ba0ccc48a401f83d636e2007c0371b79002e007800b003e0aec65f811b0755007e007800b240a33046dc87c3172236f466691e30e1619c4438401d8fb206ba007c00b009a0004902801100c6303433e8cc10666004c2dc903d179e003a009c0630029003e02a8b90801748140268c708003004c000801d0016003c38a871902ce058438b86891ca227f477a40018016003c01986df00021af400e81690e2e178c6f9804d0d7e1b7437084cd0c8606bc073864b1b190076005800f0e2a1c6401986df04e201449d48167003e076c0b080f128f205a46f980010d7a1b0c4fa83bd003900ce0198219007e048c000800f001605841348521135100fe00084cd001500ce026800f0016007c38b86df0e321b7438a81671c4638a434482a7173a180c8cf8e2e8003002c00f87190e2a00cc75b80008067602c0054001801622b4005800f02ce00cc029804d0e2e1c6436e86e103ba012c000803f1cd238040d68cc70431000600f8e231c520b84000404b80a61b743708bfb0ad2301a019c00f02d2002a00ec00b0106003c0b0801f0e321b7451a88bb00c1003e0078ed3003e3aec00586dd0dc2363406c82a103d23a12007c6df0dba1b8429080531da61234765811b08e9002e025808b001e1afc35e801d0c8612cc00585bb003e1c5c36187190dba1b8436085250a42226401983e5009a1cac02f81af08f21a0c3498c930b5227e4027809708a201cc51e83b280e700cc35e86dd001e1afc00e8643009a06bc76c8ea10c4a3b7202fc0330016022c29088990a4a1af439584d92a5d00ce005808b0a422264292850b0096007c38b86df0d7a1c6436e87150d82081c5b18ae1145a174c02685a92a3600cc1e38acd0175012e00582010116004c0498b66803b1b8404585210016007c35e87190dba1c54025804d1132202c14b917d003a090c18592af01f63b92025c01f0e2a1a84045852500161b0c19d87270096025412581251111012e005808b0a4a1c9c19d801f0dbe1b0c38c86dd0e2a017c1f1830b0096008403f89f9024a2c6c0a68e691caa3a0c7408e89085e3352025ce93007f1b7c36e80d2801f007c007800b01161af436186dd0dc21c543508df10a4201cc3938dd31bca03ac6ee83bd010a0e2c579400f8016022c259801f0e2a01cc26486a10e4e003c76b8ebf1c96600c076804b00423e5c03e8ea30e9e0cec3e389f9112639d2007c01f0e2a1a8403c8ec5001e0aa41518e8309ee3a62007c0730116007c03c8e4500161c5435087271d7a00fc259807b0e8e1dbc91880eb1d324e64007824080f300fc005808b003e1c543508727096603b402580ad00f1012e155804a815b1d3c03980ad01d7007c38a823d0d4102b63e3801f0e2a1a840458525001602b47548ea10042224c0758e6a815b00fc04584b3003e1b7c5ca82d5015a00ac00c82771e1d02b63e380ed06320d5421686c30d7a0ef400f87150d42022c292800b015a224c7cb8e3d01d707ec64940ad8dba0f1c76440738016081404587170d7a1c5436085250a4201ca045c08b02060452045c08b0229002e36f86e1020e002c02980ff0016014c083978f01dd012e14f82a51d5213dc749400b8016148408384d1003e1b74370804b1b1a036474182ab1d25004e00f87150d41002e2598107003e1c5426486a1002602b419e800b1c96600c7708ebf03e200842af80ed05562b5450f81ff0216398a005c5210dbe1b74370800b1dea3944073855f08f601346bb400b803e1c54350833d0d82147429085250e2e00840058ad503fe16948e980eb1d8639147378e5d1d82157c2eb8afa81d70aac37085210dba3632056c6bd0e59004e00f87150d42132429280ad020e03ac0098ec31dc2) (ReplayFast.packedGroup 6 0x4e0268009003a34d4009804d1b6e0044004c04d00462e8c05880571b8e02d4026801d1a6a1b4c0048a7d00ce343407a8cd303ea06bc014809680cf0134018800b00122c0c36983c924ea05f43e787c910d6212c8f6809d07f6029c2dd8407035d015e0268ba30162008c00e8d350da6002458185d5018600cc02b8d0d24ea1f3c3e4884b24c2029c0d787810dee40bc1e28cd307f65e0c0bb817d001616bc29b85a9021a157202bc04d003a34d4369800908220f1401681af255207d40428cd280670134776401d809a002458180571b8e083c019801d08420f140d78065183a011401187671745019637c84212bae0d2c1e2837307de51cc01c80372a46022407f819c80af00cc00e842106e61be40048031078a015c0e18e0280af01343698033003a10841e281af0022008c37c8a0127be1a0c6d7800914fa307403682030e3e251c029401d809a1b4c0048b0319a600746c888ff13461f4441080571b8e00c40059711009a004423d802280af00742ea80c2803b01343698cd306d200cc02b8dc700ca36bc3778037009a36bc0048b030da61b6c2d7800b2c7614c400b80231dda2b141ff801c80cb01343698c1d002a01341b480231586015413295e90d5e58ec3e7884b0c1611cc9fc4057809a16cc0198011011601346698011004600c4b1d86d30db61c4c3e9956c8067013402b80330022371a019c04d006655046c8403380ae0024026803280af013402b8dc7009a00c40058daf0a6202d40268009160600c40058d0d02fa1b4c1b58d370db6045c3ae92610b76256c1e8874b19a5015e02b804d0da60024581820f1a1a1b6c6698eed12c9015e02686d300122c0c2ea80c31a6e1b6c02b83fb00c9015e0268daf1a1a002458186d30db6575c2dd865b1dda0eb40054009809a1b4c0418d371a1a0dac04380571a6a0024033802300aa30743cc80688013013402b8d350da6020c686836b076602b400480a2815b013402b8d350da6020c686836b1a6e008c02a8c1d1dda14b2051cc1d086a2e8a02bc0570f32013402b8227010e020c0d28a7d015619fc06c835f2552047c0e08ae1018248bc4634057809a015c6c880871405015e0269621183a1b4c0418d0d00ae04fc0114087802201340418d0d0da601f460e802304ca49d43e98d37010d020e04185b5006e01340418a7d014610942118a0b084610941f885ed0d9229e2051c0830022013408a800b010636bc2988c1d0b6a58ec3698a7d00460f140d780b7148e334c37c8d630421020e4c5806880cf020c0268d0d0022019c1fd80e50089020e041804d1dda05040474083809a2284b1d800b07e2582c0bb84210da61be408b91ed009a1cb42c48dae80cf01346e3804d14fa020c04787991dda364470981c900cd023e02680451585020e02686d30a5a245460e804504ca008a03dc3a7011e0382037c60d155d012e378870903020f14817868d06720e6c03c80ad0cc2145403d4023ab62012c6e1802301ce002c6d485310b7a02ca032ceed1589008e6d480650096370cad880831a121c3c0118da518fe34c4776896500de333a041c0231a62012c6e1806515fa31fc6e595b11dda1c2c56283fb1b4a03cc01b80831832048c05140838aa629bc29586c70226002a032cd8b2b36012e0258afd00ca31fc018800b010634246c5852f025202ac3868dcb1dda044c5f8811080cb372c0328d090062002c6d485310b661c3463f8a6b136224144f18ccf0dc61bdc09181af0bd61e8a032c04b15fa00c40058da90a6256c45af404b834a012c077879c809729ac02580651a11028e05e82e72c01020e63f8d8b015606fa011c0231586020c684863b0176028c57e40bb80460352051cc7f06d630645ce8b172c2a1f3c3dc890c8107008c60c842d14d6104407a83c5005a02ec66781af295a2bf472094fb01462e7458b8271154d008e1af8023005a52b2011c05d199e31fc684808314d6372c6d48823035e17ac0798d8b0156008c07687c91ee103ce6d485af0b66002c6e185bd023103b60ea82af100a0dac387895301da0b0c29588110fbe0f3c1fd92a90e561cb40798144823f087c106411b88223dca08ccdcb1b5214c4ad8919681cf069406c80e7022b00c403f40e781ce3422077c79915f902f617295770f0e1e2c8f187f9070a06e421c408b806e2b0a033c57300a501966c585d5017a02ac1e480ef1a6201f4045866f001601942dd806680cb08bc2da872d055a019465e4067845e0fd42da806702ee5e640ec92ae81df10b4077807d022903be03e8c7f18322a546e540e7958631fc58b891481ab10b405dcd3107ea29ac06a822f01760c7c07780e71a1103be2088e492959039e69883f501aa02ec18f803118fe372c60c83c907220d8c48083fb152903566e58dc304c6342431d8da901aa1c6c0738c7f07ea30641138139173a075c0bb823281ab31fc6e585c101de02ac0058ef30b7a55fc06a88350d061f9479e872a822f1b6c4454115958634c41fe8ccf0df20fec1e4872b0d0656c41e28dcb0c7627cc0d74113878a1cb439581af0b761a0c51e40d9902619fc06c41118842333a037c06f1a1251c44488123106629bc78985bd0015043e38d8c60813f40fc0268d228003000404f406d800201b2086c0010279010e0008042821700045444107800227c2081c001151d03fe0008aca81f7))) (q (q (ReplayFast.packedGroup 6 0xaca88402dac26133426784250192036c06787ef09ca00ac016872d024a0fac0408bb8805b1b1c2a880a08057004c0f280db27ba0b341bc804f01a60f1c8a580ef2209003e008800f01a2037c3498a01084647c436280a10e5e174c00985af26ca00b401b830500561a4c211872f23e2358c008832b017e09c406983c7050a4c22015ca01002202843498423067e0b243f5400f800a00440158ad500a600c433f8039006e003cb4886a101ee1a0c7a6810f055e095c81f81110026008c3248eb4801f277434e8a83001e1cba016c411005a52b472689c8806340fc0184019833a460c08e8018806300ac56a8053000a044400980030046192406995ba8057004404980950122031401087e9023600a41318239207e004c04580d5017602cc06180bd0e1619d41b491bf041e42547f6402980720fbc745401d811a1392003d03f000d00662fd803e8013099493a87cf0f92217c930836b018d001e05280050222008cad886770012034c003801904c2028c05380ad0e1e035a00cc007002201a4041805700ce25941fe852d022900260118677000a0444ad880090f9e478c42594050c961fec0414009804619dc00281110bce002403480a70c9620ea004c023003233340044019804619dc00281110bce0064303884b2a26020a00cc0050222192c93a8082801349d404340058d1a00741e280050c1208a434b8ad5082e104437b902f051a1a1c2858455159e040c3308078800b1a3400e8f91083a0024015801904ee00840488095003a1bdc00287030115002600e86f7078a08a413880290e12034c0188ad514020ce419a914b21de002403682b5010500c601480530e12034c0118271003a40bc00896ab26ca03dc7f991090cae01b408682cf00e900a61e286f7205e1a34014804b078e0e6c567402996c63c1a00ec6f70e060d041e283fb003a035400986db0e1619cc3049199016500761e289eb205d006e010867f0cfa40fc009802301ca56ea008d03f0026006c018800b207e0044290802300a611dc069942f003a213200dc031001640fc00984dd0022008c2908053003611dc53a8a708037044400880231e52014a007c00f000e19fc1f7803d0052004c01c842508421e64028830b062230449818e1f003600ea028c3ef0cfe5f0c3cc802304ae014436786c906f601cc23980f10aa901461f7805880530fbc33f803d00520c2c1b08e9700be01aa014c03d00be003c1fd800704ae109421080a1002600e4019870b00520fbc003867f00de2b6c0aa810b04ea0f1c02d805102d501be1bd818c8053008caa38839005101660cd83e8805300a402c406b884a0284017403d80d60d841ed83ef007a014c28e8a24807b004c01c802308ee29c42598a750b0d00a601e8ac5005101ae03580530072008c23b806f00260cd404a805f07de19fc03e84252f86028407b82fe80fb19fc189825700e717a4338870b182d01be009806b0072008c2f48053055e0fbc33f800b02ba11dc039885d0132212403740738bd219c426e815d08ee125a035c0130072008c2f486712b620f7c19a8095055e004c5ef8a270d0616fc29289e9150a018626e800a80bf017c030867f00d60fbc773851327a5018602f867f07de03ac00580110046326c01b818b055e004c290809b0b7e1a0cb4d801d10c1017e00883ef084a01cc74588c8801f0fec33f81f9001e017c1f7807d00c20fbc1a0820b000e032c4c5803901720364019883d016200f42b3809e80fb0fbc1ac8361000e035407080730196262c10b4073ae52326c055405f801e0d840fc800728561be402f80112e52008c00988c9117e0354042807192b2025a02fc00703f2003ca1586f906c20d0410583fb0cfe032c1fb879900e6017c06a802e80bf1be4003867f00be02cc017405f8cfe10dc3fa80f50fba1f2c93a85452675003e066800f000e01c402f812b02ca1b1ca6680aa80bf003c1ca839f00e2017c0b4807d0cfe0404290851f149e014c6b2828d020e48e43a140cd8842001c1e3800e80fb0044038c1f9000e01c2007c1f9000e003c038c1010472017e1fb8ff50e861072007c00f01f2148428f80e30ec60c244679302801f19fc290851f0d42014c3a18e05001d001e33f83f3000e01f44b9835f2ea24f4c28f8527066e0384111810900e1007640c81c6800f017c03180070136008c1af867f002600742f49751019a5a4434182af01ee199c718880480bf0fcc64d805f000e0d7c33f8411019a5a4442b80f71009017e954800704620d7c33f9690806b172448a864b0105001eba883f312e60d7c33f851d0a4a343c9548007151601c41628034800f0fcc02f8007039a34e4bdd406f820a0c4a026c04d00dd008e0268022822701340894025809a0092023c04d008d02de02680b6802f013400b4115809a06a2020c04d0081044602681ae821b013477c40ff809a5ad207ac04d1de103ce026853281df013445940ed809a2b0a073c04d1025039602697aa81b30134b1d40d5809a25c2061c04d131102f602688d28177013452d40b5809a28c2059c04d13a902c60268d2c815b013461f40a7809a30d2051c04d185102760268b96812f0134484408b809a24ea044c04d17a1021e0268c8c810b01344dc4083809a2d42036c04d163101a60268b2c80cf01345ae4057809a2cfa014c04d15c5007602680631dd9) (ReplayFast.packedGroup 5 0x11400695d707f6005400880d4802b00040038045001a575c2148d630cfa094c00786f90182005a008cff50d4e02140bf80e6801f000c0058001000e1be40028341001e40fc022800d00c60ab4088801306c2575c2f583fb074e02cc04280d5016a10c429886eb04fa1fca007c001000e1be438280110006002c3868001000e001408880130046023c0698035001e56ea008c0110006002c00080070df20d84156903f002603cc00a83a70225004600c8001000e1be4008805d0f320d0400180050e0a002c08880232b62004c338801d0c96006c5de401d8ce21c34add804d112220cc012862d0037019c04e838f010500660008007207e023c01180050222000c005870d01a600d4024800f8c9601a2001c0030a6e16bc00783bb0aa1003e00080070006452400c80c90b5e0ee2001c00f0cfa0004003801b00320014292800280331be43bb8d6300f5003e0008007001e40fc02280a9002d003e00080070df2003c382801580420214009802300e20352007c001000e1be43bb8d63000a003caeb85d115aa000c017400f8002001c00283a716c6000e07e805322ee12343364001800a00440018001001e1be46b1804508420dccaec8e3504c60d2c00c859d01f5003e0018005001e280414a400f800600148be86c9001e1c7432e400f80060014bec4001800619fc10e80010d8e1be40214001800219fc10e802907de000c00280af00ca1a748be93430615000601b8003000a00442d8898b015605440004003800a0044007842500060fbc01c8015149601fc4c5818906ce1b241b989a107ce1cac1578683207e004c005870d0222008c05b81cf01e65524b4d401580060fbc007842501ba004400a801d0d3a04cc39786c9224500761f7867f084a00e406480050d42359434182af003e54cc00e401f8d0600143918703003b044400995b1016e00cc5ef40158022003c2128003006e02ac39685d10b71000e81f8003000a003c0168031084a0074015871f0022098c3f780150e460d2c0e780c9019e036c09281fb0b76002c08880130bd61c2c01195b101da034c01d93dd115209cc1f58e2714ba1b3c1b3805b003e03ccadd86ad12f6010200ac0130e160044aec872d0142005407680d304e200ee074803a8057004c385842501b62484015820123be4f74aec80e92dd603b4069803b808e01a2018c4250192036c067872f051a0494490402d801e109434e872f0d3e033c05786c90192036c016401d801e109406480db019e007434f869d015e1cbc364802d824a0fac8ea8076803b40fc00e402b884a036c49082012a210076001800f0022109406d802d0e3e007449081970402)) (q (ReplayFast.packedGroup 2 0x400386f9000a0444009800d004656c4338800f002200240448055022e1ae442c802717ea465a004c001000e1be4009800d0046003c00880090ce200140888ab300d90046001800b001e000407f800d00263e4c011400f801e19fc35086830026003401182b900060184009400d801e000c0058001000e) (ReplayFast.packedGroup 0 0x80070df21c14001800b0e1a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42203 : (runProg 6 (evenMask 217) (s42203,get4 s42203 0) p42203).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h38 h44 h46 h64 h76 h84 h90 h102 h104 h107 h116 h117 h120 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s42203 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3633,(R Z6961 u28 28),(R u1 Z4 1)⟩,⟨(R u71 Z746 71),Z4562,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1565,(R Z5279 u107 107),Z1565,Z1565⟩,⟨Z2570,Z6046,Z2570,Z2570⟩⟩,⟨⟨(R u76 Z182 76),Z3861,(R Z7254 u28 28),(R u76 Z182 76)⟩,⟨Z938,(R Z4906 u84 84),Z938,Z938⟩,⟨Z1741,(R (R Z5408 u90 90) u117 117),Z1741,Z1741⟩,⟨(R u126 Z2816 126),Z6354,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4172 u84 84),Z7521,(R u104 (R u71 Z369 71) 104)⟩,⟨Z1115,Z5049,Z1115,Z1115⟩,⟨(R u7 Z1995 7),(R Z5568 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6719,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z621,Z4352,Z621,Z621⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5159 u84 84) u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2295,Z5769,Z2295,Z2295⟩,⟨Z3446,Z6833,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3713,(R Z7025 u116 116),(R u65 Z24 65)⟩,⟨(R u76 Z791 76),(R Z4598 u107 107),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u127 Z1592 127),(R Z5317 u90 90),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2619,Z6110,Z2619,Z2619⟩⟩,⟨⟨(R u38 Z266 38),Z3947,Z7321,(R u38 Z266 38)⟩,⟨Z977,(R Z4940 u90 90),Z977,Z977⟩,⟨Z1789,Z5452,Z1789,Z1789⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6414,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨Z436,(R Z4218 u107 107),Z7581,Z436⟩,⟨(R u7 Z1143 7),(R (R Z5076 u84 84) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 (R u104 Z2073 104) 120),(R (R Z5621 u107 107) u117 117),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z6748,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨Z650,Z4392,Z650,Z650⟩,⟨Z1375,(R Z5185 u84 84),Z1375,Z1375⟩,⟨Z2339,(R (R Z5798 u107 107) u117 117),Z2339,Z2339⟩,⟨Z3505,Z6868,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3762,Z7073,(R u1 Z40 1)⟩,⟨(R u1 Z823 1),Z4642,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1637,(R Z5353 u90 90),Z1637,Z1637⟩,⟨(R Z2662 u116 116),Z6182,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4094,(R Z7356 u28 28),(R u7 Z316 7)⟩,⟨Z1049,(R Z4970 u107 107),Z1049,Z1049⟩,⟨(R u44 Z1832 44),Z5486,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u121 Z2952 121),Z6510,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z493,(R Z4262 u90 90),Z7637,Z493⟩,⟨Z1182,(R Z5102 u84 84),Z1182,Z1182⟩,⟨(R Z2131 u107 107),(R Z5668 u117 117),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3333,Z6780,Z3333,Z3333⟩⟩,⟨⟨Z686,Z4440,Z686,Z686⟩,⟨Z1427,Z5215,Z1427,Z1427⟩,⟨(R Z2426 u63 63),(R Z5839 u117 117),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3546,(R Z6899 u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z88,Z3808,Z7173,Z88⟩,⟨Z879,Z4676,Z879,Z879⟩,⟨(R u65 Z1692 65),(R (R Z5383 u90 90) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2729,Z6258,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z333 71),(R Z4132 u84 84),Z7490,(R u71 Z333 71)⟩,⟨Z1088,(R Z5017 u117 117),Z1088,Z1088⟩,⟨(R Z1919 u102 102),Z5527,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6618,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4292 u90 90),(R (R Z7766 u28 28) u116 116),(R u76 Z580 76)⟩,⟨(R u120 Z1224 120),(R (R Z5129 u84 84) u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u44 Z2198 44),Z5693,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3385,(R Z6808 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z707 7),Z4484,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1490,(R Z5249 u107 107),Z1490,Z1490⟩,⟨(R u104 Z2495 104),Z5986,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3594,Z6934,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3647,(R Z6969 u116 116),(R u1 Z12 1)⟩,⟨Z754,Z4568,Z754,Z754⟩,⟨(R Z1579 u63 63),Z5285,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2584,Z6054,Z2584,Z2584⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3868,Z7295,(R u7 (R u1 Z195 1) 7)⟩,⟨Z943,(R Z4913 u84 84),Z943,Z943⟩,⟨Z1754,Z5424,Z1754,Z1754⟩,⟨(R (R Z2850 u56 56) u63 63),Z6366,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4184 u84 84),(R (R Z7529 u28 28) u116 116),(R u1 Z392 1)⟩,⟨Z1123,(R Z5059 u84 84),Z1123,Z1123⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5575,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R (R Z3121 u108 108) u116 116),Z6724,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z628,Z4364,Z628,Z628⟩,⟨Z1352,(R Z5165 u84 84),Z1352,Z1352⟩,⟨(R Z2318 u46 46),(R Z5775 u117 117),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3455,(R Z6842 u28 28),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3729,Z7054,(R u65 Z28 65)⟩,⟨(R u76 Z797 76),(R Z4604 u107 107),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u127 Z1598 127),(R Z5325 u90 90),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2634,Z6126,Z2634,Z2634⟩⟩,⟨⟨Z290,(R Z4052 u84 84),Z7326,Z290⟩,⟨Z986,(R Z4946 u90 90),Z986,Z986⟩,⟨(R Z1813 u107 107),Z5467,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u57 Z2939 57),(R Z6442 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z459,Z4226,(R Z7590 u28 28),Z459⟩,⟨(R u7 Z1149 7),(R (R Z5082 u84 84) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z5632,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z6752,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z654,Z4400,Z654,Z654⟩,⟨Z1379,(R Z5196 u90 90),Z1379,Z1379⟩,⟨(R Z2346 u125 125),(R Z5805 u107 107),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3519,Z6885,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3778,Z7082,(R u1 Z44 1)⟩,⟨(R u65 Z847 65),Z4650,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1644,(R Z5357 u90 90),Z1644,Z1644⟩,⟨Z2669,Z6198,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z320 71),Z4103,Z7399,(R u71 Z320 71)⟩,⟨Z1060,Z4989,Z1060,Z1060⟩,⟨(R u104 Z1845 104),Z5492,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u121 Z2957 121),(R Z6534 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4267 u90 90),Z7654,(R Z518 u12 12)⟩,⟨Z1194,(R Z5108 u84 84),Z1194,Z1194⟩,⟨(R Z2161 u46 46),(R Z5674 u107 107),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3352,(R Z6791 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z691,Z4450,Z691,Z691⟩,⟨Z1447,(R Z5226 u107 107),Z1447,Z1447⟩,⟨Z2431,Z5855,Z2431,Z2431⟩,⟨Z3563,Z6905,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3823,Z7202,(R u7 (R u1 Z101 1) 7)⟩,⟨Z887,Z4687,Z887,Z887⟩,⟨(R u65 Z1700 65),(R (R Z5388 u90 90) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2743,Z6294,Z2743,Z2743⟩⟩,⟨⟨(R u7 Z337 7),(R Z4140 u84 84),Z7495,(R u7 Z337 7)⟩,⟨(R Z1097 u30 30),(R Z5024 u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1923 u117 117),(R Z5547 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z3022 57),(R Z6646 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z4299 u90 90) u117 117),Z7800,(R u76 Z589 76)⟩,⟨(R u57 Z1239 57),(R Z5133 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u44 Z2244 44),Z5700,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3412,Z6812,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z716 7),Z4492,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1498 u125 125),Z5253,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u57 Z2512 57),Z6001,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3608,Z6939,Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3663,(R Z6980 u116 116),(R u1 Z16 1)⟩,⟨Z778,(R Z4576 u117 117),Z778,Z778⟩,⟨(R u127 Z1583 127),(R Z5294 u117 117),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2605,Z6070,Z2605,Z2605⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3876,Z7300,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z966 u84 84),(R Z4919 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1761 u102 102),Z5441,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u127 (R u120 Z2859 120) 127),Z6390,(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨(R u65 Z418 65),Z4196,(R Z7566 u116 116),(R u65 Z418 65)⟩,⟨Z1127,(R Z5066 u84 84),Z1127,Z1127⟩,⟨(R u71 Z2018 71),Z5592,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z3181 62),Z6733,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z635,Z4375,Z635,Z635⟩,⟨(R Z1364 u28 28),(R Z5170 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2322,(R Z5784 u117 117),Z2322,Z2322⟩,⟨Z3470,Z6849,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3738,Z7059,(R u65 Z32 65)⟩,⟨(R u76 Z801 76),(R Z4616 u107 107),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5334 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2652,Z6142,Z2652,Z2652⟩⟩,⟨⟨(R Z297 u102 102),Z4064,Z7334,(R Z297 u102 102)⟩,⟨Z1024,Z4954,Z1024,Z1024⟩,⟨(R Z1817 u107 107),(R Z5473 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2943 57),Z6462,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u76 Z467 76),Z4235,(R Z7596 u28 28),(R u76 Z467 76)⟩,⟨(R u71 Z1165 71),(R Z5090 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2095 57),Z5641,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3317,(R Z6762 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4406 u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1387,(R Z5202 u90 90),Z1387,Z1387⟩,⟨(R u126 Z2384 126),Z5817,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3525,Z6889,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3784,(R Z7097 u28 28),(R u65 Z64 65)⟩,⟨(R u65 Z854 65),(R Z4658 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1656 u128 128),(R (R Z5373 u90 90) u107 107),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2676,(R Z6226 u116 116),Z2676,Z2676⟩⟩,⟨⟨(R u71 Z325 71),Z4115,Z7416,(R u71 Z325 71)⟩,⟨(R Z1074 u117 117),Z4996,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5501,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6558 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4276 u90 90),(R Z7732 u116 116),(R u76 Z525 76)⟩,⟨(R Z1205 u56 56),(R Z5113 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2183 u108 108),Z5681,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3359,(R Z6796 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z696,Z4462,Z696,Z696⟩,⟨(R Z1470 u30 30),Z5233,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u127 Z2443 127),Z5958,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3569,Z6921,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3833,(R Z7217 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4696 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1706,(R Z5395 u90 90),Z1706,Z1706⟩,⟨(R u62 Z2777 62),(R Z6310 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4154 u84 84) u107 107),Z7503,(R u71 Z361 71)⟩,⟨(R Z1102 u30 30),Z5034,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R (R u38 Z1945 38) u40 40) u46 46),(R Z5553 u107 107),(R (R (R u38 Z1945 38) u40 40) u46 46),(R (R (R u38 Z1945 38) u40 40) u46 46)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z6666 u116 116),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z4308 u90 90),Z7822,(R (R u76 Z596 76) u108 108)⟩,⟨(R u57 Z1254 57),(R Z5149 u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u44 Z2250 44),(R Z5755 u107 107),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3424,Z6818,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z723 7),(R Z4498 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1536 126),Z5269,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2535 121),(R Z6022 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3613,Z6947,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3677,(R Z6998 u28 28),(R u65 Z20 65)⟩,⟨(R u76 Z785 76),(R Z4590 u107 107),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u127 Z1588 127),Z5301,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2611,(R Z6094 u116 116),Z2611,Z2611⟩⟩,⟨⟨Z247,Z3881,Z7308,Z247⟩,⟨Z971,Z4931,Z971,Z971⟩,⟨Z1765,Z5447,Z1765,Z1765⟩,⟨(R u120 (R u104 Z2907 104) 120),Z6406,(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩⟩,⟨⟨(R u65 Z427 65),Z4206,Z7571,(R u65 Z427 65)⟩,⟨(R u7 Z1135 7),(R Z5071 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2023 71),Z5611,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3206 126),Z6740,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z644,(R Z4386 u107 107),Z644,Z644⟩,⟨Z1370,(R Z5178 u84 84),Z1370,Z1370⟩,⟨Z2330,(R (R Z5792 u107 107) u117 117),Z2330,Z2330⟩,⟨Z3498,(R Z6861 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3754,Z7068,(R u1 Z36 1)⟩,⟨Z808,Z4628,Z808,Z808⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5342 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2658,Z6166,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z305 7),Z4084,(R Z7351 u116 116),(R u7 Z305 7)⟩,⟨Z1041,Z4960,Z1041,Z1041⟩,⟨Z1822,(R (R Z5477 u107 107) u117 117),Z1822,Z1822⟩,⟨(R u57 Z2947 57),Z6490,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z479 76),Z4247,(R Z7616 u116 116),(R u76 Z479 76)⟩,⟨(R u71 Z1172 71),(R Z5096 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2117 121),Z5664,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3323,Z6767,Z3323,Z3323⟩⟩,⟨⟨Z680,Z4416,Z680,Z680⟩,⟨Z1391,Z5209,Z1391,Z1391⟩,⟨(R Z2396 u102 102),Z5826,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3531,Z6893,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3801,(R Z7126 u116 116),(R u65 Z68 65)⟩,⟨Z866,Z4667,Z866,Z866⟩,⟨(R u1 Z1663 1),(R Z5377 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2686,Z6245,Z2686,Z2686⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4126 u84 84) u90 90),(R Z7442 u116 116),(R u71 Z329 71)⟩,⟨Z1079,(R Z5012 u107 107),Z1079,Z1079⟩,⟨(R u38 Z1876 38),(R Z5523 u107 107),(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6574,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4284 u90 90),(R (R Z7752 u28 28) u116 116),(R u76 Z574 76)⟩,⟨(R u120 Z1212 120),(R Z5122 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2188 u108 108),Z5687,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3376,(R Z6804 u116 116),Z3376,Z3376⟩⟩,⟨⟨Z702,Z4474,Z702,Z702⟩,⟨Z1476,Z5242,Z1476,Z1476⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z5974,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3579,Z6925,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z164,Z3854,Z7226,Z164⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4714 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1726,(R Z5401 u90 90),Z1726,Z1726⟩,⟨(R u62 Z2790 62),Z6326,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4166 u84 84),Z7513,(R u71 Z365 71)⟩,⟨Z1109,Z5042,Z1109,Z1109⟩,⟨Z1977,(R Z5562 u117 117),Z1977,Z1977⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6713,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z602,(R Z4336 u107 107),Z602,Z602⟩,⟨(R u121 Z1279 121),(R (R Z5153 u84 84) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u44 Z2259 44),Z5761,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3430,(R Z6827 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z739 71),(R Z4554 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1547 u90 90),(R Z5273 u117 117),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u121 Z2548 121),Z6031,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3618,Z6956,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,Z6962,(R u1 Z5 1)⟩,⟨(R u71 Z748 71),Z4563,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1574,(R Z5280 u107 107),Z1574,Z1574⟩,⟨Z2576,Z6047,Z2576,Z2576⟩⟩,⟨⟨(R u76 Z185 76),Z3862,(R Z7276 u116 116),(R u76 Z185 76)⟩,⟨Z940,(R Z4907 u84 84),Z940,Z940⟩,⟨Z1746,(R Z5410 u90 90),Z1746,Z1746⟩,⟨Z2825,Z6358,Z2825,Z2825⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4176 u84 84) u117 117),(R Z7524 u28 28),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1118,(R Z5052 u117 117),Z1118,Z1118⟩,⟨(R u7 Z1996 7),Z5570,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),Z6720,(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z623,(R Z4356 u117 117),Z623,Z623⟩,⟨(R Z1312 u28 28),(R (R Z5160 u84 84) u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2310,(R Z5770 u117 117),Z2310,Z2310⟩,⟨Z3447,(R Z6837 u116 116),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3715,Z7026,(R u65 Z25 65)⟩,⟨Z794,(R Z4600 u107 107),Z794,Z794⟩,⟨(R u127 Z1594 127),(R (R Z5318 u90 90) u107 107),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2620,Z6114,Z2620,Z2620⟩⟩,⟨⟨(R u38 Z267 38),Z3955,(R Z7322 u28 28),(R u38 Z267 38)⟩,⟨Z980,(R Z4942 u90 90),Z980,Z980⟩,⟨Z1790,(R Z5464 u107 107),Z1790,Z1790⟩,⟨(R u57 Z2935 57),Z6418,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z440,(R Z4220 u107 107),(R Z7586 u116 116),Z440⟩,⟨(R u7 Z1145 7),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z2074 104),(R Z5623 u107 107),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u127 Z3254 127),Z6749,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z651,Z4394,Z651,Z651⟩,⟨Z1376,(R (R Z5188 u84 84) u117 117),Z1376,Z1376⟩,⟨(R Z2342 u125 125),(R Z5800 u107 107),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3506,(R Z6881 u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,Z7074,(R u1 Z41 1)⟩,⟨(R u65 Z840 65),Z4643,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1638,(R (R Z5354 u90 90) u107 107),Z1638,Z1638⟩,⟨(R Z2663 u116 116),Z6186,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4096,(R Z7359 u28 28),(R u7 Z317 7)⟩,⟨Z1050,Z4977,Z1050,Z1050⟩,⟨(R u44 Z1833 44),Z5488,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u121 Z2953 121),Z6522,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4263 u90 90),(R Z7641 u116 116),(R Z514 u12 12)⟩,⟨Z1184,(R Z5103 u84 84),Z1184,Z1184⟩,⟨Z2136,Z5670,Z2136,Z2136⟩,⟨Z3339,Z6781,Z3339,Z3339⟩⟩,⟨⟨Z687,Z4442,Z687,Z687⟩,⟨(R u76 Z1430 76),Z5216,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2427 u63 63),Z5841,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3547,Z6900,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3809,Z7174,(R u7 (R u1 Z89 1) 7)⟩,⟨Z881,(R Z4679 u117 117),Z881,Z881⟩,⟨(R u65 Z1694 65),(R (R Z5384 u90 90) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2735,Z6262,Z2735,Z2735⟩⟩,⟨⟨Z334,(R Z4134 u84 84),(R Z7491 u28 28),Z334⟩,⟨Z1089,Z5019,Z1089,Z1089⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5528 u117 117),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨Z3018,(R Z6622 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z583 76),(R Z4294 u90 90),(R Z7767 u28 28),(R u76 Z583 76)⟩,⟨(R u120 Z1228 120),(R Z5130 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2204,(R Z5694 u117 117),Z2204,Z2204⟩,⟨Z3386,Z6809,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z710 7),Z4488,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1495 u125 125),Z5250,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z5990 u28 28),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3595,(R Z6936 u28 28),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3649,(R Z6972 u28 28),(R u1 Z13 1)⟩,⟨Z758,Z4570,Z758,Z758⟩,⟨Z1580,(R Z5288 u117 117),Z1580,Z1580⟩,⟨Z2585,Z6058,Z2585,Z2585⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3873,(R Z7297 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z958,(R Z4915 u84 84),Z958,Z958⟩,⟨Z1758,Z5425,Z1758,Z1758⟩,⟨(R Z2851 u63 63),Z6370,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4191 u90 90),(R Z7530 u28 28),(R u1 Z398 1)⟩,⟨Z1124,(R Z5063 u84 84),Z1124,Z1124⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5579,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6729 u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z629,Z4370,Z629,Z629⟩,⟨Z1358,(R Z5166 u84 84),Z1358,Z1358⟩,⟨(R Z2319 u46 46),Z5777,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3456,(R Z6845 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3732,Z7055,(R u65 Z29 65)⟩,⟨Z798,(R (R Z4608 u107 107) u117 117),Z798,Z798⟩,⟨Z1600,(R Z5328 u90 90),Z1600,Z1600⟩,⟨Z2635,(R Z6130 u28 28),Z2635,Z2635⟩⟩,⟨⟨Z294,Z4056,Z7331,Z294⟩,⟨Z989,(R Z4947 u90 90),Z989,Z989⟩,⟨Z1814,Z5468,Z1814,Z1814⟩,⟨(R u57 Z2940 57),Z6446,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z461 u12 12),Z4228,(R Z7591 u28 28),(R Z461 u12 12)⟩,⟨(R u71 Z1158 71),(R (R Z5083 u84 84) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,(R Z5634 u117 117),Z2083,Z2083⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z6753,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z657,Z4402,Z657,Z657⟩,⟨Z1381,(R Z5198 u90 90),Z1381,Z1381⟩,⟨(R Z2347 u125 125),(R (R Z5807 u107 107) u117 117),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3521,Z6886,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3780,Z7084,(R u1 Z45 1)⟩,⟨(R u65 Z849 65),Z4651,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1649,(R Z5358 u90 90),Z1649,Z1649⟩,⟨Z2670,Z6202,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z321 71),Z4104,Z7411,(R u71 Z321 71)⟩,⟨Z1070,Z4992,Z1070,Z1070⟩,⟨Z1848,Z5494,Z1848,Z1848⟩,⟨(R u121 Z2961 121),(R Z6538 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z519,(R Z4268 u90 90),(R (R Z7695 u28 28) u116 116),Z519⟩,⟨Z1196,(R Z5109 u84 84),Z1196,Z1196⟩,⟨Z2167,(R Z5675 u107 107),Z2167,Z2167⟩,⟨Z3353,Z6793,Z3353,Z3353⟩⟩,⟨⟨Z692,Z4451,Z692,Z692⟩,⟨Z1461,Z5228,Z1461,Z1461⟩,⟨(R u127 Z2435 127),(R Z5858 u117 117),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3564,Z6918,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3824,Z7203,(R u71 (R u65 Z115 65) 71)⟩,⟨Z897,Z4688,Z897,Z897⟩,⟨(R u65 Z1701 65),(R Z5390 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2744,Z6298,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z339 7),(R Z4142 u84 84),(R Z7499 u116 116),(R u7 Z339 7)⟩,⟨(R Z1098 u30 30),(R (R Z5025 u107 107) u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u38 Z1931 38),Z5549,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u57 Z3032 57),Z6650,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4300 u90 90) u117 117),(R Z7801 u116 116),(R u76 Z593 76)⟩,⟨(R u57 Z1242 57),(R (R Z5134 u84 84) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u44 Z2245 44),(R Z5703 u117 117),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3413,Z6815,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z719 7),Z4494,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1499 u125 125),(R Z5254 u117 117),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u57 Z2518 57),Z6002,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3609,Z6940,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3671,(R Z6982 u28 28),(R u1 Z17 1)⟩,⟨(R Z779 u12 12),Z4582,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1584,Z5296,Z1584,Z1584⟩,⟨(R Z2607 u116 116),Z6074,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3877,Z7301,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z967 u84 84),Z4925,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1762,Z5444,Z1762,Z1762⟩,⟨(R u127 (R u120 Z2860 120) 127),(R Z6394 u116 116),(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨(R u65 Z421 65),Z4199,Z7567,(R u65 Z421 65)⟩,⟨Z1128,(R Z5067 u84 84),Z1128,Z1128⟩,⟨(R u71 Z2019 71),Z5596,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6734,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z637,Z4376,Z637,Z637⟩,⟨(R Z1365 u28 28),(R Z5172 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2323,(R Z5789 u107 107),Z2323,Z2323⟩,⟨Z3471,Z6850,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3739,Z7060,(R u65 Z33 65)⟩,⟨(R u76 Z802 76),Z4622,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5336 u90 90) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2655,Z6146,Z2655,Z2655⟩⟩,⟨⟨(R Z298 u102 102),Z4068,Z7337,(R Z298 u102 102)⟩,⟨Z1028,Z4956,Z1028,Z1028⟩,⟨Z1818,(R Z5474 u107 107),Z1818,Z1818⟩,⟨(R u57 Z2944 57),Z6466,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u76 Z470 76),Z4236,Z7598,(R u76 Z470 76)⟩,⟨(R u71 Z1167 71),(R Z5092 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2100 57),Z5645,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3318,Z6764,Z3318,Z3318⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4408 u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1388,(R Z5203 u90 90),Z1388,Z1388⟩,⟨(R u126 Z2386 126),(R Z5819 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3527,Z6890,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3789,Z7100,(R u65 Z65 65)⟩,⟨(R u65 Z856 65),(R Z4660 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1657 u128 128),(R Z5374 u90 90),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2680,Z6234,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z326 71),Z4116,Z7417,(R u71 Z326 71)⟩,⟨(R Z1075 u117 117),Z4997,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1871,(R Z5504 u117 117),Z1871,Z1871⟩,⟨Z2965,(R (R Z6562 u28 28) u116 116),Z2965,Z2965⟩⟩,⟨⟨Z531,(R (R Z4278 u90 90) u107 107),(R Z7734 u28 28),Z531⟩,⟨(R Z1206 u56 56),(R Z5115 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2185 u108 108),Z5682,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3372,Z6797,Z3372,Z3372⟩⟩,⟨⟨Z699,Z4463,Z699,Z699⟩,⟨(R Z1471 u30 30),Z5237,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2449 u107 107),Z5962,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3570,(R Z6922 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z141,Z3835,Z7218,Z141⟩,⟨(R Z913 u84 84),Z4702,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1712,(R Z5397 u90 90),Z1712,Z1712⟩,⟨(R u62 (R u38 Z2780 38) 62),Z6314,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4160 u84 84),Z7506,(R u71 Z362 71)⟩,⟨Z1103,Z5036,Z1103,Z1103⟩,⟨(R (R (R u38 Z1948 38) u40 40) u46 46),(R (R Z5555 u107 107) u117 117),(R (R (R u38 Z1948 38) u40 40) u46 46),(R (R (R u38 Z1948 38) u40 40) u46 46)⟩,⟨(R u121 Z3046 121),Z6670,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z4316,(R Z7830 u116 116),(R (R u76 Z597 76) u108 108)⟩,⟨(R u121 Z1274 121),(R Z5150 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u44 Z2253 44),(R Z5756 u107 107),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3425,(R Z6819 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z725 7),(R Z4500 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1541 126),Z5270,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2541 121),Z6026,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3614,(R Z6949 u28 28),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3679,(R (R Z6999 u28 28) u116 116),(R u65 Z21 65)⟩,⟨Z787,(R Z4592 u107 107),Z787,Z787⟩,⟨(R u127 Z1589 127),Z5305,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2612 u116 116),Z6098,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z261,Z3898,Z7309,Z261⟩,⟨Z973,Z4932,Z973,Z973⟩,⟨Z1773,Z5448,Z1773,Z1773⟩,⟨(R u120 Z2908 120),(R Z6409 u28 28),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u65 Z428 65),Z4208,Z7572,(R u65 Z428 65)⟩,⟨(R u7 Z1137 7),(R (R Z5073 u84 84) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z2061 104),(R Z5613 u117 117),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u126 Z3207 126),Z6741,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z646,(R Z4387 u107 107),Z646,Z646⟩,⟨Z1372,(R (R Z5179 u84 84) u117 117),Z1372,Z1372⟩,⟨Z2332,(R Z5794 u107 107),Z2332,Z2332⟩,⟨Z3500,Z6863,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,Z7069,(R u1 Z37 1)⟩,⟨Z811,Z4631,Z811,Z811⟩,⟨Z1633,(R Z5345 u90 90),Z1633,Z1633⟩,⟨Z2659,Z6170,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z306 7),(R Z4086 u107 107),(R Z7353 u28 28),(R u7 Z306 7)⟩,⟨Z1044,(R Z4962 u117 117),Z1044,Z1044⟩,⟨(R u44 Z1826 44),(R Z5479 u107 107),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u57 Z2948 57),(R Z6494 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u76 Z481 76),Z4248,(R Z7621 u116 116),(R u76 Z481 76)⟩,⟨(R u71 Z1174 71),(R Z5097 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2119 121),Z5665,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3324,Z6770,Z3324,Z3324⟩⟩,⟨⟨Z683,Z4422,Z683,Z683⟩,⟨Z1392,Z5210,Z1392,Z1392⟩,⟨Z2401,Z5830,Z2401,Z2401⟩,⟨Z3533,Z6894,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3803,Z7145,(R u65 Z69 65)⟩,⟨Z869,Z4668,Z869,Z869⟩,⟨(R u1 Z1666 1),(R (R Z5378 u90 90) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2687 u56 56),Z6246,(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4127 u84 84) u90 90),(R Z7450 u28 28),(R u71 Z330 71)⟩,⟨Z1082,Z5014,Z1082,Z1082⟩,⟨(R u38 Z1877 38),Z5524,(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6590,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4286 u90 90),(R Z7753 u28 28),(R u76 Z575 76)⟩,⟨(R u120 Z1217 120),(R (R Z5123 u84 84) u117 117),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u44 Z2194 44),Z5688,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3378,Z6805,Z3378,Z3378⟩⟩,⟨⟨Z703,Z4476,Z703,Z703⟩,⟨Z1484,(R Z5243 u117 117),Z1484,Z1484⟩,⟨(R u104 Z2482 104),Z5977,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3589,Z6926,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3858,(R Z7228 u28 28),(R Z165 u12 12)⟩,⟨Z919,(R Z4715 u117 117),Z919,Z919⟩,⟨(R u38 Z1729 38),(R Z5403 u90 90),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6338,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4167 u84 84),Z7515,(R u71 Z366 71)⟩,⟨Z1112,(R Z5043 u117 117),Z1112,Z1112⟩,⟨(R u7 Z1990 7),Z5564,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3059 121),Z6715,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z605,Z4340,Z605,Z605⟩,⟨(R u121 Z1280 121),(R Z5155 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 (R Z2264 u12 12) 44),(R Z5764 u117 117),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3441,(R Z6829 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z740 71),(R Z4556 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1553,Z5275,Z1553,Z1553⟩,⟨(R Z2556 u117 117),Z6034,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3619,(R Z6957 u116 116),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,Z6964,(R u1 Z6 1)⟩,⟨(R u71 Z749 71),Z4564,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1577 u63 63),(R (R Z5281 u107 107) u117 117),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2581,Z6049,Z2581,Z2581⟩⟩,⟨⟨(R Z190 u84 84),Z3864,Z7293,(R Z190 u84 84)⟩,⟨Z941,(R Z4909 u84 84),Z941,Z941⟩,⟨Z1752,(R (R Z5413 u90 90) u117 117),Z1752,Z1752⟩,⟨(R Z2848 u56 56),(R Z6362 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z387,(R Z4182 u84 84),(R Z7525 u28 28),Z387⟩,⟨Z1119,(R (R Z5057 u84 84) u90 90),Z1119,Z1119⟩,⟨(R u7 Z1997 7),Z5572,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6722,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z625,Z4362,Z625,Z625⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5161 u84 84) u107 107) u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2313,Z5772,Z2313,Z2313⟩,⟨Z3451,Z6838,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3725,Z7037,(R u65 Z26 65)⟩,⟨(R u76 Z795 76),(R Z4602 u107 107),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u127 Z1595 127),(R Z5320 u90 90),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2623,Z6118,Z2623,Z2623⟩⟩,⟨⟨Z268,Z3966,Z7323,Z268⟩,⟨Z982,(R (R Z4943 u90 90) u107 107),Z982,Z982⟩,⟨Z1791,Z5465,Z1791,Z1791⟩,⟨(R u57 Z2936 57),Z6422,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z447,Z4223,(R Z7588 u28 28),Z447⟩,⟨(R u7 Z1146 7),(R (R Z5080 u84 84) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u120 (R u104 Z2075 104) 120),(R Z5628 u117 117),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u127 Z3256 127),Z6750,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z652,Z4396,Z652,Z652⟩,⟨Z1377,(R Z5193 u90 90),Z1377,Z1377⟩,⟨(R Z2344 u125 125),(R Z5802 u107 107),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3509,(R Z6883 u116 116),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3775,Z7075,(R u1 Z42 1)⟩,⟨(R u65 Z843 65),Z4644,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1640,(R Z5355 u90 90),Z1640,Z1640⟩,⟨(R Z2664 u116 116),Z6190,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4100,(R Z7361 u28 28),(R u71 Z318 71)⟩,⟨Z1051,Z4984,Z1051,Z1051⟩,⟨Z1834,Z5489,Z1834,Z1834⟩,⟨(R u121 Z2955 121),(R Z6526 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4264 u90 90),(R Z7645 u28 28),(R Z515 u12 12)⟩,⟨Z1187,(R (R Z5106 u84 84) u107 107),Z1187,Z1187⟩,⟨(R u44 Z2140 44),(R Z5672 u107 107),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3341,Z6782,Z3341,Z3341⟩⟩,⟨⟨Z689,Z4446,Z689,Z689⟩,⟨(R u76 Z1439 76),(R Z5218 u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2429,Z5845,Z2429,Z2429⟩,⟨Z3548,Z6901,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3818,Z7176,(R u7 (R u1 Z99 1) 7)⟩,⟨Z882,(R Z4680 u117 117),Z882,Z882⟩,⟨(R u65 Z1695 65),(R (R Z5385 u90 90) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2740,Z6281,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z335 7),(R Z4136 u84 84),Z7492,(R u7 Z335 7)⟩,⟨Z1092,(R Z5022 u107 107),Z1092,Z1092⟩,⟨(R (R Z1921 u102 102) u117 117),Z5530,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u57 Z3020 57),Z6626,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4295 u90 90),(R (R Z7768 u28 28) u116 116),(R u76 Z584 76)⟩,⟨(R Z1229 u84 84),(R Z5131 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2207,Z5696,Z2207,Z2207⟩,⟨Z3388,Z6810,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z713 7),Z4490,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1496 u125 125),Z5251,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2507,Z5994,Z2507,Z2507⟩,⟨Z3596,Z6937,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3651,Z6973,(R u1 Z14 1)⟩,⟨Z761,Z4571,Z761,Z761⟩,⟨Z1581,Z5290,Z1581,Z1581⟩,⟨Z2586,(R Z6062 u28 28),Z2586,Z2586⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3874,Z7298,(R u7 (R u1 Z206 1) 7)⟩,⟨Z961,(R Z4916 u84 84),Z961,Z961⟩,⟨(R Z1759 u102 102),Z5429,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u127 (R u120 Z2856 120) 127),Z6374,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4192 u90 90),(R Z7544 u116 116),(R u1 Z404 1)⟩,⟨Z1125,(R (R Z5064 u84 84) u107 107),Z1125,Z1125⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5582 u117 117),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6731,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z631,Z4372,Z631,Z631⟩,⟨Z1359,(R Z5167 u84 84),Z1359,Z1359⟩,⟨(R Z2320 u46 46),(R Z5779 u117 117),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3458,(R (R Z6846 u28 28) u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3733,Z7056,(R u65 Z30 65)⟩,⟨Z799,(R Z4614 u107 107),Z799,Z799⟩,⟨Z1606,(R (R Z5331 u90 90) u107 107),Z1606,Z1606⟩,⟨Z2639,Z6134,Z2639,Z2639⟩⟩,⟨⟨(R Z295 u102 102),(R Z4060 u90 90),Z7332,(R Z295 u102 102)⟩,⟨(R Z996 u28 28),(R (R Z4948 u90 90) u117 117),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z1815 u107 107),(R Z5469 u117 117),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u57 Z2941 57),Z6450,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z462 u12 12),Z4232,(R Z7594 u28 28),(R Z462 u12 12)⟩,⟨(R u71 Z1161 71),(R (R Z5086 u84 84) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2086 57),Z5636,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z6755,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z663,Z4403,Z663,Z663⟩,⟨Z1384,(R (R Z5199 u90 90) u107 107),Z1384,Z1384⟩,⟨(R u126 Z2377 126),(R Z5809 u107 107),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3522,Z6887,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3782,Z7095,(R u65 Z62 65)⟩,⟨(R u65 Z851 65),Z4654,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1654 u128 128),(R (R Z5359 u90 90) u117 117),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2674,Z6206,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z322 71),(R Z4108 u117 117),Z7412,(R u71 Z322 71)⟩,⟨(R Z1072 u117 117),(R Z4993 u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u104 Z1851 104),(R Z5495 u117 117),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z2962 121),(R Z6542 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4274 u90 90),Z7712,(R u76 Z520 76)⟩,⟨Z1199,(R Z5110 u84 84),Z1199,Z1199⟩,⟨Z2171,(R (R Z5676 u107 107) u117 117),Z2171,Z2171⟩,⟨Z3355,Z6794,Z3355,Z3355⟩⟩,⟨⟨Z693,Z4452,Z693,Z693⟩,⟨Z1464,Z5229,Z1464,Z1464⟩,⟨(R u127 Z2437 127),(R Z5864 u117 117),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3566,Z6919,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3825,(R Z7213 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z909,(R Z4694 u117 117),Z909,Z909⟩,⟨(R u65 Z1703 65),(R Z5391 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2745,Z6302,Z2745,Z2745⟩⟩,⟨⟨(R u7 Z340 7),(R Z4150 u84 84),Z7501,(R u7 Z340 7)⟩,⟨(R Z1100 u30 30),(R Z5027 u107 107),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u38 Z1934 38),(R Z5551 u107 107),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u57 Z3033 57),Z6661,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R Z4306 u90 90),(R Z7815 u116 116),(R (R u76 Z594 76) u108 108)⟩,⟨(R u57 Z1244 57),(R Z5136 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u44 Z2247 44),(R Z5753 u107 107),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3415,(R Z6816 u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z720 7),Z4495,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1530 126),Z5256,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u57 Z2524 57),Z6006,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3610,(R Z6944 u116 116),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3674,Z6983,(R u1 Z18 1)⟩,⟨(R Z780 u12 12),Z4583,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1585,Z5298,Z1585,Z1585⟩,⟨(R Z2608 u116 116),Z6078,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3878,(R Z7305 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z968 u84 84),Z4927,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1763 u102 102),(R Z5445 u107 107),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u127 Z2868 127),Z6398,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u65 Z422 65),Z4200,(R Z7568 u28 28),(R u65 Z422 65)⟩,⟨Z1129,(R Z5068 u84 84),Z1129,Z1129⟩,⟨(R u71 Z2021 71),(R Z5608 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3204 126),Z6735,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z638,Z4383,Z638,Z638⟩,⟨Z1368,(R Z5173 u84 84),Z1368,Z1368⟩,⟨Z2325,(R Z5790 u107 107),Z2325,Z2325⟩,⟨Z3472,Z6856,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3741,Z7061,(R u65 Z34 65)⟩,⟨(R u76 Z803 76),Z4624,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5338 u90 90),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2656,Z6158,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z302 7),Z4072,(R Z7341 u116 116),(R u7 Z302 7)⟩,⟨Z1032,(R Z4957 u107 107),Z1032,Z1032⟩,⟨(R u44 Z1820 44),(R Z5475 u107 107),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u57 Z2945 57),Z6470,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z473,(R Z4239 u117 117),Z7599,Z473⟩,⟨(R u71 Z1169 71),(R (R Z5093 u84 84) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2102 57),(R Z5648 u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3319,Z6765,Z3319,Z3319⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4414,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1389,(R (R Z5204 u90 90) u117 117),Z1389,Z1389⟩,⟨(R u126 Z2390 126),Z5821,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3528,(R Z6891 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3799,Z7101,(R u65 Z66 65)⟩,⟨Z859,Z4665,Z859,Z859⟩,⟨(R Z1658 u128 128),(R Z5375 u90 90),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2681,Z6238,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z327 71),(R Z4122 u84 84),(R Z7421 u116 116),(R u71 Z327 71)⟩,⟨Z1076,(R Z4998 u117 117),Z1076,Z1076⟩,⟨(R u38 Z1873 38),Z5519,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6566 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4280 u90 90) u107 107),(R Z7745 u28 28),(R Z545 u107 107)⟩,⟨(R Z1207 u56 56),(R (R Z5118 u84 84) u107 107),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2186 u108 108),(R Z5683 u117 117),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3373,Z6799,Z3373,Z3373⟩⟩,⟨⟨Z700,Z4464,Z700,Z700⟩,⟨(R Z1472 u30 30),(R Z5238 u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2454,Z5966,Z2454,Z2454⟩,⟨Z3572,Z6923,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3837,Z7220,(R Z162 u12 12)⟩,⟨(R (R Z914 u84 84) u90 90),Z4703,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u38 Z1723 38),(R Z5398 u90 90),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u62 Z2781 62),Z6318,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4162 u84 84),(R Z7510 u116 116),(R u71 Z363 71)⟩,⟨Z1105,(R Z5038 u117 117),Z1105,Z1105⟩,⟨(R (R u38 Z1949 38) u46 46),(R Z5557 u107 107),(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u121 Z3048 121),(R Z6702 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z4322,(R Z7832 u116 116),(R (R u76 Z598 76) u108 108)⟩,⟨(R u121 Z1276 121),(R Z5151 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u44 Z2254 44),(R (R Z5757 u107 107) u117 117),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3427,Z6820,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z733 71),Z4506,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 Z1542 126),Z5271,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2542 121),Z6029,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3615,Z6950,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,Z7016,(R u65 Z22 65)⟩,⟨Z788,(R Z4594 u107 107),Z788,Z788⟩,⟨Z1590,(R Z5308 u117 117),Z1590,Z1590⟩,⟨Z2613,Z6102,Z2613,Z2613⟩⟩,⟨⟨(R u38 Z263 38),Z3914,Z7314,(R u38 Z263 38)⟩,⟨Z974,(R Z4933 u117 117),Z974,Z974⟩,⟨Z1787,Z5449,Z1787,Z1787⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z6410 u28 28),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R u65 Z430 65),Z4215,(R Z7576 u116 116),(R u65 Z430 65)⟩,⟨(R u7 Z1139 7),(R (R Z5074 u84 84) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z5615,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u126 Z3208 126),Z6745,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z647,(R Z4388 u107 107),Z647,Z647⟩,⟨Z1373,(R Z5181 u84 84),Z1373,Z1373⟩,⟨Z2334,(R Z5796 u107 107),Z2334,Z2334⟩,⟨Z3501,Z6866,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3757,Z7070,(R u1 Z38 1)⟩,⟨(R u1 Z814 1),Z4632,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1634,(R Z5346 u90 90),Z1634,Z1634⟩,⟨(R Z2660 u116 116),Z6174,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4088 u107 107),(R Z7354 u28 28),(R u7 Z308 7)⟩,⟨Z1046,Z4964,Z1046,Z1046⟩,⟨(R u44 Z1827 44),Z5481,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u121 Z2949 121),Z6498,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z484,(R Z4256 u90 90),Z7622,Z484⟩,⟨(R u71 Z1175 71),(R (R Z5098 u84 84) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2126 121),Z5666,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3326,Z6772,Z3326,Z3326⟩⟩,⟨⟨Z684,Z4430,Z684,Z684⟩,⟨Z1393,Z5212,Z1393,Z1393⟩,⟨Z2402,(R Z5833 u117 117),Z2402,Z2402⟩,⟨Z3534,Z6895,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3805,(R Z7156 u116 116),(R u65 Z70 65)⟩,⟨Z875,Z4674,Z875,Z875⟩,⟨(R u1 Z1672 1),(R Z5380 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2689 u56 56),Z6250,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4128 u84 84) u90 90),(R Z7472 u116 116),(R u71 Z331 71)⟩,⟨Z1083,Z5015,Z1083,Z1083⟩,⟨(R u38 Z1879 38),Z5525,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6594 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4288 u90 90),(R Z7756 u28 28),(R u76 Z577 76)⟩,⟨Z1222,(R Z5125 u84 84),Z1222,Z1222⟩,⟨(R u44 Z2195 44),(R Z5689 u117 117),(R u44 Z2195 44),(R u44 Z2195 44)⟩,⟨Z3382,Z6806,Z3382,Z3382⟩⟩,⟨⟨Z704,(R Z4478 u107 107),Z704,Z704⟩,⟨Z1485,Z5245,Z1485,Z1485⟩,⟨Z2484,Z5978,Z2484,Z2484⟩,⟨Z3591,Z6932,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3859,Z7232,(R Z166 u12 12)⟩,⟨Z924,(R Z4716 u117 117),Z924,Z924⟩,⟨Z1736,(R (R Z5404 u90 90) u117 117),Z1736,Z1736⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6342 u116 116),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4168 u84 84),Z7516,(R u104 (R u71 Z367 71) 104)⟩,⟨Z1113,Z5045,Z1113,Z1113⟩,⟨(R u7 Z1992 7),Z5566,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3071,Z6716,Z3071,Z3071⟩⟩,⟨⟨Z609,Z4342,Z609,Z609⟩,⟨(R Z1282 u90 90),(R (R Z5157 u84 84) u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u44 (R Z2266 u12 12) 44),Z5766,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3443,Z6830,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z742 71),Z4560,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1554,(R Z5277 u107 107),Z1554,Z1554⟩,⟨Z2560,Z6038,Z2560,Z2560⟩,⟨Z3620,Z6959,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3645,Z6965,(R u1 Z7 1)⟩,⟨(R u71 Z751 71),Z4567,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1578 u63 63),(R Z5283 u107 107),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2582,Z6050,Z2582,Z2582⟩⟩,⟨⟨Z194,Z3866,Z7294,Z194⟩,⟨Z942,(R (R Z4912 u84 84) u107 107),Z942,Z942⟩,⟨Z1753,Z5419,Z1753,Z1753⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z6363 u28 28),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4183 u84 84),(R Z7528 u28 28),(R u1 Z389 1)⟩,⟨Z1121,(R Z5058 u84 84),Z1121,Z1121⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5573 u117 117),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R (R Z3120 u108 108) u128 128),Z6723,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z626,Z4363,Z626,Z626⟩,⟨Z1341,(R (R Z5163 u84 84) u107 107),Z1341,Z1341⟩,⟨(R Z2316 u46 46),Z5774,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3454,(R Z6841 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3727,Z7039,(R u65 Z27 65)⟩,⟨(R u76 Z796 76),(R Z4603 u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u127 Z1597 127),(R Z5321 u90 90),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2632,Z6122,Z2632,Z2632⟩⟩,⟨⟨Z287,(R Z4050 u84 84),Z7325,Z287⟩,⟨Z983,(R Z4945 u90 90),Z983,Z983⟩,⟨Z1797,Z5466,Z1797,Z1797⟩,⟨(R u57 Z2938 57),Z6426,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z458,Z4224,(R Z7589 u28 28),Z458⟩,⟨(R u7 Z1148 7),(R (R Z5081 u84 84) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5630,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u127 Z3257 127),Z6751,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z653,Z4399,Z653,Z653⟩,⟨Z1378,(R Z5194 u90 90),Z1378,Z1378⟩,⟨(R Z2345 u125 125),(R (R Z5803 u107 107) u117 117),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3517,Z6884,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3776,Z7076,(R u1 Z43 1)⟩,⟨(R u65 Z845 65),Z4649,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1643,(R Z5356 u90 90),Z1643,Z1643⟩,⟨Z2668,(R Z6194 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z319 71),Z4102,Z7364,(R u71 Z319 71)⟩,⟨Z1054,(R Z4987 u117 117),Z1054,Z1054⟩,⟨(R u44 Z1838 44),(R Z5490 u117 117),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u121 Z2956 121),(R Z6527 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4266 u90 90),(R Z7646 u28 28),(R Z517 u12 12)⟩,⟨Z1193,(R Z5107 u84 84),Z1193,Z1193⟩,⟨(R u44 Z2151 44),(R Z5673 u107 107),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3351,Z6786,Z3351,Z3351⟩⟩,⟨⟨Z690,Z4448,Z690,Z690⟩,⟨(R (R Z1442 u84 84) u90 90),Z5220,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u127 Z2430 127),(R Z5848 u117 117),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3550,Z6903,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3821,(R Z7178 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z885,Z4686,Z885,Z885⟩,⟨(R u65 Z1698 65),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2741,(R Z6286 u116 116),Z2741,Z2741⟩⟩,⟨⟨(R u7 Z336 7),(R Z4138 u84 84),Z7494,(R u7 Z336 7)⟩,⟨Z1095,(R Z5023 u107 107),Z1095,Z1095⟩,⟨(R (R Z1922 u102 102) u117 117),Z5545,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u57 Z3021 57),Z6642,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4296 u90 90),(R Z7780 u116 116),(R u76 Z586 76)⟩,⟨Z1235,(R Z5132 u84 84),Z1235,Z1235⟩,⟨(R u44 Z2243 44),(R Z5698 u117 117),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3390,Z6811,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z714 7),Z4491,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1497 u125 125),Z5252,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u57 Z2509 57),Z5998,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3606,Z6938,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3661,Z6976,(R u1 Z15 1)⟩,⟨Z774,Z4572,Z774,Z774⟩,⟨Z1582,Z5292,Z1582,Z1582⟩,⟨Z2596,Z6066,Z2596,Z2596⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3875,Z7299,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z964 u84 84),(R (R Z4917 u84 84) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1760 u102 102),Z5433,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u120 Z2858 120),Z6378,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u65 Z415 65),Z4194,(R Z7550 u116 116),(R u65 Z415 65)⟩,⟨Z1126,(R Z5065 u84 84),Z1126,Z1126⟩,⟨(R u71 Z2016 71),(R Z5589 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6732,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z632,Z4374,Z632,Z632⟩,⟨(R Z1363 u28 28),(R (R Z5168 u84 84) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2321,Z5781,Z2321,Z2321⟩,⟨Z3469,(R Z6847 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3737,(R Z7058 u28 28),(R u65 Z31 65)⟩,⟨Z800,(R Z4615 u107 107),Z800,Z800⟩,⟨Z1614,(R Z5333 u90 90),Z1614,Z1614⟩,⟨Z2651,Z6138,Z2651,Z2651⟩⟩,⟨⟨(R Z296 u102 102),Z4062,(R Z7333 u28 28),(R Z296 u102 102)⟩,⟨Z1023,(R Z4950 u90 90),Z1023,Z1023⟩,⟨(R Z1816 u107 107),Z5471,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u57 Z2942 57),(R Z6454 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z464 u12 12),Z4234,(R (R Z7595 u28 28) u116 116),(R Z464 u12 12)⟩,⟨(R u71 Z1163 71),(R Z5088 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2089 57),(R Z5639 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6757,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4404,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1386,(R Z5201 u90 90),Z1386,Z1386⟩,⟨(R u126 Z2380 126),(R (R Z5812 u107 107) u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3524,Z6888,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3783,Z7096,(R u65 Z63 65)⟩,⟨(R u65 Z853 65),Z4655,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1655 u128 128),(R Z5361 u90 90),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2675,Z6222,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z324 71),Z4114,(R Z7413 u28 28),(R u71 Z324 71)⟩,⟨(R Z1073 u117 117),Z4994,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u104 Z1857 104),Z5497,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2963 121),(R Z6546 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4275 u90 90),(R Z7716 u116 116),(R u76 Z522 76)⟩,⟨Z1203,(R (R Z5111 u84 84) u117 117),Z1203,Z1203⟩,⟨Z2180,(R Z5678 u107 107),Z2180,Z2180⟩,⟨Z3357,Z6795,Z3357,Z3357⟩⟩,⟨⟨Z695,(R Z4456 u117 117),Z695,Z695⟩,⟨(R Z1469 u30 30),(R Z5231 u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u127 Z2441 127),Z5954,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3568,Z6920,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3830,Z7216,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4695 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u65 Z1704 65),(R (R Z5393 u90 90) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2772,Z6306,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z342 7),(R Z4152 u84 84),(R Z7502 u28 28),(R u7 Z342 7)⟩,⟨(R Z1101 u30 30),(R Z5032 u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u38 Z1943 38),(R Z5552 u107 107),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u57 Z3034 57),Z6662,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R Z4307 u90 90),(R Z7821 u116 116),(R (R u76 Z595 76) u108 108)⟩,⟨(R u57 Z1248 57),(R (R Z5148 u84 84) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u44 Z2248 44),(R Z5754 u107 107),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3422,Z6817,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z722 7),Z4496,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1535 126),(R Z5268 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2525 57),Z6018,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3611,Z6946,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3675,(R Z6990 u116 116),(R u65 Z19 65)⟩,⟨(R Z783 u12 12),Z4584,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u127 Z1586 127),(R Z5299 u117 117),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2610 u116 116),Z6090,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3879,Z7307,(R u71 (R u65 Z233 65) 71)⟩,⟨Z969,(R Z4928 u107 107),Z969,Z969⟩,⟨(R Z1764 u102 102),Z5446,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u127 Z2869 127),Z6402,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u65 Z424 65),Z4204,Z7569,(R u65 Z424 65)⟩,⟨(R u7 Z1132 7),(R (R Z5069 u84 84) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2022 71),Z5610,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3205 126),Z6737,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z641,Z4384,Z641,Z641⟩,⟨Z1369,(R Z5176 u84 84),Z1369,Z1369⟩,⟨Z2326,(R Z5791 u107 107),Z2326,Z2326⟩,⟨Z3489,Z6860,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z35,Z3753,Z7062,Z35⟩,⟨Z804,Z4627,Z804,Z804⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5340 u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2657,(R Z6162 u116 116),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z304 7),Z4076,Z7347,(R u7 Z304 7)⟩,⟨Z1038,Z4959,Z1038,Z1038⟩,⟨Z1821,(R Z5476 u107 107),Z1821,Z1821⟩,⟨(R u57 Z2946 57),(R Z6486 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4240 u117 117),Z7612,(R u76 Z477 76)⟩,⟨(R u71 Z1171 71),(R Z5095 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2115 121),(R Z5663 u107 107),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3322,Z6766,Z3322,Z3322⟩⟩,⟨⟨Z679,Z4415,Z679,Z679⟩,⟨Z1390,(R Z5206 u90 90),Z1390,Z1390⟩,⟨(R u126 Z2393 126),(R Z5824 u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3530,Z6892,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3800,(R Z7105 u116 116),(R u65 Z67 65)⟩,⟨Z864,Z4666,Z864,Z864⟩,⟨Z1659,(R Z5376 u90 90),Z1659,Z1659⟩,⟨Z2682,Z6242,Z2682,Z2682⟩⟩,⟨⟨(R u71 Z328 71),(R Z4124 u84 84),(R Z7424 u28 28),(R u71 Z328 71)⟩,⟨Z1077,Z5000,Z1077,Z1077⟩,⟨(R u38 Z1874 38),Z5522,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6570,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4283 u90 90),(R Z7751 u28 28),(R u76 Z573 76)⟩,⟨Z1210,(R Z5120 u84 84),Z1210,Z1210⟩,⟨Z2187,Z5685,Z2187,Z2187⟩,⟨Z3375,Z6800,Z3375,Z3375⟩⟩,⟨⟨Z701,Z4473,Z701,Z701⟩,⟨Z1475,Z5241,Z1475,Z1475⟩,⟨(R u44 Z2461 44),Z5970,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3574,Z6924,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3839,(R Z7225 u116 116),(R Z163 u12 12)⟩,⟨(R Z915 u90 90),Z4704,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u38 Z1724 38),(R (R Z5399 u90 90) u117 117),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6322,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4164 u84 84),(R Z7512 u28 28),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1107,Z5040,Z1107,Z1107⟩,⟨(R (R (R u38 Z1950 38) u40 40) u46 46),Z5560,(R (R (R u38 Z1950 38) u40 40) u46 46),(R (R (R u38 Z1950 38) u40 40) u46 46)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z6710 u116 116),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z599,Z4332,(R Z7842 u116 116),Z599⟩,⟨(R u121 Z1277 121),(R Z5152 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u44 Z2256 44),(R Z5759 u107 107),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3428,Z6822,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z736 71),Z4508,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 Z1546 126),Z5272,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2547 121),Z6030,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3616,Z6953,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,(R Z7020 u116 116),(R u65 Z23 65)⟩,⟨(R u76 Z790 76),(R Z4596 u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1591,(R Z5315 u90 90),Z1591,Z1591⟩,⟨Z2618,Z6106,Z2618,Z2618⟩⟩,⟨⟨(R u38 Z265 38),Z3942,Z7320,(R u38 Z265 38)⟩,⟨Z976,Z4935,Z976,Z976⟩,⟨Z1788,(R Z5450 u117 117),Z1788,Z1788⟩,⟨(R u120 (R u104 Z2920 104) 120),(R Z6411 u28 28),(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩⟩,⟨⟨(R u65 Z431 65),Z4216,(R Z7578 u28 28),(R u65 Z431 65)⟩,⟨(R u7 Z1141 7),(R (R Z5075 u84 84) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z5619 u107 107),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u126 Z3209 126),(R Z6746 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z649,Z4391,Z649,Z649⟩,⟨Z1374,(R (R Z5183 u84 84) u117 117),Z1374,Z1374⟩,⟨Z2336,(R Z5797 u107 107),Z2336,Z2336⟩,⟨Z3503,(R Z6867 u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R Z7072 u28 28),(R u1 Z39 1)⟩,⟨(R u1 Z817 1),(R Z4636 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1635,(R Z5350 u90 90),Z1635,Z1635⟩,⟨(R Z2661 u116 116),Z6178,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z315 7),Z4092,(R Z7355 u28 28),(R u7 Z315 7)⟩,⟨Z1047,Z4967,Z1047,Z1047⟩,⟨Z1828,Z5482,Z1828,Z1828⟩,⟨(R u121 Z2951 121),Z6502,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4260 u90 90),(R Z7633 u28 28),(R Z491 u90 90)⟩,⟨Z1177,(R Z5100 u84 84),Z1177,Z1177⟩,⟨(R u121 Z2128 121),Z5667,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3328,(R Z6777 u116 116),Z3328,Z3328⟩⟩,⟨⟨Z685,(R Z4434 u107 107),Z685,Z685⟩,⟨(R u76 Z1426 76),(R Z5213 u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2412,Z5838,Z2412,Z2412⟩,⟨Z3545,Z6898,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3806,(R Z7172 u116 116),(R u65 Z71 65)⟩,⟨Z877,Z4675,Z877,Z877⟩,⟨(R u65 Z1689 65),(R (R Z5382 u90 90) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2691 u56 56),(R Z6254 u28 28),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4131 u84 84),Z7489,(R u71 Z332 71)⟩,⟨Z1086,Z5016,Z1086,Z1086⟩,⟨Z1897,Z5526,Z1897,Z1897⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6602,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4291 u90 90),(R Z7758 u28 28),(R u76 Z578 76)⟩,⟨(R u120 Z1223 120),(R Z5128 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u44 Z2196 44),Z5691,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3384,Z6807,Z3384,Z3384⟩⟩,⟨⟨Z705,(R Z4480 u107 107),Z705,Z705⟩,⟨Z1487,Z5248,Z1487,Z1487⟩,⟨(R u104 Z2489 104),Z5982,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3593,Z6933,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3860,(R Z7250 u28 28),(R u76 Z178 76)⟩,⟨Z926,(R Z4904 u84 84),Z926,Z926⟩,⟨Z1740,(R Z5406 u90 90),Z1740,Z1740⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6350,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4170 u84 84),(R Z7520 u116 116),(R u71 Z368 71)⟩,⟨Z1114,(R Z5047 u117 117),Z1114,Z1114⟩,⟨(R u7 Z1993 7),Z5567,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u44 Z3079 44),Z6718,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z620,Z4344,Z620,Z620⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5158 u84 84) u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u44 (R Z2267 u12 12) 44),Z5768,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3445,Z6832,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z745 71),Z4561,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1564,(R Z5278 u107 107),Z1564,Z1564⟩,⟨Z2567,Z6042,Z2567,Z2567⟩,⟨Z3632,Z6960,Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42203 ok42203)
