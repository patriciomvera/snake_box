import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s26135 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 112161729380396) (lf 286739) (lf 286739)) (node (lf 3288719403) (lf 720660607338283034) (lf 3288719403) (lf 3288719403)) (lf 1728595) (lf 9445854497302812229816)) (node (node (lf 5436219409) (lf 125358553464916) (lf 5436219409) (lf 5436219409)) (node (lf 1107989973884518550) (lf 936838887815807012) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 6241820749) (lf 3162391)) (node (node (lf 86322065875085) (lf 1103496269726875696) (lf 86322065875085) (lf 86322065875085)) (node (lf 141300197695665) (lf 111063023042628) (lf 141300197695665) (lf 141300197695665)) (lf 128108608643239) (lf 3244369)) (node (node (lf 6778363941) (lf 7305703363693911605260) (lf 6778363941) (lf 6778363941)) (lf 127557846040777) (lf 1648378493358686254) (lf 125355869110316))) (node (node (node (lf 1409392645) (lf 112162668904506) (lf 1409392645) (lf 1409392645)) (node (lf 16040452267) (lf 7969732118148251156512) (lf 16040452267) (lf 16040452267)) (lf 119311307530389) (lf 2089087)) (node (node (lf 12013723795) (lf 1103473177566429196) (lf 12013723795) (lf 12013723795)) (node (lf 846779546229620890) (lf 7969786164642314584102) (lf 846779546229620890) (lf 846779546229620890)) (lf 139652943790286) (lf 3227943)) (node (node (lf 2080595991) (lf 134704133701700) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 1044949475108126800) (lf 14161633475) (lf 14161633475)) (lf 8781695141208057757862) (lf 3490145)) (node (node (lf 15503515811) (lf 6493974571253223391252) (lf 15503515811) (lf 15503515811)) (lf 44535388921869) (lf 1007715) (lf 1671244))) (node (node (node (lf 112711552868493) (lf 8486529200181396406336) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466419) (lf 891800691847757856) (lf 1466419) (lf 1466419)) (lf 8120901705) (lf 1148553160883421374)) (node (node (lf 954848892909928580) (lf 1103509461987557396) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11732696719620923834398) (lf 8191291208715307974694) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 6913040483) (lf 3506485)) (node (node (lf 1318945) (lf 5903624713299868942348) (lf 1318945) (lf 1318945)) (node (lf 127007486173379) (lf 999913472794427460) (lf 127007486173379) (lf 127007486173379)) (lf 136904835915977) (lf 3424627)) (node (node (lf 11745468587) (lf 7674611227969055965204) (lf 11745468587) (lf 11745468587)) (lf 5436465227) (lf 1108019663920054450) (lf 7527046286976412385308))) (node (node (node (lf 1433745) (lf 8043735291414593568844) (lf 1433745) (lf 1433745)) (node (lf 12819308711) (lf 7674611236765148987428) (lf 12819308711) (lf 12819308711)) (lf 104576584825607806998102042) (lf 3326217)) (node (node (lf 120409073901723) (lf 1103490771363348516) (lf 120409073901723) (lf 120409073901723)) (node (lf 1581121) (lf 1044936280431722544) (lf 1581121) (lf 1581121)) (lf 13134568226422340206628) (lf 3547567)) (node (node (lf 2885984291) (lf 7305604284502109274124) (lf 2885984291) (lf 2885984291)) (lf 57729796874309) (lf 130857723052202) (lf 3506557)) (node (node (lf 97318390292621) (lf 7010456384819777716246) (lf 97318390292621) (lf 97318390292621)) (lf 16040714443) (lf 2039929) (lf 9150539909450900865052)))) (node (node (node (node (lf 1204357) (lf 116559775957036) (lf 1204357) (lf 1204357)) (node (lf 3154468903) (lf 7674584209669826576410) (lf 3154468903) (lf 3154468903)) (lf 14698586323) (lf 1007707)) (node (node (lf 11879587985) (lf 136353669906516) (lf 11879587985) (lf 11879587985)) (node (lf 34638576050203) (lf 8560199067492894195748) (lf 34638576050203) (lf 34638576050203)) (lf 778331) (lf 3162395)) (node (node (lf 103914654638221) (lf 16443179076) (lf 103914654638221) (lf 103914654638221)) (node (lf 9445602264933595545776) (lf 127555697705028) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 135805324288199) (lf 3391829)) (node (node (lf 125905692565667) (lf 909828289194442764) (lf 125905692565667) (lf 125905692565667)) (lf 1486230763086635074) (lf 17114718439) (lf 126456320278586))) (node (node (node (lf 11074117765) (lf 9150539925943575281722) (lf 11074117765) (lf 11074117765)) (node (lf 8781505959783715651750) (lf 828753601639006240) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 134154915848340) (lf 14093884496544902398014)) (node (node (lf 7748434236364146507923) (lf 1103512759985618956) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685107357) (lf 891813892429758502) (lf 12685107357) (lf 12685107357)) (lf 139652943691934) (lf 3162411)) (node (node (lf 6375596055) (lf 1103496271203270726) (lf 6375596055) (lf 6375596055)) (node (lf 46734412161093) (lf 1044957171689521246) (lf 46734412161093) (lf 46734412161093)) (lf 1908841) (lf 3424613)) (node (node (lf 401447) (lf 7305631310497920057364) (lf 401447) (lf 401447)) (lf 59928820162629) (lf 679987) (lf 136353669906516))) (node (node (node (lf 112711552966797) (lf 139650862661696) (lf 112711552966797) (lf 112711552966797)) (node (lf 1532083) (lf 8560181050895361425440) (lf 1532083) (lf 1532083)) (lf 136903762026697) (lf 141304291852480)) (node (node (lf 10671546515) (lf 1103490770423824406) (lf 10671546515) (lf 10671546515)) (node (lf 106115691405471) (lf 8781650069469870669862) (lf 106115691405471) (lf 106115691405471)) (lf 1876195) (lf 3440955)) (node (node (lf 4362346513) (lf 6493920523659648335884) (lf 4362346513) (lf 4362346513)) (node (lf 126457663258823) (lf 7969930297422576746566) (lf 126457663258823) (lf 126457663258823)) (lf 1117020816129425608) (lf 3424633)) (node (node (lf 12550791339) (lf 936849887495585812) (lf 12550791339) (lf 12550791339)) (lf 5302214727) (lf 8523817079) (lf 94568469331996))) (node (node (node (lf 1695919) (lf 119860458373196) (lf 1695919) (lf 1695919)) (node (lf 16577405095) (lf 7674638258362913259556) (lf 16577405095) (lf 16577405095)) (lf 120410684874907) (lf 3326221)) (node (node (lf 981886983952629915) (lf 1103475378334548006) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1441187619047604256) (lf 8560181059691454447664) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 1099008067021611234) (lf 3162439)) (node (node (lf 11476967587) (lf 7305631306099873546252) (lf 11476967587) (lf 11476967587)) (lf 7047028805) (lf 7315693645) (lf 3408255)) (node (node (lf 97318390243469) (lf 828752501456273430) (lf 97318390243469) (lf 97318390243469)) (lf 8781650092566125297862) (lf 206716307046488) (lf 125354795368476)))) (node (node (node (node (lf 1597587) (lf 9371972904725949218860) (lf 1597587) (lf 1597587)) (node (lf 7449468967) (lf 999900282681540634) (lf 7449468967) (lf 7449468967)) (lf 14698569875) (lf 208915397443676)) (node (node (lf 1543675923) (lf 9372063002007264231514) (lf 1543675923) (lf 1543675923)) (node (lf 103916399583387) (lf 8191327236412815376420) (lf 103916399583387) (lf 103916399583387)) (lf 778319) (lf 3326235)) (node (node (lf 846764701413228684) (lf 118759604838488) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9445602263833815416992) (lf 1044943977549987910) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 131407143526567) (lf 3359067)) (node (node (lf 1026915284114751620) (lf 8560262104693537964044) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 13893214411) (lf 17114718383) (lf 126456722931776))) (node (node (node (lf 1155085) (lf 9371972912422530613306) (lf 1155085) (lf 1155085)) (node (lf 11215908654132681342992) (lf 8560081971703559094304) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 5570617367) (lf 141304358887615)) (node (node (lf 5704491029) (lf 1103478675661520916) (lf 5704491029) (lf 5704491029)) (node (lf 864795044787617948) (lf 999900283486847014) (lf 864795044787617948) (lf 864795044787617948)) (lf 6376005665) (lf 3309867)) (node (node (lf 12819112095) (lf 1103512763877933126) (lf 12819112095) (lf 12819112095)) (node (lf 97926090784102505085681668) (lf 7969930293024530235454) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 66527500755017) (lf 3408231)) (node (node (lf 860197) (lf 6125057704176870785044) (lf 860197) (lf 860197)) (lf 130305886871693) (lf 2007251) (lf 1867876))) (node (node (node (lf 918828892453732493) (lf 116561655005256) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12550824083) (lf 6494001601647080685604) (lf 12550824083) (lf 12550824083)) (lf 136354006204616) (lf 3227907)) (node (node (lf 10404224882845128286226) (lf 1103472079396962336) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 140200686117023) (lf 7969930282029413957674) (lf 140200686117023) (lf 140200686117023)) (lf 15504007363) (lf 3244351)) (node (node (lf 864779649745649808) (lf 7305577262904345001996) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 48933166964805) (lf 8560262136579375169606) (lf 48933166964805) (lf 48933166964805)) (lf 16040960171) (lf 3539321)) (node (node (lf 26941055131685) (lf 7674755343157132083220) (lf 26941055131685) (lf 26941055131685)) (lf 7449731143) (lf 1040503) (lf 8412580074508629049372))) (node (node (node (lf 2214731789) (lf 126457528238156) (lf 2214731789) (lf 2214731789)) (node (lf 12013854871) (lf 101166076166180) (lf 12013854871) (lf 12013854871)) (lf 120410617757850) (lf 3260687)) (node (node (lf 18143888236565) (lf 134701315031078) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691389105) (lf 8191327243009885143088) (lf 106115691389105) (lf 106115691389105)) (lf 1892455) (lf 3342663)) (node (node (lf 12013854883) (lf 7305649320498383061004) (lf 12013854883) (lf 12013854883)) (lf 119311039013063) (lf 1941709) (lf 94568469331996)) (node (node (lf 130303739076749) (lf 828759098526138390) (lf 130303739076749) (lf 130303739076749)) (lf 114912858317001) (lf 136905775456441) (lf 102266124582956)))) (node (node (node (node (lf 106501) (lf 7822284280641524072506) (lf 106501) (lf 106501)) (node (lf 12819243183) (lf 8560226083593100328986) (lf 12819243183) (lf 12819243183)) (lf 12544200349672429731908) (lf 2007277)) (node (node (lf 10403094675) (lf 136354877866086) (lf 10403094675) (lf 10403094675)) (node (lf 102816351084699) (lf 7674611237864660615206) (lf 102816351084699) (lf 102816351084699)) (lf 8523604059) (lf 3244321)) (node (node (lf 2214846491) (lf 1103490773108179006) (lf 2214846491) (lf 2214846491)) (node (lf 5033746499) (lf 999910180299456586) (lf 5033746499) (lf 5033746499)) (lf 131407143297191) (lf 3318163)) (node (node (lf 1368103) (lf 7305604288900155785236) (lf 1368103) (lf 1368103)) (lf 981897982156300482) (lf 1007735) (lf 125357748158536))) (node (node (node (lf 9887797121270329483268) (lf 109964048269376) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 105564995961004) (lf 936849888300892192) (lf 105564995961004) (lf 105564995961004)) (lf 5973385289) (lf 140203773386943)) (node (node (lf 85771907383428) (lf 1103496267847827476) (lf 85771907383428) (lf 85771907383428)) (node (lf 69823350956079) (lf 972868784883269670) (lf 69823350956079) (lf 69823350956079)) (lf 1585318752055656528) (lf 3375413)) (node (node (lf 14966579355) (lf 1103509466550960216) (lf 14966579355) (lf 14966579355)) (node (lf 12027736546106405347394) (lf 1044943972181000260) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 8121032805) (lf 3285391)) (node (node (lf 10994520702001000833058) (lf 828753600833699860) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1062963875027697804) (lf 2023603) (lf 2031736))) (node (node (node (lf 647199) (lf 9150611991234194735176) (lf 647199) (lf 647199)) (node (lf 20669825044) (lf 7969741127546529169444) (lf 20669825044) (lf 20669825044)) (lf 104576584825608357357961290) (lf 3178761)) (node (node (lf 102815008792731) (lf 792723702625468452) (lf 102815008792731) (lf 102815008792731)) (node (lf 140200551866527) (lf 909828291610361904) (lf 140200551866527) (lf 140200551866527)) (lf 1876069) (lf 3375425)) (node (node (lf 105563922088080) (lf 8191020978444014092300) (lf 105563922088080) (lf 105563922088080)) (node (lf 5436416071) (lf 8560289163674697580624) (lf 5436416071) (lf 5436416071)) (lf 16040681643) (lf 3391869)) (node (node (lf 11068532859376786292772) (lf 8191327227616722354196) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 14966989007) (lf 2040055) (lf 9150503880653881835548))) (node (node (node (lf 401425) (lf 8486484175180238897236) (lf 401425) (lf 401425)) (node (lf 1107989974287270054) (lf 999900283352629284) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 6241869853) (lf 3195157)) (node (node (lf 10478164982626875818004) (lf 134702523875376) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 141300197744801) (lf 936853188446388286) (lf 141300197744801) (lf 141300197744801)) (lf 61029808136231) (lf 3293515)) (node (node (lf 8338730055520019054755) (lf 7674593209172499939340) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1044953874766045382) (lf 15906480301) (lf 139648446742556)) (node (node (lf 8707709976289488486540) (lf 999900282413105174) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 941365585509941392) (lf 141303956054201) (lf 8412580083304722071596))))) (node (node (node (node (node (lf 548883) (lf 9150503889449974857772) (lf 548883) (lf 548883)) (node (lf 3288719399) (lf 7305631313796454940698) (lf 3288719399) (lf 3288719399)) (lf 696403) (lf 9187586568371679461560)) (node (node (lf 10805715085) (lf 9150611997831264501844) (lf 10805715085) (lf 10805715085)) (node (lf 16711688377) (lf 999889283538518052) (lf 16711688377) (lf 16711688377)) (lf 6241820701) (lf 3227927)) (node (node (lf 103914386186389) (lf 1103500667773452336) (lf 103914386186389) (lf 103914386186389)) (node (lf 141300197695649) (lf 114361557975108) (lf 141300197695649) (lf 141300197695649)) (lf 135805726957799) (lf 3293521)) (node (node (lf 303109) (lf 7969786150348663422988) (lf 303109) (lf 303109)) (lf 1663051) (lf 1648386740299874350) (lf 1409068))) (node (node (node (lf 4630618117) (lf 8412670162993851039802) (lf 4630618117) (lf 4630618117)) (node (lf 12819226791) (lf 8191093047033168429088) (lf 12819226791) (lf 12819226791)) (lf 134154915848402) (lf 69826438225983)) (node (node (lf 14161207443) (lf 1103478675124649996) (lf 14161207443) (lf 14161207443)) (node (lf 855786745484361882) (lf 8560081975002093977638) (lf 855786745484361882) (lf 855786745484361882)) (lf 122610177917086) (lf 3260711)) (node (node (lf 4228112411) (lf 134704670638148) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 999917876880851032) (lf 15235375299) (lf 15235375299)) (lf 9076843046387410583718) (lf 3514795)) (node (node (lf 15503581351) (lf 828750302298767380) (lf 15503581351) (lf 15503581351)) (lf 59928551710789) (lf 1007667) (lf 139651667968076))) (node (node (node (lf 95118293049477) (lf 125357211287616) (lf 95118293049477) (lf 95118293049477)) (node (lf 483379) (lf 999887084515262496) (lf 483379) (lf 483379)) (lf 5973385289) (lf 17249067257)) (node (node (lf 116558702747780) (lf 1103512760522489876) (lf 116558702747780) (lf 116558702747780)) (node (lf 11732696719070832476190) (lf 8560226090190170095654) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 6913024035) (lf 3522869)) (node (node (lf 35736342732817) (lf 6051198665889813790732) (lf 35736342732817) (lf 35736342732817)) (node (lf 113263121064130) (lf 1044949469739221060) (lf 113263121064130) (lf 113263121064130)) (lf 136904835899593) (lf 3252619)) (node (node (lf 102815948431523) (lf 7674638249566820237332) (lf 102815948431523) (lf 102815948431523)) (lf 5436465223) (lf 2040053) (lf 7822194192156302082076))) (node (node (node (lf 1695889) (lf 116561923440716) (lf 1695889) (lf 1695889)) (node (lf 12819308695) (lf 8560054952304818077732) (lf 12819308695) (lf 12819308695)) (lf 122610245066955) (lf 3178765)) (node (node (lf 120409073868947) (lf 1103503965503078436) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356162593) (lf 891809487940780080) (lf 35738356162593) (lf 35738356162593)) (lf 13134550210374361710628) (lf 3195205)) (node (node (lf 2886000675) (lf 7674539165976971395084) (lf 2886000675) (lf 2886000675)) (lf 5436416069) (lf 129757540335786) (lf 3539325)) (node (node (lf 130304007577771) (lf 7010483406417541988374) (lf 130304007577771) (lf 130304007577771)) (lf 14966972615) (lf 1693419988264484952) (lf 8412697168098940895260)))) (node (node (node (node (lf 1335429) (lf 9150539918246993887276) (lf 1335429) (lf 1335429)) (node (lf 4228243499) (lf 828753601236353050) (lf 4228243499) (lf 4228243499)) (lf 14295916739) (lf 1007675)) (node (node (lf 14027071633) (lf 139652204838996) (lf 14027071633) (lf 14027071633)) (node (lf 11585104751532957909034) (lf 7969930278730879074340) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 6376087631) (lf 3195163)) (node (node (lf 103914386137229) (lf 134703463465030) (lf 103914386137229) (lf 103914386137229)) (node (lf 9445602264933595545760) (lf 936857586492899398) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 135805324288167) (lf 3424597)) (node (node (lf 125905692565637) (lf 936849886958714892) (lf 125905692565637) (lf 125905692565637)) (lf 1486237360290627659) (lf 16040911055) (lf 1523770))) (node (node (node (lf 11074183301) (lf 9371900854828492554298) (lf 11074183301) (lf 11074183301)) (node (lf 1450033) (lf 7674593220167616217120) (lf 1450033) (lf 1450033)) (lf 6376071239) (lf 14093884496544365527102)) (node (node (lf 1220629) (lf 1103464382010146836) (lf 1220629) (lf 1220629)) (node (lf 12953559213) (lf 909828290939273254) (lf 12953559213) (lf 12953559213)) (lf 1144036915530023070) (lf 3195179)) (node (node (lf 6375858207) (lf 1103500669249847366) (lf 6375858207) (lf 6375858207)) (node (lf 55530505183301) (lf 1071978769453793374) (lf 55530505183301) (lf 55530505183301)) (lf 66527500755045) (lf 3457381)) (node (node (lf 860199) (lf 7674566191972782178324) (lf 860199) (lf 860199)) (lf 44535388872717) (lf 13651140118577370775602) (lf 139652204838996))) (node (node (node (lf 774704907479523460) (lf 112163608428616) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1466531) (lf 8191291205416773091360) (lf 1466531) (lf 1466531)) (lf 136354006204616) (lf 3162371)) (node (node (lf 10604437650) (lf 1103496267982045206) (lf 10604437650) (lf 10604437650)) (node (lf 140200686117051) (lf 7305703380186586021930) (lf 140200686117051) (lf 140200686117051)) (lf 15369789635) (lf 3522875)) (node (node (lf 10625612834976808796176) (lf 828743704692031500) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 126457663250626) (lf 8191291226307494019142) (lf 126457663250626) (lf 126457663250626)) (lf 136355080093896) (lf 3449251)) (node (node (lf 12550758563) (lf 7969849205141493235732) (lf 12550758563) (lf 12550758563)) (lf 6375989323) (lf 8121147495) (lf 8412553052910864777244))) (node (node (node (lf 113261375897744) (lf 9150566957436944203852) (lf 113261375897744) (lf 113261375897744)) (node (lf 16577405079) (lf 7969786163542802956324) (lf 16577405079) (lf 16577405079)) (lf 122060489244874) (lf 3162383)) (node (node (lf 981886983818403986) (lf 1103478676869480486) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 175926222913568) (lf 7969930285327948841008) (lf 175926222913568) (lf 175926222913568)) (lf 9003074085041039229092) (lf 3211591)) (node (node (lf 12013838499) (lf 7674566187574735667212) (lf 12013838499) (lf 12013838499)) (lf 5973352521) (lf 7315693613) (lf 3441023)) (node (node (lf 130304007577765) (lf 6494001593950499291158) (lf 130304007577765) (lf 130304007577765)) (lf 1712209) (lf 141303956300009) (lf 9371972895929856196636)))) (node (node (node (node (lf 1597603) (lf 126455380754476) (lf 1597603) (lf 1597603)) (node (lf 7449600047) (lf 936833390257668122) (lf 7449600047) (lf 7449600047)) (lf 981901281160872082) (lf 2105589)) (node (node (lf 1812111379) (lf 126459138850916) (lf 1812111379) (lf 1812111379)) (node (lf 105015911276715) (lf 8560262117887677497380) (lf 105015911276715) (lf 105015911276715)) (lf 1040479) (lf 3391773)) (node (node (lf 846763051944411276) (lf 134705745166440) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1597507) (lf 1071965575314260038) (lf 1597507) (lf 1597507)) (lf 127008828350631) (lf 3391835)) (node (node (lf 125355399856260) (lf 5903633724897170210836) (lf 125355399856260) (lf 125355399856260)) (lf 13758980291) (lf 140203773452495) (lf 1572928))) (node (node (node (lf 42334217805837) (lf 126456320278586) (lf 42334217805837) (lf 42334217805837)) (node (lf 106114751783085) (lf 101165807730720) (lf 106114751783085) (lf 106114751783085)) (lf 6375923735) (lf 141304358756543)) (node (node (lf 10182981046450943836164) (lf 134702523645972) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564735) (lf 1044936279760633894) (lf 1564735) (lf 1564735)) (lf 6241853473) (lf 3391789)) (node (node (lf 14966595743) (lf 1103509466014089296) (lf 14966595743) (lf 14966595743)) (node (lf 97926681079912863791333380) (lf 8560262132181328658494) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 8121032807) (lf 3457383)) (node (node (lf 860209) (lf 6493992585651732906004) (lf 860209) (lf 860209)) (lf 130306155323533) (lf 2007219) (lf 136354743648356))) (node (node (node (lf 253969) (lf 9371927884122838220872) (lf 253969) (lf 253969)) (node (lf 20669939748) (lf 828753601907441700) (lf 20669939748) (lf 20669939748)) (lf 16644776136) (lf 3318163)) (node (node (lf 10404368998033204142098) (lf 1103509462792863776) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12819325103) (lf 8560262121186212380714) (lf 12819325103) (lf 12819325103)) (lf 15504007331) (lf 3277119)) (node (node (lf 88521290514576) (lf 7453151215494289850380) (lf 88521290514576) (lf 88521290514576)) (node (lf 4899528773) (lf 8560226109981379395658) (lf 4899528773) (lf 4899528773)) (lf 15906463915) (lf 3187075)) (node (node (lf 26941055131661) (lf 7969930269934786052116) (lf 26941055131661) (lf 26941055131661)) (lf 7449862223) (lf 974951) (lf 7822338307344378200092))) (node (node (node (lf 3288473613) (lf 136353133035596) (lf 3288473613) (lf 3288473613)) (node (lf 12819161239) (lf 891813892295540772) (lf 12819161239) (lf 12819161239)) (lf 761947) (lf 3293455)) (node (node (lf 18143888236557) (lf 1103496269055787046) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691389089) (lf 8560262124484747264048) (lf 106115691389089) (lf 106115691389089)) (lf 61029942616135) (lf 3162443)) (node (node (lf 15235080355) (lf 8560027917512914272268) (lf 15235080355) (lf 15235080355)) (lf 128107132035271) (lf 1941677) (lf 125354795368476)) (node (node (lf 6936768500368374268044) (lf 7969786155846221561878) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 114912724066449) (lf 136905775325369) (lf 7379562415175108132908)))) (node (node (node (node (lf 172037) (lf 8412580091001303466042) (lf 172037) (lf 172037)) (node (lf 16040468655) (lf 8560262112390119358490) (lf 16040468655) (lf 16040468655)) (lf 12544200349672429731860) (lf 2007229)) (node (node (lf 12013707411) (lf 139653412798566) (lf 12013707411) (lf 12013707411)) (node (lf 855787295844221098) (lf 828759099599880230) (lf 855787295844221098) (lf 855787295844221098)) (lf 6376087583) (lf 3277089)) (node (node (lf 2214846487) (lf 1103496270666399806) (lf 2214846487) (lf 2214846487)) (node (lf 13624729795) (lf 1071967774337515594) (lf 13624729795) (lf 13624729795)) (lf 135805189808295) (lf 3375457)) (node (node (lf 6912598055) (lf 7674539170375017906196) (lf 6912598055) (lf 6912598055)) (lf 1679437) (lf 974947) (lf 1638472))) (node (node (node (lf 95117487743109) (lf 112163071557696) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318457409680) (lf 972878685319921696) (lf 97318457409680) (lf 97318457409680)) (lf 8120901717) (lf 1153061708850118878)) (node (node (lf 954848892909928580) (lf 1103500665894404116) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 69823350956063) (lf 8560181054193896308774) (lf 69823350956063) (lf 69823350956063)) (lf 1585318752055656480) (lf 3391797)) (node (node (lf 12819095703) (lf 1103512766159634536) (lf 12819095703) (lf 12819095703)) (node (lf 113812943986883) (lf 936859778536783940) (lf 113812943986883) (lf 113812943986883)) (lf 7047258185) (lf 3309935)) (node (node (lf 1342097980676988962) (lf 7674593213570546450452) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 129756131049612) (lf 1859795) (lf 2080894))) (node (node (node (lf 647215) (lf 126457259802696) (lf 647215) (lf 647215)) (node (lf 12819308723) (lf 8191102056431446442020) (lf 12819308723) (lf 12819308723)) (lf 104576584825608357357961242) (lf 3211529)) (node (node (lf 102814874558611) (lf 134702523777060) (lf 102814874558611) (lf 102814874558611)) (node (lf 17114325167) (lf 936849889374634032) (lf 17114325167) (lf 17114325167)) (lf 57731139018789) (lf 3408193)) (node (node (lf 105563922071696) (lf 8559955859918876213260) (lf 105563922071696) (lf 105563922071696)) (node (lf 5973286983) (lf 8560289168072744091736) (lf 5973286983) (lf 5973286983)) (lf 15235375275) (lf 3416479)) (node (node (lf 11068532857727317475340) (lf 8560262109091584475156) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 16040730831) (lf 17114783975) (lf 8043735265026314502172))) (node (node (node (lf 663569) (lf 119860995244116) (lf 663569) (lf 663569)) (node (lf 1107989974287270038) (lf 1044936279626416164) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 761941) (lf 3227925)) (node (node (lf 10478164982626875817996) (lf 1103486374122078256) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115557171377) (lf 972881985465417790) (lf 106115557171377) (lf 106115557171377)) (lf 108203214782563847118798918) (lf 3342667)) (node (node (lf 1351717) (lf 8560036924712169029644) (lf 1351717) (lf 1351717)) (lf 118761216090310) (lf 1957999) (lf 105564659515436)) (node (node (lf 8707709974640019669132) (lf 1071957876451164182) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 114912791199888) (lf 136904835801273) (lf 105564659515436))))) (node (node (node (node (node (lf 548899) (lf 8043735273822407524396) (lf 548899) (lf 548899)) (node (lf 4228259887) (lf 7674566195271317061658) (lf 4228259887) (lf 4228259887)) (lf 6107603027) (lf 9445854496202495295672)) (node (node (lf 11879456909) (lf 9371972926716181774420) (lf 11879456909) (lf 11879456909)) (node (lf 16644571321) (lf 1044925280483311652) (lf 16644571321) (lf 16644571321)) (lf 6241755165) (lf 3277079)) (node (node (lf 103914386186381) (lf 1103509463866605616) (lf 103914386186381) (lf 103914386186381)) (node (lf 141300197630113) (lf 118759604551748) (lf 141300197630113) (lf 141300197630113)) (lf 131407277777095) (lf 3342673)) (node (node (lf 827429) (lf 8560081960708442816524) (lf 827429) (lf 827429)) (lf 50033081294923) (lf 13503584176538181550126) (lf 136350985551916))) (node (node (node (lf 4630683653) (lf 8486457139288823463994) (lf 4630683653) (lf 4630683653)) (node (lf 16040452263) (lf 8560027928508030550048) (lf 16040452263) (lf 16040452263)) (lf 1098997070630109332) (lf 14093884496544902529118)) (node (node (lf 12013756563) (lf 1103490769752735756) (lf 12013756563) (lf 12013756563)) (node (lf 12953559227) (lf 855785095410728998) (lf 12953559227) (lf 12953559227)) (lf 139652943790238) (lf 3309863)) (node (node (lf 6375596059) (lf 134705744511044) (lf 6375596059) (lf 6375596059)) (node (lf 1017928978064261315) (lf 1044953873154637912) (lf 1017928978064261315) (lf 1017928978064261315)) (lf 9076870068535266164902) (lf 3342691)) (node (node (lf 126455515504802) (lf 7010483405318030360596) (lf 126455515504802) (lf 126455515504802)) (lf 42336231399437) (lf 811091) (lf 125358553464916))) (node (node (node (lf 112710479093893) (lf 126456722931776) (lf 112710479093893) (lf 112710479093893)) (node (lf 417827) (lf 1044923081460056096) (lf 417827) (lf 417827)) (lf 8120901717) (lf 17249067201)) (node (node (lf 1237015) (lf 1103478675795738646) (lf 1237015) (lf 1237015)) (node (lf 12953575611) (lf 8560262118987189125158) (lf 12953575611) (lf 12953575611)) (lf 13060754226330580041762) (lf 3359035)) (node (node (lf 2214830097) (lf 6124985642184786214924) (lf 2214830097) (lf 2214830097)) (node (lf 1035941177416278210) (lf 1044953867785797700) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 136355080093924) (lf 3375481)) (node (node (lf 11611234467) (lf 7969786154746709934100) (lf 11611234467) (lf 11611234467)) (lf 6376005711) (lf 2007269) (lf 8043555121041219354652))) (node (node (node (lf 1433759) (lf 9150539935839179931724) (lf 1433759) (lf 1433759)) (node (lf 16577454265) (lf 828759099465662500) (lf 16577454265) (lf 16577454265)) (lf 122610245066907) (lf 3195149)) (node (node (lf 837756402579759250) (lf 1103509463061299236) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 175926223028272) (lf 972874282441408560) (lf 175926223028272) (lf 175926223028272)) (lf 13134568224772871192612) (lf 3227973)) (node (node (lf 3422871587) (lf 7969687071156861091852) (lf 3422871587) (lf 3422871587)) (lf 57730333745221) (lf 130857051963562) (lf 3359103)) (node (node (lf 95119232770189) (lf 6125057705276382412822) (lf 95119232770189) (lf 95119232770189)) (lf 16040714439) (lf 206716307161192) (lf 119857237147676)))) (node (node (node (node (lf 1597573) (lf 125355869110316) (lf 1597573) (lf 1597573)) (node (lf 7449468971) (lf 101165405077530) (lf 7449468971) (lf 7449468971)) (lf 14295916691) (lf 1007725)) (node (node (lf 14027202705) (lf 9371972930014716657754) (lf 14027202705) (lf 14027202705)) (node (lf 11585104751532957909018) (lf 8191291207615796346916) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 8523604059) (lf 3244315)) (node (node (lf 720662262378037388) (lf 134704134553680) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 9445602264933595480224) (lf 972886383511928902) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 128108608413863) (lf 3490133)) (node (node (lf 94569074278532) (lf 999900281742016524) (lf 94569074278532) (lf 94569074278532)) (lf 1486237360290619458) (lf 16040911023) (lf 112163071557696))) (node (node (node (lf 90169886736517) (lf 119859250413626) (lf 90169886736517) (lf 90169886736517)) (node (lf 35737416622125) (lf 8560036935707285307424) (lf 35737416622125) (lf 35737416622125)) (lf 6376071191) (lf 141304358953199)) (node (node (lf 5704425491) (lf 1103469879568367636) (lf 5704425491) (lf 5704425491)) (node (lf 12953559197) (lf 936849888703545382) (lf 12953559197) (lf 12953559197)) (lf 6376071249) (lf 3244331)) (node (node (lf 10805829787) (lf 1103503967784779846) (lf 10805829787) (lf 10805829787)) (node (lf 55531042054213) (lf 7674737351848366751806) (lf 55531042054213) (lf 55531042054213)) (lf 57731273498697) (lf 3506533)) (node (node (lf 401445) (lf 7969714097152671875092) (lf 401445) (lf 401445)) (lf 130306155323595) (lf 2023669) (lf 1785946))) (node (node (node (lf 918820095555379332) (lf 9371864833728054919240) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1466515) (lf 8560262115688654241824) (lf 1466515) (lf 1466515)) (lf 14564360392) (lf 3187075)) (node (node (lf 1269787) (lf 1103500666028621846) (lf 1269787) (lf 1269787)) (node (lf 17114341567) (lf 8560081977201117233194) (lf 17114341567) (lf 17114341567)) (lf 15369789603) (lf 3162431)) (node (node (lf 106113677910173) (lf 7010429357724455305228) (lf 106113677910173) (lf 106113677910173)) (node (lf 1646665) (lf 8560226107782356140102) (lf 1646665) (lf 1646665)) (lf 136355080077512) (lf 3473785)) (node (node (lf 837765199746654370) (lf 936830091722784788) (lf 837765199746654370) (lf 837765199746654370)) (lf 7449731147) (lf 991351) (lf 102265050841116))) (node (node (node (lf 1187857) (lf 125358016593996) (lf 1187857) (lf 1187857)) (node (lf 12819259559) (lf 8191147092427720228900) (lf 12819259559) (lf 12819259559)) (lf 122060489244826) (lf 3211535)) (node (node (lf 981886983952621714) (lf 134702523793446) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 106115691421881) (lf 8191291214212866113584) (lf 106115691421881) (lf 106115691421881)) (lf 1099005867797004452) (lf 3227975)) (node (node (lf 15235063971) (lf 7969714092754625363980) (lf 15235063971) (lf 15235063971)) (lf 7047094345) (lf 7315497005) (lf 3506559)) (node (node (lf 130304007577741) (lf 828753600967917590) (lf 130304007577741) (lf 130304007577741)) (lf 5436448841) (lf 141303956299961) (lf 136349911810076)))) (node (node (node (node (lf 106663500726404) (lf 136350985551916) (lf 106663500726404) (lf 106663500726404)) (node (lf 11879702699) (lf 1044919782925172762) (lf 11879702699) (lf 11879702699)) (lf 1744981) (lf 2105581)) (node (node (lf 1812127763) (lf 136354743648356) (lf 1812127763) (lf 1812127763)) (node (lf 105015911276699) (lf 8560289139485441769508) (lf 105015911276699) (lf 105015911276699)) (lf 778271) (lf 3522845)) (node (node (lf 846764701413179532) (lf 134706147819630) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 4765294659) (lf 936859785516154954) (lf 4765294659) (lf 4765294659)) (lf 135805726941383) (lf 3440987)) (node (node (lf 1026915284114751620) (lf 5903651739295679725588) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 14698520779) (lf 140203773452463) (lf 139650862661696))) (node (node (node (lf 9887652997286160605188) (lf 136351925076026) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 106114751766673) (lf 891813892027105312) (lf 106114751766673) (lf 106114751766673)) (lf 1777753) (lf 140204310388959)) (node (node (lf 117108525670547) (lf 1103486372243030036) (lf 117108525670547) (lf 117108525670547)) (node (lf 35738356244527) (lf 1071957877524906022) (lf 35738356244527) (lf 35738356244527)) (lf 6241787937) (lf 3457325)) (node (node (lf 10671579287) (lf 1103512764549021776) (lf 10671579287) (lf 10671579287)) (node (lf 97926681115943860034904068) (lf 936857579513495620) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 7047274569) (lf 3244399)) (node (node (lf 1333122667527847972) (lf 7674584206371291693076) (lf 1333122667527847972) (lf 1333122667527847972)) (lf 129756332400842) (lf 2023651) (lf 139653278580836))) (node (node (node (lf 385041) (lf 8486529204579442917448) (lf 385041) (lf 385041)) (node (lf 20669939732) (lf 7305658340891777351716) (lf 20669939732) (lf 20669939732)) (lf 1794139) (lf 3326211)) (node (node (lf 10404369013426501156891) (lf 1103473179177041956) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12819325087) (lf 101166881472560) (lf 12819325087) (lf 12819325087)) (lf 1859779) (lf 3309887)) (node (node (lf 105563922088092) (lf 7674512144379207122956) (lf 105563922088092) (lf 105563922088092)) (node (lf 48933703852103) (lf 8191327260602071187536) (lf 48933703852103) (lf 48933703852103)) (lf 16040878283) (lf 3219847)) (node (node (lf 24741897609229) (lf 8191291198819703324692) (lf 24741897609229) (lf 24741897609229)) (lf 14027448523) (lf 17114800375) (lf 8412634117704157593628))) (node (node (node (lf 5435957261) (lf 139651667968076) (lf 5435957261) (lf 5435957261)) (node (lf 16577257623) (lf 936849888569327652) (lf 16577257623) (lf 16577257623)) (lf 6241869909) (lf 3326223)) (node (node (lf 15944730714125) (lf 1103509463195516966) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197744825) (lf 8560289146082511536176) (lf 141300197744825) (lf 141300197744825)) (lf 61029942616103) (lf 3195211)) (node (node (lf 12013887651) (lf 6494001588452941152268) (lf 12013887651) (lf 12013887651)) (lf 128107668906183) (lf 15906676941) (lf 126454307012636)) (node (node (lf 8707709976289488486564) (lf 8560081966206000955414) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 114912791199944) (lf 141303956185305) (lf 7527136367765052981292)))) (node (node (node (node (lf 303109) (lf 105565599039546) (lf 303109) (lf 303109)) (node (lf 11745452199) (lf 6125057710773940551712) (lf 11745452199) (lf 11745452199)) (lf 12544200348022960848916) (lf 1941693)) (node (node (lf 14161191059) (lf 139654620758136) (lf 14161191059) (lf 14161191059)) (node (lf 855787295844221082) (lf 7305703377987562766374) (lf 855787295844221082) (lf 855787295844221082)) (lf 140202699612367) (lf 3162407)) (node (node (lf 4228128799) (lf 1103509464806129726) (lf 4228128799) (lf 4228128799)) (node (lf 14161600707) (lf 972891881070067792) (lf 14161600707) (lf 14161600707)) (lf 9076870068535266394310) (lf 3408225)) (node (node (lf 1324114368627269666) (lf 7969687075554907602964) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 44535388921925) (lf 974931) (lf 136352864600136))) (node (node (node (lf 95118293082253) (lf 8043735284817523802176) (lf 95118293082253) (lf 95118293082253)) (node (lf 105564995960976) (lf 999900283084193824) (lf 105564995960976) (lf 105564995960976)) (lf 729161) (lf 1153061708850118846)) (node (node (lf 116558702747794) (lf 972858891627593748) (lf 116558702747794) (lf 116558702747794)) (node (lf 11732417495893935505438) (lf 7674755353052736733222) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 1585317652275527712) (lf 3424565)) (node (node (lf 14966579351) (lf 5534689831825006821388) (lf 14966579351) (lf 14966579351)) (node (lf 127007083520195) (lf 1044946171204288580) (lf 127007083520195) (lf 127007083520195)) (lf 136904835916005) (lf 3482023)) (node (node (lf 1342104577880973346) (lf 7969741118750436147220) (lf 1342104577880973346) (lf 1342104577880973346)) (lf 129756332400780) (lf 1859763) (lf 139654620758136))) (node (node (node (lf 1216014783430770704) (lf 136352864600136) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 12416606375) (lf 8560036937906308562980) (lf 12416606375) (lf 12416606375)) (lf 104576584825608357357895706) (lf 3227913)) (node (node (lf 120407060603027) (lf 1103486373316771876) (lf 120407060603027) (lf 120407060603027)) (node (lf 17114325151) (lf 972878686393663536) (lf 17114325151) (lf 17114325151)) (lf 59930162274341) (lf 3440961)) (node (node (lf 1335331) (lf 8781316788803793485836) (lf 1335331) (lf 1335331)) (lf 7047028807) (lf 130857723248842) (lf 3441021)) (node (node (lf 11068532859376786243596) (lf 8781623037976501747732) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 13893198023) (lf 2089207) (lf 8412670146501176623132))) (node (node (node (lf 3288604689) (lf 9150566961834990714964) (lf 3288604689) (lf 3288604689)) (node (lf 1107986675349635222) (lf 1071957877390688292) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 761933) (lf 3277077)) (node (node (lf 88521223397525) (lf 134701986119728) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115557105825) (lf 999903583229689918) (lf 106115557105825) (lf 106115557105825)) (lf 131407277777123) (lf 3178833)) (node (node (lf 303139) (lf 7305676342096147333132) (lf 303139) (lf 303139)) (lf 127557309112518) (lf 69826438291535) (lf 109962706092076)) (node (node (lf 8707709976289488437388) (lf 8560262110191096102934) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 114912791167120) (lf 9445854497302812360920) (lf 7822338316140471222316))))) (node (node (node (node (node (lf 1161964990027153412) (lf 8412670155297269645356) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 7449485359) (lf 7969714100451206758426) (lf 7449485359) (lf 7449485359)) (lf 745555) (lf 1040507)) (node (node (lf 14026940557) (lf 126458065109076) (lf 14026940557) (lf 14026940557)) (node (lf 1531963) (lf 8560181053094384680996) (lf 1531963) (lf 1531963)) (lf 1826911) (lf 3293463)) (node (node (lf 88521223348365) (lf 1103512762401538096) (lf 88521223348365) (lf 88521223348365)) (node (lf 7121298999747529801888) (lf 122058139484228) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 131407277777063) (lf 3375445)) (node (node (lf 6778363941) (lf 101164465553420) (lf 6778363941) (lf 6778363941)) (lf 12175256455500821782594) (lf 13503584176538181550126) (lf 139649520484396))) (node (node (node (lf 10000375941) (lf 116560715481146) (lf 10000375941) (lf 10000375941)) (node (lf 16040583343) (lf 6494001599448057430048) (lf 16040583343) (lf 16040583343)) (lf 134154714497172) (lf 14093884496544902529086)) (node (node (lf 14161240211) (lf 1103509461450686476) (lf 14161240211) (lf 14161240211)) (node (lf 12685107373) (lf 101166210383910) (lf 12685107373) (lf 12685107373)) (lf 1144036915530023070) (lf 3457321)) (node (node (lf 4228112407) (lf 134706147213380) (lf 4228112407) (lf 4228112407)) (node (lf 46734412128323) (lf 1071975470918910040) (lf 46734412128323) (lf 46734412128323)) (lf 9076870067985174806694) (lf 3391845)) (node (node (lf 319525) (lf 720657308803399700) (lf 319525) (lf 319525)) (lf 51132727140421) (lf 811059) (lf 1736788))) (node (node (node (lf 112711552835717) (lf 136352327729216) (lf 112711552835717) (lf 112711552835717)) (node (lf 417811) (lf 7969885240535582031904) (lf 417811) (lf 417811)) (lf 8120901705) (lf 17249018049)) (node (node (lf 152834129715218) (lf 134700241289238) (lf 152834129715218) (lf 152834129715218)) (node (lf 106115691405487) (lf 8560289140584953397286) (lf 106115691405487) (lf 106115691405487)) (lf 15504023779) (lf 3391803)) (node (node (lf 4362346525) (lf 6272559594774731063308) (lf 4362346525) (lf 4362346525)) (node (lf 126457260597442) (lf 1044957166320730180) (lf 126457260597442) (lf 126457260597442)) (lf 128108541542600) (lf 3408249)) (node (node (lf 12550774955) (lf 8560081965106489327636) (lf 12550774955) (lf 12550774955)) (lf 7449747535) (lf 2007253) (lf 8412490002516081475612))) (node (node (node (lf 1695903) (lf 8412697194487219961932) (lf 1695903) (lf 1695903)) (node (lf 12416508055) (lf 7305703376888051138596) (lf 12416508055) (lf 12416508055)) (lf 122610245001371) (lf 3244301)) (node (node (lf 981871590655615122) (lf 1103512761596231716) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 175926223028256) (lf 7969885249331675054128) (lf 175926223028256) (lf 175926223028256)) (lf 128108474425509) (lf 3342661)) (node (node (lf 11208532131) (lf 720652910756888588) (lf 11208532131) (lf 11208532131)) (lf 5973286981) (lf 1941613) (lf 3383707)) (node (node (lf 103915728511141) (lf 6493992586751244533782) (lf 103915728511141) (lf 103915728511141)) (lf 16040845519) (lf 206716307161176) (lf 9150566931048665137180)))) (node (node (node (node (lf 1335443) (lf 9150611975841031946284) (lf 1335443) (lf 1335443)) (node (lf 4228243495) (lf 936849887898239002) (lf 4228243495) (lf 4228243495)) (lf 14698569923) (lf 893021)) (node (node (lf 1204243) (lf 136354072559706) (lf 1204243) (lf 1204243)) (node (lf 11585104749883086422042) (lf 8560226089090658467876) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 6376087583) (lf 3277083)) (node (node (lf 846764701413228692) (lf 134704671424600) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 9445602264933327044768) (lf 999907981276201030) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 131407143526599) (lf 3539285)) (node (node (lf 125355869642914) (lf 1044936278015803404) (lf 125355869642914) (lf 125355869642914)) (lf 120410416455883) (lf 17114718415) (lf 125357211287616))) (node (node (node (lf 145140366835716) (lf 125356808634426) (lf 145140366835716) (lf 145140366835716)) (node (lf 4362477613) (lf 7969786161343779700768) (lf 4362477613) (lf 4362477613)) (lf 5973270551) (lf 141304358887647)) (node (node (lf 1946329093) (lf 1103472078591655956) (lf 1946329093) (lf 1946329093)) (node (lf 12684992669) (lf 972878685722574886) (lf 12684992669) (lf 12684992669)) (lf 6376071201) (lf 3260715)) (node (node (lf 10805829783) (lf 1103509465343000646) (lf 10805829783) (lf 10805829783)) (node (lf 55531042086981) (lf 7969885257028256448574) (lf 55531042086981) (lf 55531042086981)) (lf 7047274597) (lf 3539301)) (node (node (lf 7046832165) (lf 8560009907512451268628) (lf 7046832165) (lf 7046832165)) (lf 114912724082829) (lf 2007267) (lf 139652607492186))) (node (node (node (lf 918828891648401540) (lf 8412670170690432434248) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12550824099) (lf 8560289137286418513952) (lf 12550824099) (lf 12550824099)) (lf 16644776148) (lf 3195139)) (node (node (lf 50031738724379) (lf 1103509462121775126) (lf 50031738724379) (lf 50031738724379)) (node (lf 140200686117039) (lf 999900283755282474) (lf 140200686117039) (lf 140200686117039)) (lf 1892579) (lf 3211583)) (node (node (lf 106113677893777) (lf 666609715228344332) (lf 106113677893777) (lf 106113677893777)) (node (lf 44535120453701) (lf 8191327255104513048646) (lf 44535120453701) (lf 44535120453701)) (lf 16040960203) (lf 3506553)) (node (node (lf 1417261) (lf 7969885233938512265236) (lf 1417261) (lf 1417261)) (lf 6375989319) (lf 8523800679) (lf 9371783744745506291740))) (node (node (node (lf 139277) (lf 9371972922318135263308) (lf 139277) (lf 139277)) (node (lf 12819259543) (lf 8560081973902582349860) (lf 12819259543) (lf 12819259543)) (lf 122060489179290) (lf 3244303)) (node (node (lf 1286173) (lf 101166210834470) (lf 1286173) (lf 1286173)) (node (lf 106115691421857) (lf 8560226095687728234544) (lf 106115691421857) (lf 106115691421857)) (lf 1099008066820260004) (lf 3293511)) (node (node (lf 11476983971) (lf 6493992581253686394892) (lf 11476983971) (lf 11476983971)) (lf 7047159881) (lf 1941733) (lf 3539327)) (node (node (lf 103915460010125) (lf 8560036930209727168534) (lf 103915460010125) (lf 103915460010125)) (lf 12396576851988690042896) (lf 136905775456473) (lf 139648446742556)))) (node (node (node (node (lf 1089541) (lf 139649520484396) (lf 1089541) (lf 1089541)) (node (lf 11879702695) (lf 7969930273233320935450) (lf 11879702695) (lf 11879702695)) (lf 48933972254741) (lf 2105533)) (node (node (lf 10134659219) (lf 139653278580836) (lf 10134659219) (lf 10134659219)) (node (lf 105015911211163) (lf 828755801064947750) (lf 105015911211163) (lf 105015911211163)) (lf 8523603999) (lf 3178785)) (node (node (lf 1302559) (lf 134702925643838) (lf 1302559) (lf 1302559)) (node (lf 5033730115) (lf 972888582535184458) (lf 5033730115) (lf 5033730115)) (lf 135805726941351) (lf 3490139)) (node (node (lf 125355869642884) (lf 693635711039127572) (lf 125355869642884) (lf 125355869642884)) (lf 14698504387) (lf 1144045712428351662) (lf 116561655005256))) (node (node (node (lf 9887797112474236461060) (lf 139650460008506) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 864788446912544912) (lf 909828290536620064) (lf 864788446912544912) (lf 864788446912544912)) (lf 729173) (lf 140204310388927)) (node (node (lf 117108525670533) (lf 1103492969312894996) (lf 117108525670533) (lf 117108525670533)) (node (lf 69823350956091) (lf 936839987327434790) (lf 69823350956091) (lf 69823350956091)) (lf 5973352481) (lf 3309873)) (node (node (lf 12819095707) (lf 1103503968992739416) (lf 12819095707) (lf 12819095707)) (node (lf 6912811079) (lf 972886377069330500) (lf 6912811079) (lf 6912811079)) (lf 66527500738633) (lf 3260783)) (node (node (lf 1400875) (lf 6494001592850987663380) (lf 1400875) (lf 1400875)) (lf 114362968260748) (lf 2023635) (lf 1884262))) (node (node (node (lf 647185) (lf 125357748158536) (lf 647185) (lf 647185)) (node (lf 169328146415636) (lf 7674593222366639472676) (lf 169328146415636) (lf 169328146415636)) (lf 52232909840411) (lf 3449251)) (node (node (lf 10404369013426501148690) (lf 1103478676735262756) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 17114325179) (lf 891813893100847152) (lf 17114325179) (lf 17114325179)) (lf 1859747) (lf 3350935)) (node (node (lf 864779649745649808) (lf 7969660049559096819724) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 57729796874311) (lf 8560262142076933308496) (lf 57729796874311) (lf 57729796874311)) (lf 16040878251) (lf 3375485)) (node (node (lf 26941055082509) (lf 8560226080294565445652) (lf 26941055082509) (lf 26941055082509)) (lf 14027448519) (lf 16712130791) (lf 112160655638556))) (node (node (node (lf 270353) (lf 8412697198885266473044) (lf 270353) (lf 270353)) (node (lf 855785096216887446) (lf 972878685588357156) (lf 855785096216887446) (lf 855785096216887446)) (lf 6241869901) (lf 3178773)) (node (node (lf 18143888187405) (lf 1103478677137915946) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691323553) (lf 8781650074967428808752) (lf 106115691323553) (lf 106115691323553)) (lf 57731273252903) (lf 3244363)) (node (node (lf 15235113123) (lf 828753600296828940) (lf 15235113123) (lf 15235113123)) (lf 128107668971721) (lf 15906676909) (lf 1277980)) (node (node (lf 8707655931444491223180) (lf 936849887629803542) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 941365585509941392) (lf 141303956185273) (lf 7822284272944942678060)))) (node (node (node (node (lf 565253) (lf 8412634134196832010298) (lf 565253) (lf 565253)) (node (lf 12819226795) (lf 828752502127362080) (lf 12819226795) (lf 12819226795)) (lf 12544200349672429617172) (lf 140753864851644)) (node (node (lf 10403111059) (lf 1103463281961631756) (lf 10403111059) (lf 10403111059)) (node (lf 855787295844155546) (lf 7674638259462424887334) (lf 855787295844155546) (lf 855787295844155546)) (lf 140202699612319) (lf 3211559)) (node (node (lf 6375612447) (lf 134703462531140) (lf 6375612447) (lf 6375612447)) (node (lf 15235342531) (lf 999913478834339920) (lf 15235342531) (lf 15235342531)) (lf 9076870068535266394278) (lf 3440993)) (node (node (lf 11745419427) (lf 6272613642368306118676) (lf 11745419427) (lf 11745419427)) (lf 59928820162635) (lf 974899) (lf 125358016593996))) (node (node (node (lf 112710479126669) (lf 116561118134336) (lf 112710479126669) (lf 112710479126669)) (node (lf 105564995944592) (lf 1044936279357980704) (lf 105564995944592) (lf 105564995944592)) (lf 991321) (lf 1153061708849987774)) (node (node (lf 116558232961156) (lf 1103503964429336596) (lf 116558232961156) (lf 116558232961156)) (node (lf 96114251527134608856825886) (lf 7969930279830390702118) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 1859683) (lf 3473717)) (node (node (lf 14966841503) (lf 5682263784414951669772) (lf 14966841503) (lf 14966841503)) (node (lf 127007486189767) (lf 972891874627551300) (lf 127007486189767) (lf 127007486189767)) (lf 128108608659657) (lf 3391859)) (node (node (lf 102816082665643) (lf 8560036929110215540756) (lf 102816082665643) (lf 102816082665643)) (lf 1695823) (lf 1728691) (lf 7379472334386467536924))) (node (node (node (lf 1302673) (lf 139651399532616) (lf 1302673) (lf 1302673)) (node (lf 12416606359) (lf 7305676355290286866468) (lf 12416606359) (lf 12416606359)) (lf 104576584816600607743361050) (lf 3260681)) (node (node (lf 120409073885339) (lf 134701180813348) (lf 120409073885339) (lf 120409073885339)) (node (lf 9371810785588751483038) (lf 999900284157935664) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 13134568226422340206660) (lf 3522881)) (node (node (lf 2617548835) (lf 693631312992616460) (lf 2617548835) (lf 2617548835)) (lf 48933703852101) (lf 130857723248810) (lf 3473789)) (node (node (lf 97318390292645) (lf 5903651740395191353366) (lf 97318390292645) (lf 97318390292645)) (lf 14966972619) (lf 2023655) (lf 116558702215196))) (node (node (node (lf 5436088337) (lf 8486529211176512684116) (lf 5436088337) (lf 5436088337)) (node (lf 1107989974287171734) (lf 7674701308757696561188) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 761885) (lf 3326229)) (node (node (lf 88521223397517) (lf 1103490772168654896) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115288670369) (lf 108863999754308) (lf 106115288670369) (lf 106115288670369)) (lf 128108608643271) (lf 3211601)) (node (node (lf 368677) (lf 8560054939110678544396) (lf 368677) (lf 368677)) (lf 127557845983430) (lf 69826438291503) (lf 116559775957036)) (node (node (lf 1433647) (lf 7010483408616565243930) (lf 1433647) (lf 1433647)) (lf 114912656949392) (lf 9445854497302812360888) (lf 8043699245025388494892))))))
set_option maxRecDepth 524288 in
private def p26135 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d4c62e464b8ea6192a370c7530de51b7e37086de8d971b8436546c38dc21b0a34ac6e10d291c8639187208e2f1c8c38b470d8e461c32395c73d0e651b5e39e872a898b1b5c26247058dae1c12373c6d70dcd1c6638c873a8d371ce434d464f8eaa193a371c7550dc518463b186108ebb1d8430847598eb21842392c75f0c2119563ae8610898b1c9426240078caa001a328c651000d193e32780068c97192c0034ca38512048c10582bc97ef02545fb4c9d8232327263fc3d718fd30d63048c348c53181c3144bdf8bae2f7a5d9c5c317652e262e18b88975700ac5d544eb8b8a13aa2fec5c30bf913a62e284e889db171427644ef8b8a13ba214c5c7085110962e38424884f171c21345ff8b8617fa301c5c30c0518062e18600972f0c6c5cb4ca1844e304a64fc5750c3d327604980f101a1326e26a80149933192430f46b58e7a1ad261cc57907691b560918c388d1f035c34781bc8da317ec22946af826612a2347c6af0d1d1a8638c86d4861f1a843a186d0860f0c3c30b83068df71b5c37d46898ea61a2264bc091018d32560fd8c93810a08f2648c13919111b4e097806a8d57017c03184aa8ce31aac0de405d80ba19c439c86d30581323e338805c991b0234645c3d700d532260468c8787b201aa5ffcbff0071321610d823c8cfb1ce433e4c8386b20fba335c2e30295193602e864d0cd53206374865898ff0dcc286834898fb0c641c64c7b811a31da63cc6eb0deb1d5437a4c77842a01aa63ac08902a531ce0428c71842e01aa637c06300d208ea636c019007119ce02e867318d71c6439d858498d3018c11e4c6787820c64632c359067119d633a805c98c7017c032823a98c3017433887390da60af262fc05d0ce21ce436982c298bb19ac02e4c5b85120b0a39fc13d050116ae3ad873f0b5531661b883fc98af00ac05c4c55803e0da4017466d800e0174336864e8d631c643584c53819604ec13c4c51812e3132627c06907f9313609e80ca9897025c62346e58e861b92624c16903f1311e09780ca8de31b5c3784bff97fe0172622c02903ca310e0b4818c98830bfc1424c3f98460baa61ec26106191d9e0158766987719743334c39812a031a61bc289037130d623984070912116a619c21905bd30a60328c28986306d4353874c985f026408a4c2d845e0baa615c2b705c91b1e3ad86c68d3301dc08d814b018e1a0c34c46af8e721aba614c05f0479309e044823c984b1c1436b8668980702140f48c0298471d2436e4c218bca307e30887470eb61d62353c73d0d4d30762e485e48e271d6c3894c1b86e60fe23a4c74b0e913066339805c8e131d6c3844c1784860952314c5d1092618a260ac24304a52fee0418bfa8cf319e43aa865a98270f6c0354c1187ce129a3b3c16703191a8e12187668afb19c4351805d0afa0672607c1bb0d57017433686aa8d531d4c3544c0d82c613e40ce4c0b8e861a82604c6990cbb1d0c32e476784a62f3414646c58ece1b12603c08b02b130161298bd70bc919963aa8664980700a40254c018eaa1aaa5ffc66b0ea6198a337c66f00b92ff602e83390cde1bb63a186ec8d6f0f5403546538ca60172341c7430d05194e3388685018d08c602e86730462194c35b4bfb820e2fa2340c7530d012fae02e8beb0cb12fe639c868e97ef0484063469d8ea61a72345c7550d151ba63a986e88cdb1d543364bf58cda01725f9c2f705bd2fc634087530cb12fbe3aa86788d4b194c35241978d4a01743298672831f063c005819697db027c0764beb8ea619aa5f4c02700952f9e1118be582ce06925b2cb650bc52f8e006801303192d9e2e48b6697c3019c16f44238b8e108a5e6cbcd0d8905c60b881730b812f061568bc097bf170c22485410bf92f762e3861e97b700fc1de4bd98b921af25e2cbc50d892f5e3a386bb8eb61aea5eac22b05c9193632686fd8dfa0fba5e9c06909512f462ec85c30c8e0a0c3004bcf82da005235ec6070c51195e35e82e70cae1b723b2c765179b1d9c35c4bcb84aa2e663088b990d791c2e3a5870a9793175431e4bc781160c42383c7070e231d9c3884bc58ece1d123a0c5ab0e2a1d2c3a04bc38e961af25e0c14f007e04425dfc21f03992ef62ba83b4977715c45dcc39507692ede2f183ff89721d243a5871e87eb0fd403183fe976b17142114bb38c8617fa5d8c439080610625d7c16b02d20a825d6c3e317152eae04d80b896fb0c6c5be4ba98172003c0c94ba7854e0a825d2c05f00c6128a5cacb950c051b363a986cc97471914155861e9743018c03381528d0b1ce43424b9f868a2e7627f85090b812e6e308872917331d2c3ae416d82d605b42e04b9787ba0d0a5cac5d509412e4e2fe85d706952e461f3806a971f02742094b8d87b22e2e09984a29713175c301415b812e02ea0aac15b00be0552302c5c30c092e1e2e185d50c012e161ec83fc970702245c0c2ff04792dfe10d859696fb0f741cc44a58266054a250c4a500ce12825bdc61105ca1d643ad86da96f315e42d88b77855e187a5bac2ad0c3d1d5e22c86110e221d9c3ab4b7382de07325b8c5e509c21d1c393c75b0e4d2dbe0ec86110d6a1cf43af4b6d8b7e16dc09a813704f52dae239845a96d30274053810e96cf17943138b658e8a2d8e3b3876496c3029c0734b5f8816103400a4b5d88e61824244840708b1) (q (ReplayFast.packedGroup 6 0x37c087471f97861c7a513c1ab0366289a714c2a50619271e4e381ab136d389e0d481a714c938960d48ad69c4715642ad851c9a2304746884e218b7616fc0bc4e1f84920a9c14e4e1d826a032a70dc423017d38661e0839d070e0cc470bc6e50ded38561f283449c2714345f24a31946206a45164e1180ce018c0ac4e0f8b16133c28e4e0d8bba18f2039c20700e619ba232c46501d9382e154861e9c13115c06b4e0786461702702c46716f9380e104819c9c0300ac2774d339a6617a26ffc0cb050135de1528d769bfb1dcc05887a49bf7176c31d41f786fe07dc1c04df98bb2151c2fe4df78892108a6e9c59d0b3e374a6e7c5dd059a373a6fac111021e009c0274df3872a0eea6f3c4c71bcd37c626481c10abd37be239848d08b137b61578579009207e26f5caa706a62aa26f4c6470bfd379e29f84e88cdb0c643364de58eba12ea6f1c5710775378638684189bbf15ec3134ddd8e8e1aec60b4ddb89c2376636b86be9baf2e6460a4dd58e8e1aec60a4dd388360954361870e9ba310242384dcf8c8a18fa6e6c4fd0b81372e39286d709bd2f2e1218bca9b93123422d4c3b803200bc61d8c6c92c703dc07889628e171c2c32a4d5d9aba10624b6c0f512d9371e10e816f0349371662a8dc397e2031a6e0c21717c936fe0ba81770b8136f61008c189b7712a46dcc05f07f536de04683fa846f022417f82369b6b0f2c3794db383662aca6d8c0271b5f02140f0804e9b5b04dc14b80e49b570224098806a9b5302246d3c13300d536961f283489b47085411d4da1842a077c6cfc1690399216e29b885a90af14c429588569b3b0e841ce894e9b3715942b883989b33022c04189549b2f00ac05f4d9582420254068475d8e421d7264bc025192d364e10f806a9b232df46c7c5710abd19e61b384170cf200ba6c6c091012a24fa33cc6790165362e1d983fa9b1302940764d8783a6058c0dc4d8589a2360e2ef85c09b0308040b081d10375357e1ee8d5e9aff0a5c5df4d7d856606dc14d4d7b83da08fe042804e847308fc03082389af32f0c36e4d77858a092414d4d75809204526b9c4c109c135c62018d6f886e106a6b6c42b083535ae390876c9ad3191c30f40c38132039205ec0c3001202f26b3cd510845359620484229ac70f9c2cb4d61810e0fea6afc31b06893576386875c9ab711cc25d4d598e121c9c26f85a50831355e20484269aab012406f81129aa710fc25d4d518b7613a2364c6c91786305a6a7c1c7174d3536243846c9a8b10ec6a2841a9a9713242ae4d49872a11aa6a3c71d09713516386874f0bcd1c2e385841a9a87087c16f4d418e8e179a69fc5c5193d34f605b84269a77133426580149a73111420d80ab022a0ef40a083eb097934de204846a9a6b0a9c30f4d3398460b9a698c2b305cd34be0e3855e9a5b18442cc85e69a57071c14d428f84860a3a694cc1f0bcd03ee0a380fa9a4f30d438a8d258e92179a691c3cd0de53486041806a9a3f00240c64d1d978201aa68dc02b032534661f1812d08ca128a643c1330116321a68bc02100e2344c68ac73d0d02198a689c0f70069344610282e30579343e267855c98c308141718c609a1b01cc1d2802317fd320600f8353067232040174d0b826a027c0724d098af20eea683c46516c1341627985809a07086411d4d01824e031a67fc07500460eac01c4cb98ade32e267ec0e501d2029c2354cf399e6041c0aa4cfb8262056267cc08d0475326e26b8c9a99ef11542514cf587b212a2287c011013602741a5850f0a2a1702679cbfb020e009c0f680c30b8e0bf2678c31f063a1702338c20b051219c2677c21905e2339a676cced05fb0c1417e861e99db08f411f806900920fea675c3d7068933a6202845899cf023411e4ce581e6052a671c73919c3003c05c42fb85f6187a66fc01906c60eac66ec02f19b730ec01b4cd98ae2158a66bc4c909d1335616f82a91989334e239865499a3086c11d4ccf80ca0542666c219184d332e106866e9993191431e40018512082c34486a9198e00040de4cc78512048c0684cc584920a82661c2f1043208f2660c2c900d52e4609f8b90997f15cc0fd4ca182763282659c3e7196532f61f1834a9723089c5c84cbb87c60d2265cc4c90ac519ee33d8666996f04ec3ad4cb587c60d0a659c639194932c634480d2995f090c1454cad875600da655c3d7068532a6282834a994f0f5c1fb41f188e212aa0f7c1f103de187a17ac2f50c3d32961138596992f105c0594c83827e128a2c1c7190b053196278834a98bb0a1c068419582da06525d4c07906d61d8a5cac315067107de1eb834a83e707dc30e81f28c63089c31882de972718e42544b878ae2187a272cb9b09c909963a18bab0172139c04e82650b812dae2b981f896cf184436f82e68ec70f1c1f747618c862e1a3afc75d0e4212e23adc097019509fe2fd854a84ef09dc2dc827e8afb08442be47598102320a3aac60716cd1d4e2e18b928e97170c5ca474380562ea239ec11b192d1cee1e18c648d47182c351473980560632230c60908c11176304845c88b3182422c46258c0e1892145c60b0515117e304845e88b7182422d47338c122daa147c60b051d0a36305828c8c4f181c313462b8c0e18aa394c74b0e511c8e3ad87588d671d6c35946938eb61a4a328c7430ca119ee3a1867a8de7) (ReplayFast.packedGroup 6 0xb8c5354f3f81be0aa47924f3d821e044c04181589a5b1d446964f3b87763ce604383fc9e6f0a6c79ac5570b81351e2448d4716b93b2e0a7830c9c5b10042d48eca8c4f38b43134dff858a09246ff4f3382fe094a798c5230a3e0f941a14f2f8aea379a796c5c50aea382a795c49316cb10fc5b24ecb9d96109a794c16d03193c9e0a0810e9e4b092416b829c9e47092416b829a9e431c8c36d82ea9e3f15d42774eeb8c863baa5b8cb710e8e169c71d4e338b3e38ca75ecebd0bd13c766ec8d7281f311fc07c4f1b880e1162433c47d08e6219a435c47308fa21aa78cc5df09a617023f3c47308fe1f9a789c5bb0b6e3c4a78bc04507793c560d48aac9e2706842934f1180ce039a787c5bd0535095e12b80ab084d3c3612482d305351f5623e847f0fa93c2e2048f098056109a783c5c304923c162ec85c08fb711cc23f87da9e0709241514eed84563bb2780c6d71d0937862b587228e5b37843964edf9dbe178a394c6c31e011b7639486dc9e03167c1294eff8b5a16bc28e4efd92a23bee21989589df3124c3124d31828234c277bc2b317a93bd66ec82589de70924778c5df04f93bbe23485c09ddb05041754eeb8baa18ea703c3211c0d397672e86109dd316c430f4ee7854a0924162829c8fa711ec23f847d0fa53b96014804c9cf31f84242886496cf051c5b34695888a0ba66e98e7881f71a5436f8147054e2e9c14d80cd056603ec1748031045607e2771c1851ae539b6736841c998b039c6624ee185aa0a6a76fc7470e262d7276ec3d507f93b6e5af84229ad735ac25c475d8c0e1d7276cc4470f313b5e2ce86bc9a4b17246924ed5855635a2769c09901713b463218e9e843f087c767c13705bd351e3898d46851f03341474ecd8022003405f4d39888a34e42f44ecb81560952764c3f300d530fe61f85e69d8f02ac06681129a731d1c3a787090e4234e25e5c60b17952f1615b8c1d178a32ba762c5db0a4d1d963b286269d8705ec2774e798bce35c63a386bb0e1239e2383cb5d0e0e35c2760c08b07f93a9e3038ea69c9b1c8c32a8747178639342f24e618a7a398275fc0b10ef13af629287469d7702043264d458806351238dc7110e353ae65e187149d6f00340c94eb58b5a187a759c12d06193ac611a81fc9ad3170c6b44eaf80ca05625e6c28f179a3052756c49309753aae293851f0a820d0a6a2c0b10b9a3512461c18b09dd22fe3f680b1111122d645f88b50c46230a754c12d00d53a9e391874718393a9615b86a290b3110c22288589d47085411e4ea18e8e178a07cc14701f114861bb83710a413a7e2ea863e9d3b051c4234157825a055a73cc41b1cdb16a412a4c1f983e17a2338c1230ce1386603e8e6c94630c5c70c4a27944e28c26ddc3d91b75316e1058c5a9a0b0f44682450f87ca143a3acc3c70eb1392e1f58e4a9cb715cc73c4b379cb62cda704c1251c11362e0438d8a90b714ac42d4cad80ea32b274dc08d194d36ae10c8daa9a2700846894d558552355266fc07519bd30de1058c369d330f341c64e97879231f2606c20d181939a61e08e689cf704e473d4e95827239c2733c0211ccd3a4e10d8b829be315cc6f84e1d813e38726b8c47b1ae131b60378c6c9c1b19147064d4b8ade352a232c13908c939de2808e769ca3190c7284d078272341a5e4c64317912dce10e8b729d23037c2374e8f88da16fc1504e8d87ce3a2e110806a83b7061c0ed4e89849209e2743c615084616dc30042cb859618f2706c2cd1c193a1629781810ad635ca741c00f0012064a701c5bd0a45366e6cd855e97e316fc13e4a0797e200ba4b6c1631c0525964b2896d140d39663d887a1065e1e9a725c3591671215e72c8e4a90ab216442b885488cb029c2324e8182d2064273fc40908d9030e09c80c29cfb134c00a4b658b922d943124e69862e0e741c34e158a0a385252aca55035239a273dc3df08ce129a3e3c57109aa0e4c2ae432382fe06143e3427584ea09c40b885c10646005273cc1c703e939de2da85af0b7605c473ac2170349137e2b484de9cdb03dc7364e7385f60a123aec75d097939c623380e692cb03dc07889649cdf38fc2124e6d83ae00d259ccb3906c60da45a64b39966a0db459c41098212187a735c369123d39a60d38a669ccf03dc733464f82c6193a733c071006d02ce0108071016539962748e638b76109a730c4c709d10bee18082fa9cbf0aa40734e5d8d8609625ebc5cd0bcd2d462f28bd704a92cde5a88b3706de2ce25a8c36706d22d4272dc35306ba0d6c5a24e5986b60d641ae8b569caf0bfc0ac4e5586b60d4c1ac8b3e96932d241b18b369ca7079c39c4e518baa17f2727c0df04920a72726c59f04a9392e725836b06da2d42725cb4906de2d32724c4c709d5391e37a869e9407114c5a845258d760962290c5250b6a14824b4c353160502ce07b80b292c3258450180f512d1258607b80f112c139162e486249c870e542ae4e418af201241de4bd9856e2f6271fc5b70b7e0a0271ec319070d38ee35d82529bbb061460a467b9bba17a2059c0370cf602ca5d9c5d5176538ae1548e2a9c73007c01783330dc6196a71bc35906c62bfa6f4c5d9050637a271ac5770c3d279621789e499030c546404a5594aa06b454e4e339bb2094a718c6e3066138be0ac82ad02a538b617286df0edd35d61578d749c57))) (q (q (ReplayFast.packedGroup 6 0x40d609c80e48cd31b9c33450338aee13a2818c4c70a7a13aa817cf3d025e043a3cac3dd06360d2a3bcc795028e1de2816c21b18d22dfa503c56f140d40ae1e985869c670e542384b7196e2166c7194b7196e21792174c0b109060ba26adc4891ab540a61e083ee9cc31854730476b887e1daa813c3df073140962b88d68a0471b0c60a50218a320dfa6b0c3af1ac1407e22b8a0aa03b0aa414e85b3203715c47055019825a022c35b4bf382622fca7f4c01b012603c403b80d31fd200ba80bc25d04d23ae26c8c31b1b22133c1a54cdd86ce0e9466e4177839a05dc2ae4679813e3a5217cc01b0cf10bbe17c82ef0c3d345668a8e66940f13242af48618566218239ec0770e7a006c503469588f61a5280ac47d0e45404e04082eaa0230aa414e500f87061572806c0cf18690a36121828c981301dc0a58c09005d402e1a98b4297372e6c26f50098b7a16d413e4d2b854e34aa803ce6309dd401669781c71e1d34be2b98d2ea00714645994e198042386262dc12318b540060248d088fb711ec3ed4fff8af2230a72dc2a71cb537ce2b88df29d370dcc74d4d1380e2344a630c11d18c133b60438cec9ffb0d8c00f802e9ff708d4119806a9ff3176c2ca863c9fef02c460b4bb189022ec27fac08b18253fce10d8da885a30b44167806a9fe3051c23f84ba9d6300f47584fef8abe2dcc293465784860adc32b4fed8b6e16e40544feb899613a27f4c68b0cb5145e28b85c09fcf04fc16f4fe58bbe148a7f1c409081a03b27f0c09d02253abe0308eae9fbf04b40764fdd822a044404c8d969e87005406d8f429fb72a4c0d38ac49fb3124c3af4765856e1d9460a4fd784d617027e3c2431f8d3f561428b109fa704e40864183830630527dac17f1f69351e2398d469fa3102c2134fcf82623ea40ac4fcd856e3d527e5c47b08fa21927e4c13f05393f1e15b828c9f8b11ec25e4f9381ba3e4a7e1c0ab1d793f0610a821b0abd3efe10a81cc995b008c6564fbd8b7a13a27ddc13701d9347e0078d1e9f730c841cc4c5398a609f2221c4c90885195e32b825295bb2b740d48aae95ef088c0d24ac995ee06a45644fb7856e0b9a7dacf551af2305257dcafb1646188c5934fb38bbe3e3e7d385c09c4f3e3c7138a529f6305fc0da4faf82fe30527d6c27d1f57028c2e04fa980c2017c16f4fa784963e9a7c7c1ad1f1d110e221855e9f4f093400a4fa587b20fda563caf503522b1a599c22503492b4e5698b330512286a7d1cab11f4306a456f4a77955e069c53b4f9f81ba11c27cec13b05bd2b8657081a915653e6e5af8015016a10927ccc04907713e5e2df827894772bec56e82e314750a2e15b828a9ecf10dc7b347af89121eba7c7ce2715353a3e09e82769933176444e4b65813602742e0489d849a09e2447c13105bd20d60d981ab1535129e6ea8c1c888715cc26484e90ae63e3c2b982af0b8a110c7308c98888713242b9856307c2165c0c58189099215cc2b183e10af60184032821b044a089c2218397002a037420884a908d9110e2b98ded07f613242b18cd50732129c008832101da13242b985631bda2df4157852919aa171441a85430885217e2fd8b028887187c2fa85f70846110c2498afd161e2c7c5588a11159e2b7c1e180810ce3058c338444390be222c43a83ed088520d60bd8b65113a223c41a8899091a30542e78e8e9f2b00f40884f93882211b27c8c5cd0bc92d962e685e50e8e1aec60a882d106f20dc24c8b649f1f0abc0fd81f5007a3212747c6b90d862d8c3a886250bca227266ac2af099215cc0e3855f19823e3c06f8e8f053e089c31c813f19a9110e1948443167d3e3e2e284c90ae6071c2af856307c23e441cc83211f1d3e4666084c90ae6071c2b1855f055e01244618ded072607ec10d8189047a022400a80db02213e3e0e382af04923c8c6c28ca5053533060e38d76858f0b1c6604f8d843618f23bec3ad0c3d10e621c877c9f17037c23848038302200a296c52d11313e262ef851e9f0f15042fe42d985520b6406c829c9c6738cc2704e7d89a239f27c2c0df0539349612c80ab0851193603f864c8ed718a4692876a9a4f10fc6934f83870611627c0c0df1dcd3d660668f589ed33da435c4f7f9d9601aa425c32f065a212a6edcddb1ca13df61ec84a29d3f190c74f8f7509453dee02281149ef3061c11781d89eef11ec404487b88f621ea43bc47b08e621da7bac64317920f9c74f4f7387be128a764c3f11d91376e12985291bb5374606f8dd09d7333c41a542559d7209527b8c10f02223dbe01380be9edb150c7284d278b9a349a7b5c08b02b2019c1fd4f698e22116a7a9c00b1ea520e61f688389ecf10f44284f6584c20a6a7b1c4c71ec315d42744f499e9211c243dc47310f53d7e007801308253d762db84709eb7018c2544f598156043a5d8c32917613d5e23e88629e4f03347934861890e18fa2f3c47b10c10ffe1ff85e69b07043c0898083009d218623e847310c134b62e284c71b0534a669686c304a6168c2cf8d289b9310146e44f55845e0b921c7c4a907b20e3c1da4f53801e02fa7a8c25105351ea621b843f0f5121f6239887c97b7022c5ed4f4f819609da7a6c45308453d2e22984289e930f7c2544f47884618546a84f4585523cf414e8131021d3d0e128829c9e830f9c5c54251849e094400a4a219442) (ReplayFast.packedGroup 6 0x24f409e812f12b243cc4a04e158636385287ac1a9128943ce25783fd06ee255a36ac06700be0ff22bec06700be15f436a893f02722564216843312ae31644a8457d8ce62514107811700ce019434386850d421a940d381a9128625244a58cf919ce2e0c0ef82e11282251c160807702c625b4310857d09e22dfc4ae50f183be33e2874c67303562512865cc55129d405e2ac8946997f14340d24b8187a22572339c11700ca19cc5f28dc7128632fc4a381ad217a25741068949127a252c879826119ce405c4aa8941219601ec09690e88ce72e044ad811709e2141c286895d12a20f44878893d027604f4097894d12b22504109862300ee19ca878cb8112b614348708959027e04cc87850f3929606b44a482ff05e243c680b8940a1c310cc4a84b8180be01940d9894b1292099c49e90e11702250265fc943036206b44ad8cbf129143be18e8426a1db0dc45cb50eb98b6251a871c37707f9405e870895b00ee2534033889f21c6250c0d68949129632fc4ae90eb12a2143480b4cbf80be01942838cd1047a371c1558cbea1d7045c10983d10866256409c90e99b1a194a871d0e112b601dc0328e1317ca2544278850712ba0f44640894ea1c301dc08b90e112ba06c44a190e912a210cc4ac81391b1a438a872c1ad1285438603b90e5127e04e44ac83d321c2045c4a78beb18a943a6032851917c9439e0ef823aa1cb025408b90e39b8a253a870c20d0426081c4a3894d129243840d88942a1c30b546d050df88c6366a86ec519174d436e856894ca1b30814109894912ba02341ed8c70a1af370485e8942a1ab022436950d387820c5c1c450d180d20194310862309522562867c2e30de61a5c60c86a104ce3444651893d050e24fc32990a1011e430a866c11b21993eae0508faaa19b24f408e82731299414604689552196069c4a2806120a2254486681a4a0a302244a0811b011a25540368359086641444ac86590cba1bcc85f820d129a32cc4ae50cd8026018c1a550cb87820f0c864c9530f2a25420f8c13f0c7215640f850c783be08e2862c287218703bc07250c1823a081437950bf841619ba63dc2030412252463d894697270f6c5c950bd834e42ee4a58267128942e600f894ea16f387449f50b585e2252a859c013068542be6138dbd85fe252a39ac1a9128a020439a86ed0e320f4485784f11b8e2f944a382231b7a2534093893d2163099c4a550af9b9a1cea856c261129542ae1a9894ea1531c642c050a784c6252a852cdc7128d34162798357040e0f0c6e683390dde1c646824dcd862a253a364c6c90519140e2818dcca1470abc01e8114944712dc2568a22a14301dc0a5497b854e25ea84fcebf0f551dfe3bf80b10ee1427684e89d1074a255284ec3ab073a254a801c3e520061464009834aa103113c4874c3b80de30ea37fc02701811bd61ce90290dfe1bd41c45029873a40a2426c623109930962e18285116524b62e285c30b8e10dc21f908092572324496892a974f0f941a54ae1984a0fba4facdc71b8207ea4f7c9bf14f6069c55949bf835606c4529497b974e04dc14d4835906a2b824bac9bf144e25d44bd81a913e925ee4f7897a92eb06ac0d989eb1a2e25d284bcfbd031d28760d881ab1439271e0998158937f271c84b81a9137d27d64c28d1713e927be68b89ee94bb02940724999933229724cec4030876106a4b2c9651339426e142827aa133082c3295097835606cc4db4b778af22dda5b3c5b90b7a147259cc47f16cd2946294835d167126660d581b303622942336c3c90cd925864b089989c0716e4701429f854a0a7a830c5db099e418284ac4490851398e7318f1ea127183c82fc53920bd3dfe1578f7e918715dc4615091838e0a9c72d81fb010a0132847c4cd03123c7a846cdc71cee157a83fc5c520fd421e8438932994b0f84652508b86c62492844c4871a91421e1ac892e9c771c9c71d85a709c542162338b8aa10701ec03c890082cb057c0b28252a1030614441507f83d2063a83ec5a704a541ee2e285c30a993dfe7fd8f7e9d4315ac75050798cca00da83bc07b1ff9216642c8882909f216442747b3830e1eca496c42f085a24b23d7c4930f5d41d62ef8280a0e7133c2af4191838e072c0c85071830a129a837cdcf1fe6383279bc2991a0e3cda836c5890abd41ae2e38b76a0d3171c833c27904fa04ec7d680ca818711c4061846a9d43061c5b8485f90be2cfa6accd591d4141962e0826d0a4d418e0e18ba6a0c3162428e505f830a2dc282ec5891c193fce1f38ff2a0b716247754e91872a3a4282cc3e707be343a7e4c1391f912a8e2ed85890a3d297652e81a9034e29ba52eca5d035a2a8a82bc61d022141560b38d1a976f123472240718b9a12245db402181ee008403880350ada399a70bc3170712385c1994eef9dde0a825d5c02b175602e4071829c9feb08847fa4f978b6e3e5a500c3d70691259e241872292bf257c07a80f112cd257e4af80f7140126664cc8950933b255c4ce80f3135926664d480f31331414e82985330a72224a829c8950a5e2262828c01d005d413e0d2826902e1413600c8034a0972d9405c504982da346a823c09501a5411615681109b7f36fc0e65043826e0a5c67e50418236302281fc45501cd40f66df8bbe93c304744f0503b86320f2419c5039803200ba81bcc170fe1)) (q (ReplayFast.packedGroup 6 0x16c60c871907ca257427880c68547103421340c78926161202bc0110686031c342865f00ae2514151894900f20e344aa80791ff90e361b990cb12b50a8e007857d0546085c1c64057818e1a1432f81a90a06252402b82a28a0706ac4ad83731ffa2552063c671129a031c02c82a3129243d41118502818f051449e808f018d19c60a2893d011e3402151c145127a016c04780110ce2086c10b8219042a25744a2894d128e049c151866f00f625541a1837312b613d44b686a50d0e3402338c145127a016c047857d00d601b404489410236194a281c145127a003c44f8129023604844ac8941127e3464052851b03490e36857895d0a320692151cc0b18ca25b20a2c145054625741128945043643a2151c503028a028c050805b113e19c44a48217128a0e34151894b0356256c3488b9d12a11a462be83d117ea01ec03b895512820bfc60342a3828a19c44a48217128a027c49f8219129a08544a3828901420a8c348895109f21e22348c14500d200441a5438d813e24fc0a28671129208644a68215128e0a2410b894502c6016c1c64671835242ea281c14500d2027c49f8119024625044a68dab044643d44a4426b99de252a0a2c145214e25320a2c09f127e016c091814502be09ac1df83e507ce0f8433a895112b2254c37d845718f909ae0a290b1128a028c050889f04d6140c87c438d980206f2135c14502be027c49f90b1128a028c050801104d60e3439b8952871b00440a28691174e25440af809f127e016c09190b1128a0284051826b0cea1bec18c857d113e0e3422a8bbf0b82155c3384bbf8c6a12aa348c14502be027c49f805b024642c44a280110142028c13586750df625645df895308ae0e3418c8690977f24fc39bc5590ce319c44a3426b84d625641e78691974e2542135c89f174e254413583c912a509ae2cb8555032318d42e0415f8afa01b403d806b07b625520a2c09f127e048c858894500b6023c2be895d02be01b403d806b12aa0f5c1ec895112b213e431181450e6e40aa0a2c07b12aa0f644ac83d512a6115c5fc80d301de05145d0894082bf257485e809f127e016c09190b1128a1a4433a86fb18321c64008815f12b2064427c84f512a2256c3ca90e512a6255422b91068323188c02d902a82bf1a440088cbd12a2252c858894509f2027c49f805b0246306435280a30142002444f826b12da06742e0894702be06a44a18949099206446d0469187a20f34864451b8a26146c2e0451792aa02341c5c1b31291016e1c5895d0a2e254402d857d113e093434885890b1607c40518411127a12ac77d469180b607fc31bc00f03490e2e109838b1299145e02d90db00b6004410990dd12b90e2e856805a83e3144428b405b928a08244a3820f129a18dc14b8bf3042225742be805b12b218e40f884110955016e4a28209128e08444ae855912a6083c4a68637052e24fc1438c7b12aa016c04784571c121a4437d8d9d071518de4a28203129215f40ff8bf3041e25340358209128e08444ae8011001e227c5df82351a86093431c86370b1225640518ba721c224f25f9c94518f625541018949041e2534108895d03fe0f9c4ac8f3522122fcc87b5109842225741f0895307ce256463d89550412251c107894d011e0a1c14b893f08ae382434886fb220f39a44a74f358422163c4ae4c7b842225742be83db18f518de31b8f34a20b04ac131894ca20710447d950fb80260d2c3ca8ba7068e43ec4a2816f02e6159287dc3e312b243e4878c375095a255a872c3731955437e2a2905312b542de1258f131e3142be1e383d112aa42966468950a0a3086c035823d07ce373a39dc949044a06cc4ad85070d032f948724003824e01ec85786590cba1ba434080c7000641444ae900312a20f0c39d90bf09e24292857c07b1ff941461e382130cdd33e632c86f3186f2534093893d024642da327c57d019506e632c86e90cb60d346778373129a25444a7820f062a41444a381630c9e023c0dc821b12ba0f4427c8338837341444a38cef129a197c34d86590d5215f46738cf917060b840e78941037230dc08e8287127e430c0a55051842a43c213ac3df215e25744a8894f07d615f444f837d21f613c427c89451b82085c6388e77128600b46e381a5128e003c009905121be09d449e50fb878601ec64050af92a2253c10d90fb215e250287dc3c300f643ec2788c80a1f70f0c03d85591966251c4a6811d041643ea7ebc24d01463f5a609c21b1825440603c802ea1af01dc0174e57811a15f472b894a999b435c095811f129a250485a8ccca1af08341e8910100f630643528433127a435c6068944a20315f4219893d019642f612680a3217a34b47418942a1fb08340dd50f389e243cc4a28217047a08ec15589f50aee1514141894aa1e715f427c895d07ce19ce10d806a8afb15f44aa807b0ce60f144ac813d027224f449f8bf70d0a197c7fe4673a1e625042be89550ce6251487e820f129a04fc2588958a1fb253c2be895500f643f287fc66f0cba3ff67fe894ea1e715f44aa807b0ce6251408b812f025a04c4879893ca1fb045c87dcbeb1ff943e60d5895aa1ef12c44a050eb8ab243aa879c94d1b1a083c3294e15879e38544a8457d8ce625142be894d129633bc874c1a9129138561e983cb12ba38544a9457da1d2256c033805f0afa) (ReplayFast.packedGroup 6 0x25741c6894509f22544278823306af357c4a9894f07d60f3400f8363213a385c26c854684670af44ad805d06e60dd44ab89550afa12dc0ac894080bb0e344a284f1057a256c02e8cd10476257403481ff043213e44a8894f003e08cc2a383451abe0c4c4a9835712aa3a6c2ba83ba86af0f3403d83630de908ce15e895b069a0dcc4aa807b078e33e4108d0d706ad01761c68945057a256c2be82330e76255402e821112a243c44ac83e300d5084615e838d128a08cc39d8955039e256c1e190f30422251c0ef85108423256403d820902c642d44a6812b181d017615e838d128a08cc278895b0a96151c02e895109f243cc4ae81a71286077c85a8ed116fe0f8465c405d857a13c41c689450e7625542be8d5f00d60f8c02e83e512b901764ac8953078201ec1708211216a2534311812b00b91cee2be805b12ba13e4852438d89e20af44ad82171b82371c1c6895519ce08ec15581fb0aee151c86f837717a10e3627882bd12b6371c4a3857d0e76257410b806b071a254466690f312b11cee10b8cd1047a0aac2b989f4857b0af42788788871b085c342838c857b15f439d81ab0f1225144a58c7104d209841df82bd129e0da44268c8112a121364a7894d12ba0f8c1ee83d7067e256432083b7213a21325c5c17103491cee2be821b0e7601aa3c4c1ab036225146e089428e7715f40a2895507c2254c1f2895118ce1bc4330836d00f642e401747379292250c38cc21521cd1bee103866e8d4308ec0e790fc8d230f0c1a78b948d0f13c42c046859b82250c33a81b112b519d687d8cbe87170f8c1a5838b12ae0dac03d83130636253c4a9867187821bd21c5c3e319760dd44ad838b0afa19c46384003929619d44a48217219a01dc2be8267000624f44aa8685213236346488c8d1df91a16046857d077e31c233ac20b219a01dc2be81b31296256c8678675217200bc342894e8ceb0b8c32c86750d9a0a1c6884685869a0d4c70a895112b2143465d467580ae15f432c865f0d9a1a6c65190a1218624fa338c08d0ca72554327c94b0007099c130893d0006253231bd0f50b0f255c133842f1279161626484ee8373251c08e90be80b706e402d4517844a01aa281c08b07b6438a0dcc95b07b6227c046821b0a0606e41fc894b011a339c17d8579047506e62838945069a253c00f894b1d26250403b90d7037214460d389428a07086c04683db113e2dfc673823b0ae62e8a1abcdbd12810b0602b864e857b01dc4a08079129201ec72b8954846315cc0fe415f823e36d20a2c08d1825035e2be805b0436322202dc94903521cec4a24057913e015c4a880d7127e0294053805b07a20f3c1e4895d12b2254c2aa85c10c6a39ea02dc05b128a057c4ac805712a215f40a2807904622524034821b042a128c4ae894709f225b47238510828b051449e805b128a057c4ac80d7127e0af408d81271282253416081a9129236a417b8e108583018403486af17160b3c06e8156857b051415e893c832f065c4b6405b82be25641ab805b042e252403c8145127a088c4a681270cea1bec2888c190d4201a42be850312820b8c09384ab0c420b02288c0d7127e015c4a8845508ce3a5c4a9450386ae016c10b894900f2051449e8223129a049c33a86fb00d2057c4ac80d7127e015c4a882751716254c22a8e9686af051449e815f12b208c402d808f0ca6049c86d427587be4212118c57d00da01ec03583d912a9057e0a2893d00ae438206bc23101ae25740a2893d0242015c4a8805b011e15f410d815f04ea01ac04689550786194a13ac0d712ba051449e805712a20f9c77d4231929208c487a40d781ae252403c835681af09d4034805712a208c44a28145127a0484047857d042a08644a3894d051210cc60689590d3e1a2c67b80d686af015c4a883d1028a24f409082bd80b6023c329427580ae25441e88145127a048402d808f0ca6015c4a88145127a15f4036807b00d625541ec8efa8463003c118827500f239d44a4427584ea0af410e8223042e251c4a6851112910af6118863684eb015c4a8857d07a20f3c1e1895d12b225541128c890e7508c68568145019a3fb4118807b00f225544a4821719ce093413d82ff00ee2502118c4f1129a0d5c4ad85010a0e015c4a8895d07a205140668fed127a048402d80110012003c2be889f183219d435086f1086610bc4ac89570a0608c44a48c8912aa09347d9827b16be17ec633845104ea254a118c145127a13c44a6835712b6141c4ae805712a20f44090805b18321a842818719001e14444a382bd050e07340e7858700ae25441e88145127a048402d82b704610af60a2893d0242023c02d8c190d422fd43458c61057a03444a082e101de0552288c145127a0484047805b18321a845fa868b198e0a2465180ef18c20b840aa89408a0708744a390d118b50d5e4a680cd00ae25440a2857d0a52140c1128357077e0f0c28b806a86af051402b80cd0a52140c112815f0a2213c449e812112a2016c00880090afa227c60c86750d421bc4219895907ce01ac28b835706720c644a990eb0c42440c25545039fda2d9c28e85bb01510e361eb8954818f0294053851a80af051449e805b0022015c1df83e307ba0f5c4ac895312aa04a403d86750e0a031c1a3834d2052253a063c05707c625640a2893d077e04a41eb895500f6)))) (q (q (q (ReplayFast.packedGroup 6 0xac5e74bf183a641325ebc12718312efe15482af1f7d2e562db8bf0969339545a4836706d62cd25c0ce3716152b362da85bd0a61298e05b80b51cf9296e23e832f088a356243ec64510f913ae0d28dc1099a13aa4fac4491ac926f65c283d900be12a236ece850dba30b20bcc1a102f126162bc906a92ff131c78f495d9fba07f24adc5791a6925662e28e3492af0f6c1fe49558b12343c2b2857316e5254e15480df1b051e5e2b1855d0442165a220c44108761e5a4a8c08902b1253e0e58178929b09ec13e822317151a8626086a090fb21f431f45858ade16124a5c1850e4925261e183ee928f008c1988669006d1c9639286110dae1b0c83e84e0897f12fc2cd8ddf0abd25161c685bb1c65250e3b786bc928309fc28f4851887e2f5a425c84b10a20cac431493f86ee0fd249ec13f0c72227e1f384a887170ef41cc41e589920e342ba85851be600a40f2838a8a5714ac2e58c0490fb191418583091fe618f242ec9c5035226f2075c0e501d604e4235485b99e20d0a42ac061199d213604180508f13024c17c473b80ce36e239bc111004e043a39ac02b0052044a38dc5731da91c6604c80e68df7020c29bc027009914c667883468a5b12ec38d8458842b085429685370a62224a296c52d11291bd62b88e428de3004c0e682210f8d138e0c284e304b11bbe26b838c8da315cc0e382a703f51ac60c2824318091a960d58a5a8d430cbc26f4697855e043a271cdd909c51a1e7818e5f05351a16008800d01711a0e1ef8da6843b08744c2897303a225fa340c1391ee519d609c80ec8ce70ab408a465384923622327c5b70b7e09ea31bcb330abd161e2ec85819c3a09ea2bec3e30a21145e2b78cd68a2304fc25443f98ae6071c2b1438d872a33621c5c04b010e2eea1abc47b10f90b061548bdc857b15e47cc427f8b7a16d413c426b9c3a3c0a134c07d0df508ce156830c843b087456681d514dd08760eb81d314c5085642a885b10b906e62cb83e10ac5065e06b800280bb0aa402e40d7810a07846d1405d808a3d0a02dc39100af15c468740038006015c4a28203041e08240d38949129a251c4a1894b05e2431a02bc0030afa42b44a690d90ca5000e02b805d12a2000c031805b128a035c1e383c112ba254c18d81ab1952256a06bc00312aa0234874405b8006016c4a180d712aa02340d6894881af01744a883c5078e25644ae8519071501761e183d1079e25544ae80d712b1016e0b3800300c2069402d89490366256c70985071702254202dc00300c215f404690af12aa25741e1851912a1015e02d8945215a015a02dc2c1127a000c03681a91292023404489551282046c87f4057929a016c4a282c1127a049c001806d0de619bc34b86830c9e0b0449e8127000601b402b857d12aa3664046894112922fdc1718c61127e4314850405b858224f44a68127000601b40d48949011a43fc4aa400380ba43d402e805b03fe08944ae819712aa0f1c0dc8951035a250c39a868700ba016c112895d032e25540dc89511a0a256c001894b04fe161a0dcc003032e255402d822512ba06e42868356800701740cb89550366256c10a800312a1085628690f107162562001c94b00b6089410e894704462534034857d0006099c1348941127a10cc4ac86af199205620cbc05d032e06cc4ad894b06e60ddc31b8950832f01740cb81b312b5065e0cb8c7f12a1065e02e894b0da218da02dc05d00f215f40cb89550d6e254c10a895107920c640d981ad00b6250c4a5895d17ca0984133820709e2253449e81270cde1bb48558338842b065c4aa857d191508461cd8388832f065c0dcc95b036601720cbc05d032e25441e181b909e2141c4ae8207035a250c39a858083731a0402e41978a1a19d202ec949057a256c0dc821112aa01744a282170a1a1a1202ec21112aa25242be823300ba0f1c339895c80bb09ac10a8947041208444aa807b129201740cb426b929625246618c36846708544a381630412252c108895500f625240dc8069077e0f8c1f2895912ba08cc8828129127908ce60c86b10d4108560d38736842325242be82bd03720f5c6388945042231dc4a3816300b6257402e8239039e25b434f8c0121f9084615e895b03720f5c02d895d0afa31dc4a38e9b0736017411983ad12a6253c1e6831707121c6437b41b980ba0af44a8838d0a22016c4ae81b904220fe46e6839b07a208cc1d68953129e0d4c1c48c79067108464a78315129e007c1a683d106721bc43308210837325444a7835312a20af4288894f062a016c4ae83d100ba0ce4376826b0a2e08f44a68941042a01dc0dc45178afa0562288c38d0afa144463b89468a23254402e89550a22254c63386ef0d4a145c4b689448a2f06dc288838d057a256c2be8e770a2e1592288c95112aa0f0c03d838d0afa31c44a286f50e76251c11e8c85043225744a68c370a211cee2be8c768deb0e342be8c71128a254402e86f512ba405c1e1807b12960bc44a68c37217e1c66605896c8deb0f0c03d81a71286252c17f82f11282253408e8719128e144685f8c0b18190e36034823b00d20e3411e81e303d6251c4a181a7128a252c5c182f11282000c4a6438d80d208f4119c89f05f6252a02ec38d128a13c415e895b00ba32144ae84f912a208cc6af851112aa3a6c68482388a230af44ad805d190a) (ReplayFast.packedGroup 6 0x369a86cc0450059434e23987aca1a311ec44247e388e611fc3f141f58c2a185c0fa423f83d208fa6b3c5751acd2676058899c8fbf11ec23f87dea19f04f409d863e8f5711143d54fc981c2433c23785bf1f91433e07084709fa73f4c25150a7a14e07d2866c57917b9432e86587d708ee1f92865c48508f221a2585c36d06ba2c2a40fc47d103d20162408477100925661578958a1932e9c65e863aa18f281c65c858f073142c66e390b0a18b33e412c45338a66221a861c5dd1c2a373a85ec0a304f542ee014802b022942e60bf8808a16b02ac3674f5788f63d5a276cd9709d942b67b08e65129b16d42de85bb0b8a253404b80cb00ca04ec85650af802200345f18577215d42c60d2821703e914e6030806907f50bd629c85290a2d0bb617682f4978f36dc5e383fa8c6f371c31b50af8a5234ec27450ad899a069413f50ab828e1dd2611c1371845429e77281f8a14b085c8274e219c421b3a43cc47308f621e2698cd311c9d40562b49014a143371c5f281f4a137193c5c5417782ee15827adc05f1eb542662ef827904f6068c064806aa10b171c20485c0a0e3171c5af8fb2a0db0b6c035504d804e07f2821c2d305aa01aa81cc4a9205f04e4238502b8b76298c21250258816108a811c1f51c7a07e280cc3d710b5405e09f806a9a6334c4715500b9b9e0f9c70645398a721ec2802cd3d1f4d346623c8d189ffb10ec3d249418bbe086410d89409af330546bc8c2a9fdf09241548f2505ae3fb670e82809fcb06847f2476b85661daa2cac5950b2601aa7f4c2a720093f861cb855c9fbf0abc7dfc04902213eee2c5858d00d5383e2c58e0f07ba343a52dca5b1a1d3eb62e38b749f5716243e3834320c13e6628384fd20d10546031806702a13a7e06c8ffa9a07340c185498988ca3a7a4c3cf9913120e841ce898693132c041d589889f33262c58a83a516053e164f881ad13d13a7e74f863e9df33be40894f418c7e3d0431e4e9f9a6e3eea16cc2a904920b5c16c8f851d3d37461ca8dd09ddb05ec0558eec9f2b092416b8f251c3a426a5a3c395168d01c623980709ddb35d47768e92967b0abc59e4c95992a07d27c4ce1d205d369e2dd85bf1b4d3dce811872e94b72e5c293472d8af22e8a2cec0491aea390480090190225166e2bc8ed489bf12041978a5b0b36167439684de9ed3133c7f74f47855a40926ccc57120d92d1e2b88d98967b15e402481fa942b2d1c59e845714293c3e0e38f0f07f13d0e2ad82a09e6b38042134f1d9e3a0a5c7194f1d8ae20e541c68561099e32ca78ccd491d2216ec1ca838d208611ba781cc9b0b813bf62c48dfa9df7070c0248efb0642342277dc2a91832005414b8fe09df33f7c08a47578c121d5a751c0891d453b2e0d08f889d7702346384eb19f56032a755c31506612c9e5868aaf09f22c9a752ca1f14f212c453a4e9d8ae6157a516c2ab144b15cc30f49b78c1230824d9c9b7034e26ca4f5c1a713d5287650e8a25034e28b2727c2a91c9d3a6e22a83989d2f15dc8354e93855e01242bc81fc94b715a452d4b9b8ad213045cd4e8b899e16247624e7b829e3e526dfc2491a9d0a662e082991b7d392e725900b169939e62ae8563044236fa732c5751cc939d62a184491e8e17f25dac5b708922ed24b5c96b01ea03cc4d5496b800603c44b54d179a2e28e272fc617021d316e23183df1f71194e329868701d9212640b822f10912ff611788148d9f2d7c213468b862a0f445fe40d58246316c14486cf0d16035272bc5c1081f104420780149cab339c0348dc89c93150c28b4e478992350c3cb4e4387f20f846974e3d8052064a71ac43f0f7127fe2498896841317742e0416382c608240dd49e38c5e12a24f0c57309ae07142af49df93be048408d812713fd277e4ef81190246278a4efc9e113bd385e15381c716d5297623e847f0fad0a5609b829514b937566ea85e29c2b313414047d99cf2120c24087d89c2702c43bb42158a920852704c3c71d75377e31e8ff30c7d376611c8ada9b9b08043374dc9811a0ff23cec43f0f3936f62dc85bd0a3d20062b58569100136e60c28ddd0a5e3c726dac17b182936ce16d8ff89b4f216c2934cc78b7610242058cc69b47103405c4da1884616ec78f4d9d827203a26cdcfc119cd36662c48d0e9b23169c27d4d8d8b9614cc2f24d878a7e3922173c2b705cd35861f083989ab3068c1404c23844e0b7a173c2e7184630726a6c1a51b8e085c0f940c1802200340604d45904215a44174d438b1a343a69ac37309d134660678f69182d2e5632782231729085610a8b24935f26bc0d989a09a2316f44a64d0588f6222a680c5bd0a4d33e641380b10f99082e107820b152d33463c981470eed1fb674e87ec999f05ec7524ccd81e23eda664c0cd1a99331e2c48d9a9987124c4484955899e2552101c2031b0d328e08c8fe8972704fc5c94c918ba23be2646c2ad1d95322e29c9070990b0f746c84c7f855a3ac263ec1a91b6531ee1e48e3c98f30e748694acd8b5e2b324abc08d12ad319e1f186ae98cb04bc6034aa3899e2a8a630c06f207130de1ea8d608df7041c37d4bed826a2fb2132c02b04c930661548f42982709347d64c0d8bae3aaa605c07d18c1076e2b581da980311d46e44bf784963c625fac4831a89214e249885297e715742b183e51d151a062338680979f)) (q (ReplayFast.packedGroup 6 0x1914166900b1b9e03bc1708f7f027204f42278e3513fa286c52680950d3119ce16385c91c1a086c6e7823b174a0b1c2ee82cd0b0a0bd429582ad0b9221f4706821b04760214046814f1b9e178422a8f810ce6044423284670faa171c8528415015617842a2881f086a114c2f4834d0e8e25cc35d817f206d207e21f8fda8fab15142278ecd07022a222e4c2c705ea14ac1668645191a3834119814d0b1d14ae1638e0d0b9216143ea8cc120be35142c48185048614ac43847d58b9216143ea8cc1220e207c2cc843f183d207e610860b105d17262c2881f058e16142e4858510021f544178dd702fe20322e4cdcf1c1a17742f082a51aee3b9c79b85c71ffa02f46fe844f11750b1e17a85c9058e417c368c56910e917261638585112d0b1e16385c92292374c7f445c98b0a21b423e858521210b1e89085c90ae6396c3688c7f0086219c1638e430b7a326c06d8d4ea24316148a3912120be45262b48fe8a2431f54848d1071d4d360e0e39091224200240068d57228a16f46c18d4ea28f33042e4514587f2390c1cc51438fa615a488287d71ae2218a7f4cc8b10413a7e2a2837c90cf071c787829f1fd20f8474f45c98b92161440fc80120bd17262c2889705ea30743a386bb0b92181c2c2880d228620047d78c21103e3e0443351438b0a0bd460e87470c0e20043ea87229bc337f43bf8de10e8d450647281a711e944fe113830c900b10247d947fd900a1ff423a87fe9e470aa479150b182fe29927f6c2491fda0a7264acc952161403e2bd900ea27b12a42888e8e8c83157462d8640a2773ac413d4be180d22f82870c5bb21c2109a688c5bb1a2144e600480b71df1194e15682f105fe411408a80b50ca544de21480b71db505e61258178913b22746268276833f067c87947c58b6e1f1289ac6451f59374e23e8ea69ae302c46e98d710bc544ce2bb85c5174506461ca86f5071a071400a840f08e2352405281908f2f0e5437a879707b60ed264acdc7033e32527b2cdc71ec91a960d886a497372e6c3f84aa183562a82064c5dd019144c6528912f86fa1e6a836c60b104d408676483bc9ff3141c8104e4b8b12281a675c2dd20d9032616e80c905012ff6725879a966f14e46734a898a962a163cd8b3719d6265e4cb879a9463113c1bc4973951e25cc5428a89003228c252dc4cf14b51efe3e08bb10f7d211e5fe88469dfb0e440354ba78f2a2e9a6c1c97b01cd2e9e5d3856099071cd46c1458f8b22163c035423f805208fa4aac5db0b123bf431e895519053b16431856d10112e6e2b68820859f19141678ff890e321c42b4889292ab1624267833f07be2554762462f872a38cc23785bb0c5e1bd2197c32f173544962b48820902b449440a512d8f0615b43d05115838e4452895ce07077528ee5888353161121962888a3a9017158c2ae85911b3d1f862ee827b189a18fa019c80b10ca00cc3f051298abe158426a8398a24f03a409b81390c7d44962b68872a247353c08086d0a243424401386d087db0fb43cd479d8f3a0a727f0cc9b1fc2005288fc3e70f2d447687883b4a23720bc2b587f0928b06dc4a2511988f6209a40cc47b10311fee3fd856b1085445e2b486109123181c3048890a22b0a847708718a227133c6c78b730a3d44461c883e8a21f34dc3d74d43899e350c6cf85629dbb3b741dd510d9c221aba378c4d50de243fa42cc06100c6165a427c84f088e2162885c31b06761e5a884c57119b208842ae51078f4215a43d850aba1561e42882c44510c52236244888ca207019c3cb50ff8726336287ec3df0ac1436e26a85649e933d242364305860a4112661c60b10612006400880d0ada21b256bcad70f052d5e2448cc295af15ac3d84abf872632e24d4cc6f1b91269e0d38abe932f2d5c1b78ad692bf25841a9895f0006269c0798996934f269c1a989a896af2b5c1b3836b16852536263894c968b0f5c1fe4ad795ae0d8c1b48b5696272d1486d8b368f3b387413b44f7887a1e721f6c3ed0f4113d687e84f509ee2c4a87ecaa909e62ad287dcaa906b22ab2879c1b90abd088611081cc967f326c2af4ad7968a0db459f4a5994b2069c0d48a6a94b32a840d68a5895ab2b5c1a98ad4a1b70d8c6558b568a13142442d415380c201940a94e4b86862d22429c48910a538de00d8019000529465288e4a970343cc1b6836316112c2e58590da92d32e0471b896897bb15d45ee50f99976369477550f794ea069c55650f597423b02879cb2106d22c0a4c4c0b71aad1f1620689888f871f0c24287fc88f311e424284770f8911e63e084790ffd33367e38ccd182d401e3ca83b4883b169420e443b88762212664c61d200d0ba617487d681f33fc466480f8a1e31e541bd50eb9aea3a8e7498ea3167943a61bb854ca1cf114c59250e39cc63c7c870c0b7016a34ea86fc47f183d215670987a68f1f215469047738ee6051c3c750dd868e0c742114cdd80de33724a0c2171281137e22284de9cf70aac73d4bf180de2fc2038c43f00e13b2e2698eca9e1f0a9c78749c78116271a265c4cb1ec134e623d8d389e6f0a5c79b45878506161a07dc47f01f514b6239852c9c13081c7044cdd80463372275c21709d5335e2ba8cd6a18301f4860508b86da422a848c5732121375e3058dd6888715cc2214f798ad63de286dcb0916220d3c5904da78b6e) (ReplayFast.packedGroup 6 0x103c7c08d070b621004267908519820b141528587050e02f42c080330c2a0c041818d0f089e38d428c885513b226b44e589c5139e0f3c6054033817a187c5c385670ade063c23c88bf0066213401640338fb20c340cb8e35089e22f4385803290073b9c07085df0492133c8428f811aee072466082c5054a161c2358d2d0b821864309818f1a1e41647dd80bd11620c3406b8c89077211e445f88af116e22e4001880f0742200a458c0bd0c3202247fa8d21077211e445f88af035a22c2610cb490f352afe6318eb2901f05fc4074a05855a17143228c9e92f7305436187511f2111862bd86231a960e0c23047298c221ca4610467389923ffc2e282a70ce6071c69783f9157e3d441288ca51a9e25ec5b087fe92cf175c50244dd8e121aec4b3848309b9457e1528d7ca29305ec1634d7d84923d947f64b6f9afa2dba4cdc99b10851a1e3438541229210a42fd915122b725a43cd5149881638441a1504f830a1ec2343c4290b6e384420584090b7e16ec2e384491e62216c28e86871c22216c28e8f3102aa162476083bd0732158c82782af05522dca827c3bd0c3e17e48a446878b6e16fc0aa840d0812185430e85ff02263be4096855104c21a1a662c2a7038e3312788cbe31a3e3c441cc4abb8316062400a47bd8bb20a123d5c7ab0f792a7654e81b303522aea54ecae903562a720f8c225209e09740f85159879219ba273c4e71d05430e30a83bc9dbf1c144a447f9830a05fc3fc480782fe201a520ca63084d1e961b48a408f2f10fc76f462f8c5e0e5480090c28b4f15c43cb44bf8b4e1e9425f45c9997217246cf4c83819a320a6d2c7470e8a1c4c5b18a8894ab14146d2419f9b8e067c31b49a3817a268a4a4c34f129128ae00f802f20ee01dc515488d892622324f3d15922b61dea4f2c9e714aa06b40d489e4a2bb04c40998ed0a2b708bc3c15159845e1e4a4f5ccf12191279e52a842f13d6279a8abc1eb047129061ae8a4098d301a4634515592a2019461351539c0e0e628a8ce111d81453e10c8bc8a29b01ac36981310c9d41e61e983d1161d1a7e03790790d3d452e05b90d8a29312841fa83ed0f5e2c7a2cbc3db0b2d451e2ee82cd113a373a3d9c02d0d9d1e163d987849e3b16dc78e514388420dea89dcaa9079e2ac23aac2f50ea9281629e85fe933708bc40641c3838605e24aec2af12b925ae2248bd092c725ac502896b12c6266a89ccaf716662f22890cd2103f9447e6e38af7053531d663a830a899b15dc266818909dd396e2dd88c316bd2e565ca8e5aa22b170c88a50bda17a170288ac64316ed2676241899c92bf1ddc4af879aa2171e5450083b4a1ff05ec2c250c38aea13242c283951015426e26490f29597102456550998af64242565c5c71e163ca20eac1d51595424626486f4a1130f745f9506f82ce18da2c0c2490b020a723b7c7eb01622212314c76f0c5140de5b68fe2911311ec4444c7598ea0c226e5ce4120020fac77b4d5d8b123da22d2cd5d0b4a372a807c47b107d2f9e6298be717ca09ec03280ca9fdf16fc2114edd9dba0fd27f4c50120113f6e2ec85c3213609da7ecc68521dd1f86007824b0fc13e263ad8f889f93033c146458784920b142c38ee69f671a147e84f998c2a18741884f8ba016128c6e74f7b893e373a7acc0451be50c962b88dfb07260c9279bc5d90b863c762dd85bf20cd0cbe240832e9e330e4c8004f0f8c0e3f6277ec2491a553bde1c18d469dd32e5c1dd4e4d8bba393275bc2a72229374612482d71a55288e5118a8c9a9315c46a483951ba13a462e38249058a35dc77380d901b63d3c6e385df099e44ea61ac0f1186939d61c88176907b11ec41e4e6d808644e272dc2df0c9d393616b8e889c8f0b147444da38846368c2144c198d761b1c60c4e339f76016a6e8d11f0ab9251e03789469a8b01242b88b3d1d26070467383bc913f18bc44f483d88e620f244fc2a91a8a16ec44f40dd8b8e15c42048dd1072a34f47198d4901ba326c37a86351cf118be2b882a90c5e3ba46a2462f81be18ba710c52706ea147a6fdc33d221537be05b8f7a9ba72d7c7814d99893a164c6fd4d8386ee39026a2c3951f1533362b88d8f0aba072477e489f872a1bd47488fc9113d330e04b8f7098ff004c75b4c19982e3d641464bb5976a30625dbc18f058d286e0bd8a1a976b072c7a84b51808e37ca544cbb7201e37ba339c39507f23c3c2dd8672871f0e542b884091a6e38cc09c838e8fcb11cc23f87e4929f102484444798b0a11e43d8424f849e253a4b9c7470ea21aec36386df19991e7e3038cc288f30bd44db8b51176a2a246c1879f08fe25cc0558d5708f12d465448bb50b0a2d425dad05f05ea16146a286b18b9a1ac223cc5cd08f12d466c188009513417c17a9142943734ac77b8e5a89bb02c412c84dd1cd926de2b4905e8fff133c7d947c188aa2df23d2c1b7051511e67508479136e1ffa3cfcea10f811e663cf87a506521e623e1c7c30902120c3e049739c9a16642d18b50929f135c4a7459d855e16722e4c56f0b91032612680c882f3134c0bc487d899e3662438c4d521fd21b65da8e7490cf093484c481f8bbe3e62338c3170ce11f5616690c28d3317747f746739e3a3c622e4c0691c8d14ae213802d1c410b1e163905d058e17242c282f50a5617842a2867320de15cc89a8e0d0436))) (q (q (ReplayFast.packedGroup 6 0x14a429982390de2145c1ca8f59031e103c377816f133100c60598030820b177470a8ed0806300c42e28f570fbe2224321901b223213247ab85330886183c0bf8faf0d7e1ad443d838d036e0764117900e8063110c3078031020a0d5c4078803030e3dcc6b941058642170c3ef8f570c86406c3d5844280633d5c22187df0b92061c34f88791132170c32186b3182a1afc35a8b871be600c4082894503b51ace3ef8f5710f2227c412469f9eae1f7c34f9119113e0b5c2c48bc906ad1a7e2218187182a1afc35a8f570a662d1c43e883d036e3de22e4cf5710ee2d1c43f41dd8a66403a059cf57073614cc22187df01de05fc059883d113e25ec40c40b382fe183c11780b30bca36342cf8f330d7e1a9c35a8fb103b207744b680190d3d02ce117817f0c1e1d1c3a886b30d7602cc0ee45338a663d5a23dc443039e061423d88068a6714cc42682f511221f7c43d889f110630743a386bb10d514ce299887b1122110c0e787df113e0e542e4453392fe14ca448c5330fbe21ec32282cf1b3219147bd82cd1c1a373c0358bc1007e32342338145076d21fe23d887e9107424c868486b8886183c82f8faf10d514ce299884d21260c82299c7df10f628146829099109a11ec2998f2a90071f7c7e5889f100521363ef82ad109a35a4444484d8ae23d5a412c47b10491eae0c3860f1ae61cbc3618c152231110e426888306ae110c3ef8f571eee1eac849887691071f7c7ab8f77009237ca435c47b104521367bb8f570b36110e2218f56851f044c0db828e902b037c6df4443888622247bb9093102920a62d786f4902b1f7c0538320901f11ec441480388f620a2207c40f1f3e00523f2c1411831110e2218f768fb317ec573444390f6170c3ef82af1eae029c22180df1aaa3efc2ec82491d460a8463f8e830e6a3bec5e744438fbe3d5c88a84428c5b45740ac45eb827a33d2221c7df201e446423d82af051a222a190c47b110108260c7823914dd02ce7998259048e1b7c616847b016506462eb85fc814f0abc3f287ab055e15dc2e284c9170e029c3ec8b650322110c316855e8323029c3ec85c509922d943d582af170e15dc40781df0f7a390428b91510bd63cbc6c1906f1c6a2b72053c321055e0124089812d09923ffc2e28b8719aa1eac401864903223be46c480a70411200e1578049022617142648803014e0294782480f8f563a8a190c7ab200201242bb8011001a132c1908e4117b63b740ac8d8300ca386c2ce48038f562aec75147ab855e1eac3f2cd751f7e02643ecc5851e322aea3d5c5770b8a0bf40a7814d1bda070480086b71c8119ce66a86728f3b3f048534719850a3c72146c2b700921c6436d86bb0d8e305c763828c8e333edc615814104563efc74980cd199d1aae7648e40883b1c3420e45e797c6161222ec507044a2f921ffc9e514b10f3e2498d6b19210e2e233902686470f6480b40a98b7616f4054430380163382070c4550941035e0a7806a806703841528d7703960924019911f1982035c2e284c90ade187c32283230b6e0c0c6a482c7031a00ac7858f81054a0924162879d0b0e0bec71a844f10aa2172181c0d70ade1324277838b1aee072c01980d709920a942b785c50c3e0c8c32284a10b6e092488f8cc10b0e31140c6802b06063cd428b90c30a960ddc71a87af10aa27621c5cd77039600cc07080d709920a942b785c50c3e1914124911f19823b9c1638d1f0606039c788910286070b14152824900ba0c0c3ce4323854a092488f82c522be391a06bc0e11982063c16385710b0e00cc2a282a51aee072c124911f058a035c191827705f6063c2a289988647387477340d781c20bd41528d7703960924019911f2281017685d818c806735dc0e48cc11dce0b14152858700ba038401986190b8e184c2e28d0f157e063c2c58fbb058e035c1868c8d1161035e06b8197811a0ee2019ccc10bbe038417a805d0066417416282a5032e063c1638057170e12847f685810a0e0c043d78a95035a2bd20cbc5df058a0a946a585170a0e3fb2071c0b716bd03862c387b880bb00cc82e85df1aee07246608ee7058a0a942c3855300ba038430f8abf0b8e1714035818f1c66383c163852901c503860198249099e177c30985c11dce029c07080e700ce3ee46bb905d0aa6161c0cb87b90fca1ebc21f85cd077a0fac1ff4197806603847738249099e177c30985c1014e381c660805d20ba0e0c066858717d21ee417a87e508261ebc21484350bd21d1c389845d0f5903867738249099e177c30985c1014e35dc0e58e07002a41740e48cc100ba15642a98033054a161c06c8ccd00d6383c29484131d220c0c85d82c70b0a2054435889101c1038e44888150bce03864a5889480bb35dc82e85530066133c2ef81cb0492330477382c5054a017c03180e10c2617047038fb916c201745da814f022a37bc5c740e19aee156477382c5054a161c30f85c701c61aac07040e380c60a94646814f01ae023408a8ecd071503862e2818f0b8e017c38c87db01c20bd407188e711c623744578623213d038e07085c50b8e0c8c0718607183a378445a40e3830a1eac6b8888481c317140c785c7117e0382019c4cf0bbe09246608ee70b0e3e048428033072a11a469685c1031e11e445f80bd01c31e1445740338bbe3b9c07180e1100637fc1248d770396) (ReplayFast.packedGroup 6 0x24c62e416b82be199c02f806100c634844bb8021155a33fc553415f80be01840318d2103ba25da01bc05f00c2018c69089770032020c2dc85bf006e008455688ed0136057c0ca816b179e0c4c0c9818d09b2073c55383ab19fe19a419941958112389a0afc0890056389a073c083006e0084556819514520d5c5538a2b003e196432d86890cca039c505815f195a3024137897682bf0a2c4bb81951452039c50580f11372009c041809b02be02e2073caa7006e00840ca8a2b0cb21b840af8083155a017c05280e71d2a09a2145caa7006e00840ca8a2b0cb21b840af8a2901062ab402f80f30516282c55580a501ce1154734415f82be282c0778aa7010606545148357006e00845568a2b003e337c32c8c0912ee1a24137c08515360b8c5d28aa508aa09bc069809513d9057e0778aa70106065451483570b7a16e42df803700422ab4036806111da28ac66f865d12ee02140af803d007e2a6c14c8e05152e2aac1e08dcc86af047408d8aa504de27b2145c0f705150c866518a0a832b2a9c03180611b522a6c02f8d2112ee020c2dc85bf006e0084556806d11da0eac1908a0b19be30ec07a81cf03ae26e4529809b00562f3c0ca831309b238e2190c05f00c2018c690897700422ab41d58da91536052c63686630dc22e94340826988aa09a20a5c0830b7a16e42df806111da073c0e9814a84d339a4555414b85322a5a041c269155e052c4bb8083064228a2149ccbd0a0a0e020a5caa70526018c0a5806106ae28a46d48a9b04d22abc01b8021155a318461d86590cc2074c3708705152e2ea455a855918f22aaa1abc269155e0c8601084b715590a2e14589b884d309a41908aa912ee0084556803700da07743808aa707860eac1f742698642052c553815f955200dc036801f005e198432e870500422ab40418a29010a2a6c1e1803700da40a45558681141604641348dcd02bd0c860a5806311da0c841ab8977010a20d21abc8ed00c6052c553803700422ab403683ab06ae2a6c1c48763156a0e8475c863516fd0e860a585151eb618e413c438983ba1c021abc14b11da018c63e832186ea142465d414b80422ab403188ed156212c42568a29155e022454d814b155231f41ba8a550692369c5ce414b80be01840318021155a2ac42588a291a4225dc0a583211556017c030806300422ab42588a291a4225dc0448a9b078a00dc1ab81d3152e156455a82071c121d6424b85830e050d5e02f806100c6008455684b1145234844bb83c5006e01b45708c6c8643008455684b11452017c03080631a4225dc1e2831900422ab41d0803700da0e2437086fc852700840a58aac83bb00dc32e8c6083b7156455a415f83ba2ad20a5c3ab154d00e6557835f154d00de0108aad06c62a9a010c06d010e25dc00c8021005e37ac01b8ab5011a2a6c0438977004231f400c806d005e0d3452a4021806e2ad40108deb069a2a9c52a8369156500860458a2903b6197c34d865b0cca1964344808b1452021c4bb808d153601b40308021137203dc70c8d1302962fc452981cf05c62a5c6cf8169154a0a1c6bf8c9d141500860108aaf0cb6199401b8ab5010e25dc0458a29011a2a6c02f803902be2aa42158ab105162fc40ee428b81de03cc50580991ce108b661d81d303bb156454b415f972e02340af4039811a2aac01c8aa90f36057e1b988348073008455786590dd200dc55a808b1452023454d83c92076430421584f1154a32cc5584021811628a401b8ab500e601b41f5808d1536021c4bb8435004226e401c83710f35008632f869b0cb6199432c88ef01ee344c733802102962fc423e822d152e15643af815f155501ce08f811d15622e4c55240399552197c34d8037156a022c514808712ee023454d806d00be00e41e4913b15562e4c3408aa514160b8c67240398cb243045528b93156210cc3ad89ec806f021c4bb801900da00dc6f5802f006e2aa41e880731562023454d8207011628a4036865900721bcc08c8a0a806f00dc557807315622a9c0468a9b040e021c4bb806300be0dc465d83431efa2e5c7ad84f1062611545558621079a0e941c38c6b0df101ce0458a29023e021c4bb83d3011a2a6c1038037155e2a9c039865d03662acc1bb8c611bd6389c8728b97155634340e78be2806f2a9c0468a9b040e021c4bb8019011628a4036836721ae196401b8ab107a6047c379403780da02340438977011628a4553801906ce435c713865f0d36196c332865d1536018c03088ed0072282c079811919ba2fc401b803502961e240398aab152e0e6c0e782e313720f4462d8d9f154a00ac55482930ab6154c740831b1a6a2e7c27440398cb6199432c8aa7011a2a6c103808712ee00640458a2900da077486086f3154a046c4f6809f00720e9455584670cf22fb40778bf1052e2a5a01cc039006e074c0778dad152d07761e68aab08ce2e920edc1190236282c70e89ec83b3230430f40b38b86190c80d4031806202cc43d418197c6347c20940b39a0a0764059852903b63d5c2b885330886183c80783211f9a0adc0c086db0db21c9c3638b63097e13820edcf57072a14cc2219091197215ec0db900f045e3f3415b86db0c4e1b1c2cf828a83b33d5c3ef889f223102ce3ef8f57113e44640ee8443045e145c23d8d791a0900c601887df1eae110c0e7887b113e)) (q (ReplayFast.packedGroup 6 0x13c077800d192e1e241cc867700a611546584001804626e4553802507be00145058093042225dc5578021039e000400680290732294c22a8367194628a434181ff03822a5c0b081bb0d5a19743289077005e0c54556822d155100065538023137200145058093042225dc5578021009a03bc64b86770ae60abc0778c5b07be282c011802111da1a5c51286830266070454b8001154a2e443198f4922510016108897700420c4c55883df08ce04e4035800501de3a54074800f00120294026804b1a560ec40df82a7172208646f89022800b0afc5568aaf042225dc1898ab107be119c553835f004626e420b802502720084035835713da024464b86770cfe1aa4373842f15522df41cd8331000a06f46ce80ff096e28a20dec1ff050e07240de8a9686af0c4c558813908ce0f7c010809f17da410c7a7431387060afc55682ef80f604aa15fc021042225dc15f8ab1075e0f541c1812b00f236dc54d42bf875e119c09c838b0022003426a80ed009e34bc2c78c1084230bbc55882110d02282a108c2bf1452008c4dc80f704222aba15fcaaf004626e403782bf141603d40c642bf87060afc13a8ab085df0e0c15fc06f025508b61d78b9706e62acc03c8a9b047e26fa095caaf155604ac2568aac82af008c4dc812f026a0c84514412b955e00841ea83fb07aa008c4dc801b004223b41cd83af075a25dc5538367005e056c32c80ef01ee03d43668a29141610b4754815713da07fc17082fd05de342c54d8aa5050e08b409582bf0c462ad2171c3670f3509be5568cdf154d065601189b9141603d40108aa719be065455641758436089c54d81751549084601189b900ee06363c48aa682eb01f4335416b928220d2060c3e3172e1e542338375154612aa05dc01f21ad008e0ba834d031a2a9c05d826f01de03041cd83af12ee008c0adcc6100de336a060c18d03ba02ee0c6817502d6030404b815b155e0ddc10882e301750846553801f155605d41a680ef042225dc630806f074a336a108c0c1012e31345588aab0202282c23784570f59056e553801f02ea0d34108815b12ee0c4c86b828b020e28a2189c0c1062604f40978ab1095e28a2189c65902b625dc0b580c106260844010818d086a05d41bf83d700d607fc0ad89771b162aac476810702160404514861f141601dc25781191a462ac44f18ab48627025c37f415b84222acc0b580c102ea2a9c5558317069a337403783a501de38e426d8a530056056a108c0c1154e2aac18b818d02ea0d341b98aa9079208444bb8c61074a196421586e115620e1c1ec813d19ed08465558175031a0dcc55483c9154e0084060801f069a084408381011452282c03b90d7095e046432c8ab10de60f6409e81ff00d50846013816b02b603060c6817513da03041bb8373155e10bc55440c193da2aac10880c1155d0b8e01589ee842306340ba837115520f245598aa7069a05ac2198ab107b2084407782b514521abc5d9844e856b0f6400f8aa9004201dc08d904118aa320432c84f50d121bcc5c981ff154a01ac15a81391b2a282a108c18d07b205d41b88aa907922a9c18b834d00420a2c32c86e104220fea060c9ed031a05ac216842f15622aa41ec82e3086a030471a8b8906950b8e21a8aab154e03bc66e8977020238d43a58f5d0c050a2e630883513de300c4bb418d955a06341378aa720ee198438286590d1228a403f8175069a05ac05580ef19be25dc0808a0b023212c45588c5113da411c3d390290e0d06365568aa702d602f40778107031909be0b580bc831b337c4bb417582ea05ac7b38aae82eb11340b5c175155e05ac5568d65031a2aa4215842f156231444f6418d896e12b45148bad156105d60b58aad082a1084553818d02ea0e6c1b188ed00f6007c83b865b0cc21b8c3828eab06620cd45548313062e0dd45558ab30f2a1d8c26d8ab514a6143c28a8bce831b09bc1cd818c84df05ac5568aa706c6105400f90770cb61b8c755833115520c5c5cb8aaa82eb2a9c0b58aad082a06341a6826f15520c54145801f02ea41da145caa704de2aa401083a707560e741d489770df614dc51480ef0202282c08c90770cb21a242588ab118a227b42188757208d09be553842111da1e841d5839d12ee2aac013831b0ffe1e52134d077073a0c5c0ba418d82d60fb455641759c62196a0b5c02102d609a40ba8ca707ee3e941ed8ab11a6e06346f588531dd6114a0c6cab1155210ac557417582ea09a421083770892063428b8ab31546414a0c6c1cd031a34da134c16b03bb00840ca41cd89421ebc558419587aa0fea0c6d02f19e905ae0b59025155e06545148d65095e063455883f1094604fc747419582d62abc6b28b8d18962ac421689ec82d70e6c20a8aa7003e05ac0ca8aa91bd63aac373866118c200bc4bb807919e62a6a0cac37107ae3b020b5caa7004205ac514418d99562aa4217842b13da2ac409e8f7c82eb23b478e842282d701dc0b58175168a37aa0bac07702d6007c017865b0dc63aac1988aa9062632aa0b5c01f069a0dc40178aa90cb61b8c755415f97f630e437d414b86da1e6a073cc4713d900de1e383c5156a3fcc558402181ce2ac401b8a290042020e2588aac806f039c558808300c6017c0308d21011225dc54d80371372057c346816b039e074c0a58a97141604940ba81cd01ea) (ReplayFast.packedGroup 6 0x5fc40840c1890635c205dc1bf0d5502e68708f60814b05248098fc480eb0b3c03a409f8c5e0792049c4051b49023e2e682f500e21e5c1f583831779020e0138099020202e203ac4c70ade392c6cf84ee804731bc0114073855e01241478b3c80b315cc2b14055856e1d52029cd730e5e1b0c12985a30e4901460c78051101a0a1402940518f06014475082f500a1014e11c899b2161014611c8847031e1e141428a64807315140fb40378b46376a012c44f1c6a24e2011c64504760b447c640218c8a0b2a002c61d0c2a340c7cc4001954e00dc5578051069a008c4dc801b004a00145148001155623b420b8269155a0f5c1b980210cb631841458977106a362c6764021804626e401b8aaf082e00045558317004a014400d834d04d22ab41b98ab30362294c0028a2900421b8c5f7833107360e944bb8ee501de03fc01c8c96806f01441a6802500022aac1b88aad006e2a9a028c05100b22ab2028caa7009f0d8c3cd4025800a28a4012812f11da013c70e8f1d228e3d240e6404f800a28a4012812f00420562012c0231372006c01289ed00022aac5548319000a28a45538deb08662ac42178aaf009e2ab45c6845518f61bdc37686e520760ccc2978ab306ee1e6a027c001155600de83b807b009d00964f68aa900420e6c0128aad08662ac41ec83fa804b0004555839d154d00160028083000a047c0008aab004626e45538025006e0144029834d06e20154554405380a62aa46f58037004626e45538025000a047c0008aab00ab01dc8ac865d005d014e0108b4480a32abc0008aab154e00141e5811f00a200de02a81ff154e00045558005079601641a68073155232042158433155e27b41bb803700a62acc54d814509e901ce1a6802106e20f5c557842d13da014c0354059954e0004010879b06d237ac55983d70692141402b8c1a80a700045558135203e055a01bc021040a081c5528ca1156900165538ab1000a0004555803707922aa41e08aad079a2ad40298aaf004626e400d90d70cbe1a6c32d86e30cb21aa402c83bf0042105c18b833107360e941c289771946282c09c8e8d00d6051454b8175153603bc6c08ee514a5014e557834d154e0d940394037954e014c55a8005155e00dc1a6835106ca2aa4039ca55156500de0298ab5006e2a9408e8005155e2ac401189b90042006c03b807304163a3409c8a0b01e20632029c053154d01ce5f590d680a700dc5528213023a0014557805186ce01dc5f580ba806f00145578ab100022aac010813f006e0f646c98a97154e0c5c1b380770176196432e86e117222ad46658e990232046c22a8a0b13da410c5f640398126282a01bc005155a01fc01c8001155619c455340059562001402890fb156200dc0108b8480a32ac43cd8037869a0004555800515520f2401189b900422a9c01b83d906ee2acc03b8c8118aa13d432c80730de607fc0358139027a282c4f680f1056900de5538001155600145548aad00fe0e7483b8edf0cc100160008aab00422a9c0028aad00fe00dc1a68670809f19843829028809740e4250403787c60d0c0118fd1089900161f18c588003008c4dc8001000a28a401b897701ee09bc876803712ee00145148023137203dc1378aa7004a07741cd8deb02b500de01b83af155a0014514804b009e2aa40028a290002008c4dc8b9700a20d341ba87951416328c22a8aa30941014609c80c0809f0014514805314160464028804f006e0ebc556839b154e008403a81ff00d604fc552821303b6082a03ac34f07861932029c68100a300dc1d78aad000a012c514404f806e0ebc556800514520f7c0254037809e077455680051452008c4dc803700a22aa45be8e0508aa0c82028c1dd155a0f0c5538315009e121c0028a2900fe008c4dc8025070623bc83b8c810cb21a242e984b50d02282c049811901e2034c64e864b1e36101c12184c30e81013e0028a2903ba2ab4025c4b1156100de553834d069e2e5c55440058042012c4bb800507aa0ebc1fd4005954e00040108aad00f6013c0028aa907ba1e545cb8375156601444f6803700d6045c6e2403780420004556800515520f743ca8b9706ea01444f68aa720ee19740328aad00f600840298aa5024e20d401b8c77217e2a5a029cdab106901460b586d2800b2a9c83b86610e0a197403d804b12ee008402889ed188e001409780091416014c092812315622a941ef868305b61aba029c3c3154e008433781ff00d60f8455a8ccb040e2a5c4a48a9b073636ba028c3c3154e41dc32e807b004210cc55886810d06282c0ff81210cdd013e01189b9011e0244073404b80960d345cb8dea8097008c4dc804b141603d4553802502b60e6c0ca404b800a27b413a8ab10096013c2198aa8809f43b4000404b800200144f68275156204a40108aad04de01d40778433078a2aa41ee8b971d520d341ba81ff17d60a2a002c09f188d00060008ab1042225dc557838302560bbc556822d08562aa2000c023137200145058093042225dc557802100020ebc5568aa70096012403d82f901e21294514404b804608444bb8001154e00844dc80051416024c1cd83af155a013c02580ef155e325c33e865f20ed013e01189b9155e105c012835f0052294c83b865b0dc6061419a400187be008c4dc80051416024c1088977155e0084553800100a2))))) (q (q (q (ReplayFast.packedGroup 6 0x1d1c35d858502f6094c2d1874905ea1f4c07487d70182218a0bac4c702ea3d840e181cf022e143a0bac4db098e177c124858502f642140e180330882214417a85e1037e0b3c3248174859f1d1c35d82590e9e1c8438982cf21960ba2167c56d0fae0b3c43441c389b6171426385df0492170425f84b50386396a25ac11709b600cc26385e10ade12d427444bf897e138627081171ec6143e26d80330bc212d614284b4897f138408b85df09b600cc22085c5098e09242e088510ea21b7c3a387090d760bd42c2817b097e0964055850f1a523b140608be31a3e104c69887be8a1f1f0c69887fc897f1fd43fb8bb10fe512d625a84be838706240e144e18bbe131c26d8249054e17140e38e4307f20afc7779152888310d442887470d7611042c2817b1a49110608b844089b7136c2ba84c710a21d1c35d84e11d863052270c4db09c2029c3f8817f0a1321443a386bb0985136e42887470d76136c2c2817b09eb305441044db90a21d1c35d858502f6305426d81170e12209c5d8879a89c3136c42887470d7616140bd84e089c721443a386bb09c3305486244db89b616140c488510e8e1aec0bd8e5b098e17142ef82570b81136e08b88510e8e1aec2c2817b182a177c2b78d43172e35747b4857b159620b442887470d7605ec60a82f5106d095e2df824104ad06fe2c4856f098e092416b81bf1a59134e07488748997062c2c244c3982a1e2a174c7290b32168c602409f887e073c2b682e905ea17a43a386bb04a609040e780510b8a17742c2809f1a3e130a174cec5220a0ba2261c4c90b82179c20944bf8bbe131c12485c520cd12d6019850d04721e6c56a803313cd12c64148b86895734fc2a3440f881e32ba252c9670c2a40c2251c56b0e4912463ec8ae8861f0a0c166819c8587141c44e420f84b2183c35f86d7092100de3068036836b10fc694419d8c86175431f87e1227222720b2c1b5182a059410782c3061e067224bc5a91a71075e0e981d714bd125624a81a903662b1224acaa115e50d561aa879a85933c7c2a2429f96920dec3cd410f968e027c2a240e7855a0b2406c80e7021e044480e8db1053d12462978ee280e702ac03940fb9a56071c15980fb1285120e038842882a7054c643427584ea2f8a0a8c1c7057e054223fc0bd0b8e412a207c6cb0c51047e2838b328233046408f8a10841716ec20684090816103c8a2820b002911ee26c84678bc20142221c57300a110c60348e74885b0bd4750441d989207f2207c0130ae6135c0e283dc84a300541289062880b3fec7cc43f785ea1fb21f7cf0903250f762af8d610ac50f365c0879a8797069c54043c98b9617943a3874d0d761cac6c88252878b30f418843c19166187a1d8c1671c790eb63db852f0f610e9e56081a915d90e861fa8c20873f0dec5fe438f871e32d21ccc5c30baa27aa1c7c3e3197a15043a9438b9bae1e2a1c4cb9719560eda1c3c061189d0e160bf818510190db67418d9686cb069c53c435f9fb20d0a1abcdab1bbd0d46585879a869f111c3cd4335982e1e2a199c855136606b40d489b08663141465a8eea8653086c8a74321a2ba301a0a3c771028e1dea18cc61109ca0c5e361907c8627168c19742f9887a3c3a0a8c4c91d3a426c42c879c81ff132c63f40dd81ba03fc0a842ef8bae3e1a167cc351ab50b2e1578a24858b061412c84e3083a1b0215fcdd10ce50ad61558bdc851f15a423e894a8517413c6eb408f8f4a023a13ace970aee365c277426f81ee109a134c71f182908b602d8faa842316c46d340dd825a03720adc01902b5082e1578e6c837b16d40de4205a15e31fa0ffc08b1f49077623a8ce883b7134c7f2405b8b16016a0e6cf63215906fe2db8640837b16bc688419584ba3d920c8c4d51bf5033e0588405019e346443086c8831b0ca43cd41758ade0b0203ad0431df900862c485db004201d20b5c5890f8d05862b88bb9010e37ca0abc4c90ade003446190c70b0a367c4058069073105264e485fb13a505160a281570b8e176c322863d046605243968d6518c6128a0abc14d029e1abc167806a829305242c486ae8293171c8158145226a19141198429016e3b6c6bd8013208a04e440284a2828b35942504133821a257a094c92f06a6249207cca510f35037607f878e811f29241a98a44810317741538f9480e301c422487b880e310d42e680dd01021ec417a85e30e8e1d3c349872102521ddc03887ad1aae16143bb84350156108407c8793054a0b145d540718b9a178c3a387130c12023c0388b5d0f420e7c86f412981ba10d404087b105ea0aa42c2817b1f8616146ab84271fa21eb4206808f1a4e2aec641408181ba00cc21a85cd05ea178c3a7872101ba0a1c3c981290eee334423f8ff1097a30fc6998ead09221254040820518bd04a63c980dd049210d42e682f50bc61d4436f84d91d421e0c0948133220d04a6750878314362dc206ec5cd086a04a43d880dd1a8104a63c585cd086a0bd487f8dd481bb0bd426c81290f16182c21a90150f4204cc56b8c1f21a603741c74133886a372c800812b872a1eb2094c78b0eee173421a82f50bc61d1c389900d0f5a355c055867a824700cc1428e4c82433c1c16b82491c7e028c08241178a7e145a080c53d032103de2db85bf081a2f9a07ac5cf0c4d03a62b6865481cf0b2471440d3830a) (q (ReplayFast.packedGroup 6 0x13c4485818b032f06a4000418b803623e403c845d122a0f44640411d803606cc47c401b823a006c3cd85c30b8e1ea4228892306d224e200ec01f003a237a094c12906ba39aa08ec01b20f5039e64089168037006c8aa85c30b8e0bfc0cd401b832e039c0ec80ef0a520d3411585ad0b66170c119828505c20bc411f88d111ba04740c58c090332006c14081b5115d08fe2e2904e8467171482788da83b3186c2e3907f1fb9065e2e380bd01ce14a41a6822b0b8a170c0ec8199032e37f40c2818a832f170c3dc81990456171430d86130b8e186445683c1184a099c170818b1156061400e90411ffa065a0ecc5c70b861ee404f80bd0b8a16b430d844f1c6a243c45d8dfd213e0a141788c8b1fda1e2a0dac61b0b8e387466140258b86171c01240e78b86039c620828d0369066e71a908081cf06d414680e7036a066c2e1834d0b5a16cc30d828505e20bd442888d30e8e1aec0ec8281052631c419a82331af907662e28267019623d474181a711c9039e2e381b5069a186c3098619185208fc17a80e7017a21540ec42938e7a233a073c8510e8e1aec17a88d31852186c30985c701ce0a4c7b88135119e1cf419a429385ea1714741904f11c90a3617a8912847f019c03285ad0b660bfc17b90d504f508ce2e185c7067e3bfc1ed8a30836b170c3dc419b8b86018402f8063010a08cc0cd87b90c3206d2119c5c3050a244c17a87b88387170c43941b5a0420b1a0cdc5c51ff6063a0c5c7b918622142079c0f3006906060e08fc116d50546153815081f7092407d403d807a010c77e82492086353c72180db193505965cb8bf3099e2b320a9c4cb0b8a027c2ee8585038606242a58b5f1fd63e3a052c2af0519027e0a980a510a21d1c35d84c90b8a00c42ee858502f630540da825904a609042e0809f19f2374476281e50301027e2c2817b10a21d1c35d80a504b2305467c88510e8e1aec2c2817b0042029412c80b1006217840da8dd1013e1f220a9c8510e8e1aec0528161085a054c6e881851bba33e4292416185ea03467fe821a814b00842f080a51ba2014479181c91e7e37441548f250bba1714264829903021612052c18b02c2029c1198021099215c442887510dbe1d3c390874d0d4e1d1c38986bb05ea03bc018862109de05ec4058c1504a60e0c1ca8445103a1fc42d48247105a02940ee845f091e122c0688bf9045e3ec47aa81650336323a119c8510e8e1aec4048faf104d05860c5802102c220fc0f088510ea21b7c3a386bb104e30547768c1683c32024216888082c30084018818b0ae207840bd8695015643ac0b041e185ea0ba442887470d76305417a911b04a60abc0248496831707840c5817b10a21d1c35d84f4831708cc42887470d7607840bd84450e120bd401885dd09be08fc2e284c9052614540c5818904a616a412084191cae0ea41d18d470f590a4e0bd8d28847f2144149874683c308cc2c2823f220e182c0f0423f8b0a208417a84df105d08ce83688510e8e1aec4138c1502f61614431901511010786428874700621c8a0a7c8510e8e1aec17a858502f6053a0b0c02108cd054e4048bf50f91053e28a82e880470c3c0118dce82730fb4087cf1515b5008e0118de90a0e3832011c283059a09dc64c8c4c8043008c89980230042214470687470b22161435d817b1a3e2f9428787d4807f18fc1f3863c8047008c0a98dcf007e0534706814f1d1a402c08785e11fe616546f6854507f62eb4898403f804607840a98e0d1b9e0b3480585dd055a043c322823302c23dfc09c8fdf058e3a0c6cb823f0881008e0f088510e9e1c846e7848702a63834166900b0bba0ab40878645176e00cc1cf823302c20ab463180231a3a00fc6178674873f00c40a08d5283c3383416685dd02a6043c322913503c20e7c2a88f411c1a0b34322823318c641440428652873f171c6e782cd0bba0ab40878645130a3e2c7a082c7027207bc08841e182a60b342ee82ad021e19147a0830a82a741742f08545073e21443a48033021e1eb40a98ad7097d054e6e7810f1f1604f42ee8645059a3d041cd912705ea178415590cd061a02f42278e3502a627f44ed8a4d03c234544c8439f90a21d1c019810f0f5a182423c817b0d76432c1688723182a4492168c47902f60a4e35d8235982a20ba10dc7e9032f03044404161843644fa0a9c2f515a61e2a087c5e10c8a058415582f502a643343968e35089e043c49c41539c1a0b340b082ab032e373c24f849d09c21784322847918fe3fec1868153046a113c5fe8293073d08d62e38a2c82c313845db8dcf093e38340b0858e832f0ab46e7849f093a08d40cb86450ae63ad42c782d10c79065e6e7819709c22eda11acdcf032e138411a8573176d08d66e78645029e13840cb8235046618e45ba85af0aba1a0473d8bb6846b08d45db4197855a127c24e864509620e542b88591127a01ac646803f032d145660a8b9a89c3171432284e10ade2dd2287c24104a51386270885505ea178471a858502f63af2270c58508123c2c89985c50bba3ca226dc5dd05ba1cfc31f44bf8c12334a25ac2a91769061e0c384a2888318fc7a08fd281930b740648104859f0d6c3cd41bf80563ca20bac5df10a21d1c35d85c5098e136c12485c10882070c0e7817509c216140bd8259015606040df82a901be1cd44a941bf90a2) (ReplayFast.packedGroup 6 0xa1403a40b3807205140e183f3069a014484a8df70166056e25081ba8167063c02880ef04720e6c059862d0c860724085904f13ce056c4b741c98036187c3be83b30f8a415a0e1c96b00e210a401980ab0f7221443a386bb0669030e12e8e0280eb3cbc0a281cd06ee108c07b8da08073006c0a283f107e610541cd834d041a00e4224837106ee0a140e6807501de01248008b770c921774061905316122c444c78315128d030e1098e231bd901d61428075039a3ecc0e481db042608cc02383af16be005436780c310ce33ac0e142338bbe0a140e68d091c4607cc3a18d57084e331c0e142139282339a0e4c155050a414c6688a3e8387055425087af147a0fdc5944039841a05142148d651fde084c75b8579028a3594214820d0426368c21185bb1b36009c01581f303823b240fe86171bc60e0c18187ad015610047f78039050a2f7c6a684db0f5e11cc22c871517860cd201cc4291b46009c6f18383084616ec7008d65015616dc2008601007207244aa81c28427108c2dd857900920abc89b8d9b083908362bc82ab006601c421190cd041a012489b841d060240dc182420d803600cc03884230af22e8c6b2842901561004106896b1b4607240138de30706070e0e18334841b05142668e5b08460ddc28b4145828a15e41de80471c8201c46d141d9884e3c4c3674145977605120ddc18f04721ebc82789e714d905162418571028a06ec1da81d9140e41cc6428e9e83b3006c2b883bd076a0e4c01381d90aaa450c1be87ff015605140dd83830f5a0b240bd82590d721c445ae41d9803600743ca838108421ffa0ddc571076a0e4c84a8df7089216ec8a181d91b1d05160a2820d084e16dc84a84290ae20ed42ad8559077a00cc6228b731e3e38840dd8e9e841b109c84a8571077a083436780510052398a106c01b02de1c620a2c01b0ae20ed42ad83bd0726009c0a284231bee1ffc0dd837d188a0b220a2c01b0ae20ef45fd8027076a156c2ac839307220e0c200842116be44740b4816f022e303478e820d050a0bb482e81450f5a1ebc23984590e2a1d24428878514462a42106c0271b45076600e838083931f9c84987e283871eb435c86c30e221d4422c885116ad00e6812803883770dc480341b5a296298c838419b8eb60a8c065418b8ae63bf40e38075172243f2094c3d706bd049677483d71e71047624c884881e317642ff407d82fe08bc5b78b7a80ab30743a886df0e8a2d8c3a386c71f8e2f141738bd918560154092820d00fa0f4c60740e78ad2181c2728317222d01ae154824920860a6c80881c901b201aa062c32d0f3501ee00d895a804b1d1c3a886bb0dbe09640788c2c803b0f94654401b81ce009400e80c500f6186400d861b0b8a063c811815d035223cc4748201039e23c483b86590d5206ea03dc0e700361714012807b003a170c47b88eb210606ac482854d11fa007c1a684f1005e196434e896c81cf007400d85c501ce063c62281cf02522404451811d11f904a607385c5031e073c6228025003a06a447988a111e204761d583631875039e01280c480f7009400d85c50b8615148298905035223d2012c01b0b8a170c012854520a6371c48281290036171430d861902ce0472012c5c30b8a06d4073818f00f60094278801d0336141c2a681c3069a062c49441c38036007484184f1038606b447341c3878e06b44708c8111bd06d603d8025003a17142868519126624ec0d6891311ca422c1d8826104ce2494453891d036a233a073c07b004a00742e285c301ce24a449785070a9a24c41a681ad121623841d8826104ce247c4528919119206d61d581271c11039e012801d01ce141c0cdd087225d039e0e7807b09e200742e285af0b5a170c28e854d069a062c07389270d221bac3328cff035a22a41d888e681cf0f0c00d801d210601ec27880e719022422073c3c304c2099c0738c81118d039e1e180e7040e0f0c8548bd68317006c84189351242081c345890d04c2099c48d8127119501ee01284f1003a006c48289010a1a141c03d88ff120e0d6447c826104ce23ec4628213024e1a2c47e4025803a006c2e28619036624040c583b111fa0ef401288a28317006c0d9819a804b0eac17a81c2803b0074012801b0316066e0d888d6831706cc00e40c58036031400d823311ad03160d681a711d5007600e801b018a062c1bb81ad1209062e00e85c30b8e112a062c01d004a17142e190e911c9007606284f1004a006c0c5819b069a06d446b88e511c2007446f831503b21964374833907a2239c2838233835223520ecc01b2202235a0dac92d003606b4481419b831617142e1819b0a9a24e20cdc79b06ce0d6c48f418b804a062c2e285c306e615320c5c8e5125a24e2062c025003603144828129835a2392062c5c50b861512012c025018a04a4294837f0b86171c22740c5818a00940948371003606cc4814025825200941b98371127203162e18e34804b0314012411da046063a062c129023a006c2e285af0b5a186c30985c306ee15140c580c5050a066c0da83c5061a24f429341b58b5a16cc1798d59190d066e062892b086610bc49b418b8b86171408e8e8302520ddc00d861b0c260a140c58263188e0c320c5c5c31c6a2332094c79b20f604a42e283d718fe0d0a08ec909003617142e188f9023a244c2a6854506e6))) (q (q (ReplayFast.packedGroup 6 0x48c12985a30e920bd40e087d309a63a9c0748ec501621f5a0e0c78302fe21443a386bb04b202ac09182530b52168c3a484c90ade355c52e87ad1b4a134a091c56f0992001c2c2906f0bc2048a0c1c0390a963d820bac813045e2112068c573099e07047e0858d045101d60408885107e0aac3ee4007800e092c124824110a21d145b187470e261aec0ba84cf0bc201d42b880d1221201441ca80210f5a060c54480931c5a0782068c075000e16fc0ba85e1045a03447a682f501021784427821b0bc2153414986490ae20bd42f08453164a09740f7849481a3133c2df88510e8e1c4c17a8039064a0cfc5a887ad006202044468f1b07064004068422d82ea178404f80390459060e0408f33102101d60ba8183000e092442887470d7605d40408075058e05ec11a4075800e09240ba808110a21d1c03a82d1055e15cc2f082218c92051203ac007049221443a381750102092c2df809f105e0b4435d8d3d216a305a003c175000e01d40c1c5e1176e0142056cbbb0f5901d60ba80750072027c04088510e8a2d8c26780ad0dea15ec44b89ff1c8902b603a80390062027c00384cf0bbe02cc20088510e8e1c4c0ba80810bc21eb47af888d08b2116c1c180cd22123b9c0284075899e001c2ef82f502ea02042f08ed900ea421420e80510a9a0084250845316b501d62f0844b02ea133c02d8007013e020476c818f0bbe0bcc2b880b3080221443a28b630e8e1c4c17a80510a9a00cc88981db152608841c680d2803702cc72183f9015a3ee2003c573099e177c059840110a205d4040801b00ea027c0188ffd07520e8c00380ad854e0fe40e382e8800f133c2ef80b3080221443a38493013e05d4040879f0e121aec278888510de20c420d84190486060c2e680ad182a0c9c2d5817d098a001a1d1c01b02ea214426785df016610042b98075013e00c40408ffd075210441d184690102353c2b9874f0e421d145b187470976050444b8e450af627847f082d1055e1cda1d1c74516c602041d143a98e8a2d8c3a3871301021eb4446845907060e8e687857b1c8a225a03ac4cf0bbe02cc428874701024214205820b228a0b4200dc573099e177c059840110a21d1c38981750102178402d801b081a00e484282f30f5a01d43f183a3075210740238f831a1110760ba80810bc22234116c54d04590e8e2a681da80eb00e42ef82af0092114c89b81a1083a0e8c834401b8ae6133c2ef80b3080221443a787210e8e1c4c040809f1ffa05841578049003637cc3d6888d171e01d20b0c08102c10cb63e78bf510550b866718426855725cc4114073983a1d1c36386bb094e01cc8a441fd810220ba0ddc09f004200e42ba85e10f360bd40ba910b0a960a1451d4081936e02020acc1c9067d02ee6ab87ac811329040594081811202040ac80331075020621685e105c202ec040815982b20bd435840bb811221d464580bb02b3022441040bb885a1dac77e408990a21d1c21684d9017605ec29280ab1d060364044842d054e09240e38f0d1dc2167466240d9889e37cc023819281130bd405d817b011217843cd88510e8e38ec196852501561aec60a8f4b104d02ee05d808905ea13642f0854d050a036205dc42d01121e6c17a857909b217842a680bb1d2607bc22390e6817702242f084d90a9a10b417a85790176114c27b83a3164903660c28a7a817710b42bc82ab03fa10b402380890bc2114c6d18450811321443a3842d08d611ec1248089015614940bd912281130abc02485791aea044c06c80bb011206ec0ac40bb81b202ec6f6447b885a11ac42887470d8e1aec039878a88d700e4228c85510a21d1c0c28524889f0714377438d871a2a243d6442d885a11ec42887470d7606140198c150fe1111623587ac888339fc3d64415826236ac89041ff8f36319c0ff896887ef3c7c73184230bf625321e9c249102a353c01e87ad019a385c1e98bd487cf38ac3d643d38db61b643898b631dae1cca1e8c05b1dfa385c0209042878f140428580b2878b2c1c5808457141902a60548d3a85472dcc79b82a287830abc7ee42cd881613441664073982a305c0bd80728763393c3d64339854e0ce200dc01b225506fe00d81be8757006c79443a98036374a1d1c01b1ce50b2e00d82ca83e3006c0f8439f803640621c9c01b0ef90d9e00d90bc86c7006c78e435b80362e2a19fc01b0ffd0ce600d8a24862f006c5ba431580363c0a187c01b1c0d0c3600d8530860b006c7eb43018036419a17fc01b1d610bf600d8e788533006c14c42fb80362f3a17bc01b20350bce00d885a818f006c06342f18036146a177c01b216d0bb600d90a485d3006c77742cd80364192164c01b20910a8e00d903c8527006c5bb410980360422146c01b1825099600d8b64847f006c75c423380362fda106c01b1c1507be00d82fa82e3006c0b841cd803633c20e4c01b1b09070e00d81ee8377006c17e416d803609920adc01b02d9051600d861e8167006c2e0407588e61ccc79384ba807300e40e18075016627d402840b380ea00e40e18051089202cc177864302b502ce0a280b300ea070c01c8051089237dc84a83031f6607dc2fb801b0b7601442b88637170e0ac4090815a828b01d40e1803900a237dc2dd80b3212a0c0c2ec84491d0e180c79b85410c6d01d60e180748167070c059807590da) (ReplayFast.packedGroup 6 0x1c5e88449055a191c2fd800522b62e5c1a48cbb068e058487780fd062231bc74b854681fb001c224915b172e03f417c822c866f2e1465d915a866337a4003432d81be4042195c15519a2268a184c0071cc2259a183c0fd02a9047611c8a6f023a2a5217dc23f053d097e12f825d000e2f4411c83fe85df001c43683f4859b0d2c14f42a596960b3c5aa42a38daa0a7a134cdf9000d07fe13484b88183030423e80e683d7174435e8487093211020f1c15f0d0507660708b1e836b008417d80ba82f32c140fe8b0c82c30084222415f80ca2f4a075c0eb030104e62bb8d5081af058400a403f99ee00fc07040058a7a15042eb8bd10c8e17ec002893f0daa166c4d4818f01ae0c1c09c821b0042057a09ccbd10bf61504002893f0b3626a42eb86470a7a063c06b8f9906220a941568139010e0c1c15181790f6610840afc3271c4d04e636a8125031e0ff41ea8cfd0882413c1e281fd14e5035e4d4893f0daa43d42818ec1011638bc8a583d706120b340ec82ef036900162a0853d17a217ec323800522b614340af802303fe0cac8ad8b97065a3eb411680d7027207b40f181eb0a5508b621080fd045a1112196cba106bd0cae2a083ed02bf15045e885fb22b62e5c2868005076e057c1b1842681af063c8278a74800b035c2a08bd10bf6175c8ad8a550a1a1c6c002413f827e33da002c00514b5035e2a08bd10bf6191c030805f00c6456c52a8b9706860d7c00982ad1f5a035c1958405046a04446bf90da8657018c02f806118ea035c185432784da0f1a192d0ef06850c6611682f9809e0f1217ad02302ce07d2174cb97024a0ed2173cd0118a5049609283f485a316f42dc851f07ca380a163ca1916b2115c5a942bf8bba3e9c05942bb9cba105c18c42b98042108a155c5071c4d05362dd85bd1e86060206bc14d01ad08b61168b14854f026481f42858eea2ce43c8425780ce018c844424790961e62122c1c5150d08d61888145010a07b4002422d963e115c507407383de01ca114c1c1079d08860108424843f0aa406f82a084370f6467b42158256060a017c34d005d07f61a9879a83ef0d643cd41ef86ba1e6a0f2c5350f35078629d879a83af0d843cd41d586d21e6a0e9c36b0f3507461b7879a838b0cdc3cd41c1887a1e6a0ddc455082503b622a80ec830711bc3d6418188e21eb20bfc4690f5905f623187ac82c30e5c3d64157893e1eb206fc0df0f59054e2a0833082a3190c1cc414f8ae210c20a1cb130f35048e126836681d31354192407380e603a44be81d1130103a60eb81d481b343e4226829e81830cac3cd40af946a17ec523408f811e1e6a04fc37910ae1e6a049c15b07dd02060fb8a8480eb0d7c226407394be25c40e98a6680a30be43cd4007800e1ee201ec297043d00ce23687ac804b3e4c3d6402188121eb2003c8510e8e1aec01e807500a200840198025000e02042f09053112e01cc4174075810200cc0128051055e008400385e120a6225c41788431f220adc17387e50e8d015615780491a8a015474181930056036477c40558ae6135c4f081c5030206e2028c0af10a21d1c35d803d806616140bd84c280431784010809f007a177402a80510ade13242c281bb17c6310c56583dc80ab00f401085e100a2027c0198025037626240ab403d8bc200f4229803d0102008402a8ed9000e1784142821480ab15cc0e785e10992054a01ec8510e8e1aec2ee8025013e00e4105803d09921614059817b04ad00f604f80210bc20a1417a80070a8a10fc0388b24806700cc6e880250066008400385e100a215bc264858520de1a62019c5e1004a00f42b782a90066088201ec0250552001c019824900ea00f402a40758bc200cc221403d902a071c01e8d4f1e1a385c06d90f3205a31a46738c9b1e2e44a202ac03308cd0096003802500aa01d46e880e880eb01d423c817b0a1101d602a84c9004a15cc03a85851ec200e40bd8529057e027c0f287ad1f221d1c35d8c15065a024c4134075800e17842a58cd700ab009402a809f00ea00e44288747010200846e8882f069e1d3c39087130fd2210c8068ff1129e1eb203ac8510e8e1aec02a80251ba211e46da81fc80ab0154040885100661d1c0b082d1004a15cc04080070bc200e43cd85491db2442c03a8081066e224a03ac2f50bc2280a02ac08105ea050c02a81230fd6221421d80c080ab21443a38709010201d402a899d0f95015642880750e8e1aec0408c171fee1dbc02a87d0828721443a386bb05ea02040038143029e05f4420881b182a05ec0a8847882fb2144040805512e620ba0a8c0250ae6001c2f080390f36152488583371fa9015642887470d760bd401281cf01021f2c60a817d00a9053e04087b48287020444b8123804a3bf415982a7038e21443a886df010215cc3aa857b13c2408c11582e5108503a62b98150804b0094057c8510e8e1aec04085e100a220340198faf105d009600385e109921e0c0bf8025015e060c42887470d76305441087cd090a053a057c0250f0605fc27140258f0605fc42887470d76094c2d482f5006613242b780070bc2048c07481830b4e1eb43ed80251b4a1fba012c17f0e8e1aec1298245048e16a412c87510dbe1c4c00380b1015e221c41f888b1eaa30b401282b90576050c22f84610cda0f22074c78302fe21443a386bb04b2)) (q (ReplayFast.packedGroup 6 0x14a46b985690ff620ec7208039017900d60038003002e069c29286db0a82096435f86d70f6e007c0d381990a5235cc17582e50566001c2a180770be217ec03c828101363fbc01a4079800e001403b85670a8617dc04b8cd1006a00e48358800806b159c7b783bd220d007e00385430f61005e0d48003002e00d4003886d00ee415468d8169153208040c781cf08923a0c63f803900f208ac0d98ac30be217dc2a082c9036a070c8a18ab70f8225e41c7834b003e2af41d283a7077e126c5ff4035802e000c0d981ad151e04540098034822b001c03b85f70892108c00384490042450c1c78489151901be1a580690349005e00b806f006b001c03b81b3035a2a3c52b85fb0be215040d2825d006a0a7a037cf530005005e001822b0366001c03b801707022b0c1be85f320aa1d9c05e857704ba0abc6f390a1006b01a411f4017800e150c1b64003800e01dc0a481150bf6150400190f113a1000e03789c3006a000c0b381a91375000e0038149022a150c01a806f138601e41c181d9039e064c00b8029139a000c84e8c6d0cce1974017406f806a07640f48003029238dc037802f000e052408a80350a8237044dd81d903be27040e786590d52058a01ac005000e052408a81d9136a073c2a080770bee17c416289c318d20c1c1ab8329192608f40018e3700da069c4dd802f05da196c1308dd10cca3b4401a846512c50c1e4e18005000e052408a8541205a07642b9908d034e26ea162c1ad136907660028007029204542a182391386266c0c7818513690456002811513ae08e4183411593ae0c1c0028007058a190c0ec8db30bae0c641ab8c9313560c4415781148623001466842c5800a001c18c831113ae01dc0d982c5138626ac61484a913aa12bc4e985f9062e0cae1578293022a05140218d7a83b3275c0d989c303b20eb218cc00513ae31a41834317800a05543bc89aa86230c4424989d48623001431089d702be3d6c11e83078366270a162c005036645544e14149800e0b144eb814905c62732162c1d51399076600281d9098e40cc11c41d9800a275c11c857709d606ac4dd41af800a443209cc005060d043e0028cfa8123069c0d88ac280ef001c087807714ea02442a1904e824f05cc0cf4091964201dc0d88a7480ef001c0028077021e02442a08b89022e2c841628e1d08923a0c0e789f71b2e27240d98adb03d2455468b898a812301dc70e8007021e04e4590854313ee001c2ec8c7f1d0605ec03b80cd021e2f9c2df82491f4e0b243c5801700522724351898b00de02440938dc3005d04e600380770a52176407882c51c3a0eb430a81bd02723ef405940f3800a325203bc07704920b146a78077941e01dc0ec80f315b61eec0d782b502be124c58f42b5800e0014126800f0bb2069413e8f9d193106be003810f0a82045c5908e83035e29d2079c005000e17641268c29186609ec0918c990146085c267835a80ef001c002810f17661d8416282b5039e007c1888a3900ee00bc32d8665062e2b6c1948c9301e6262a18bc007021e2ecc2a08f15035a44e40b38a748623001c002810f17661504757915515b63c540d68be514e907660ec8005021e0b141888a39062e3342188c0051f9e0c4457c4317800e0abc7b8844905710c463c587bb06170adc170c0050f25043e0878b1d05c62c0a087c44d021e0b848ad410f800e043c05d81d91766456c09fc0070c86175c52a81530c7618f41a0813e83b312240ec410f821e2c840ea8b02821f001c002915b0bea2c0c18580bd1ea60c441a4806900c632fc11e810e8623001c29e82c50526091a185c00722b617bc21082e10a7a143416490f685c3001c5cb8cbb21f2443c58f42c5800a279c6ec42ad83c2225a141c06700c601a41ec835c84df001c21a808f0bf602bc0fe8a3284772a4c1678a86846b00140c780d3109208e446c418d800a063c0698849047229aa011c00510aa0caa002c0070506008c0028855000e06342018bd1086a0014018841b0e1e1b0c2c38334831b00143d340c5818a0b12042ca7303fa29c2011c0070046001c3dd8de9010a05047a380070a520014018818d0a86441c11a418d800e1e8400287a700622f4421a83ed031a1d7425e85670e3a1c2413742358c0e252c3d84085800e02141568647046a41120f6c0e109120d92042c0070e36001c00282e1055a191c188808501be31bc11a8bc7022a3b3474d89870f4102160038647055a0c2c1888219019a0acc042823b063207b418b43199daa001a042c0070c8e0ab41858311019a0acc0428317822a02ac364878a85c33d1c00342b5800e10d41bb885e84df001c5e88435000a191c20f831710a903f682b83b307e9001600382b501760cc40028bd10bf603f422482e101c209bc8ad8b9706920d1c0338011207e0c62137c00717a20cc42fd82b5000a09bc0038bd10662112415a80050c8e151c1fa8cc917b90b860118006856b001c5e883310bf6112400280fd0d0a0d1c8ad800717a21084198800501fa1124323854707ea0fdc15a82e086bb1adc0b042e180560b821accf3b07e908b6244822c86a72a3c0ea8a8081fb001c07e8de8869f07f45a6434d85ee0fd2163c2c7067e052c0ea8b3b08ae284a19fc14b03aa2d02163ca15009e0b1a116cb4103aa2d6207ec007055a2f442248647000a03f425583f481fb) (ReplayFast.packedGroup 6 0x78e05682e5034e1064079c04f00ed02b61cc80f316463d6c0af81b5041a02b40f181c31b8e2b720f1c3991eb60f7c0f18864838715842b286150b6a0452056c39901e62c8c16f807701c224441678b25015a06cc1b38167051e070a16fc3991eb6057c67a832305a304f420840f3873203cc249889a824f049c59940f3859e2c940798399031a0edc56e418d8732371c08f8225040a05cc0dc8615022903ce243839905a22c3459380f315f62bdc0b98205022a18540cf40f3859e2c940c680f30c2a0b7a079c39901e60b7e1028114831b059c0e240f38c2e371c0c680f31b820bd2168c2cf164a121c1cc8795040a045430a861705be0d241a582d102ce004c63f8af701e62bec0c642df960a2c5c1cc83d700ee0ed41ce849310e90b461a4834b02ce31fc53b42cf8a520a961028148841b057c6b1404f83a6013c58241fd859e0b8c57f41cb84fa09dc12483ce8313019c81f41698312074c0b44189965a0b3c598416983ee2cba099c013001612d205fc96512c20d544b1409b801e002c64d81cb0abd001e188800681230b3422582de811b3d9c24a40178266005c0098a84802f002c0078017017e04cc2a3809b00be032c7b38091011a021c1fa839b02d210944c189f3145e34544e24169831207cc0b78a58802f005c099854700c615d400983451b4205a4847800b001e34ec294806121e60e640e4c199084a05fe15282e303fa114a099c133002f005c1d041338ae2068400580131f4e017c0078133019641d2099c1a10026018c007800b1cfa0d74048893d03d23e9c0e480b30686021c04d8363058a08340dd80bf06b205fc099420d8016368c10683a9072d0a9657182cf15c9001e0e981f7000d07be0cc8e268393018c009834303b5047615281d303ee2d3a04dc08b01230a7c00bc0632165000e00b811d00060d3c234807708960b3414f850d0a0a108c108846f0862008424483a6800701dc00b811d0006112c1a78163084207bc0e48469046616f404d83611e620b441af827501220d4a13ac27507dd0f2e1b0899883932e5c0e482f3016632d4033816114c60a9c163411d802e113408e436184ba0bc208ec00300ee005c225834f08d20b34080829f0a1a0db4294811d07950d3e00b8003069e11ac14f434f80ee000c00b8163069e32ec1a38d5f0022003418f831d017e0d241b0816100ce03b4163434f80ee058c0f7c1ef03aa0d3a0f7cb4303de2cd2237c29f08460f8c236c5bf05e511ae86e8ecd068d047617189a702390f2e1e58ab688d3005c03b82c5003e265a233c3e308c740941a5411d80ee2a3c0b18a8a815f007c1654005800a0472003c0af000d036606c8006850b00141424055800a0152194c329000d05d6002817481e303c40034213800a084a064c0c9000d118600290aa806f00dc003419d833a001a22dc4a5000d115e0028be088ab0014611403d800a00f2229c491000d11460028eae871f0e3c003415382a6001a080c101000d0c860028321000d05460a8800681bb001406e4147800a051a090c121000d04160828006889f001c0028686889700143de4449800a266a223c0051f9d11160028f6a888700148a8443f800a455221ec005192508260028208887700148ab4431800a31a2216d115000d109600289e6883f0014614441d800a2e5220dd139000d10660028e54882f259c0034413800a3e22208cfdb000d10260028950880b001459b43f9800a3a8a1fbd0f9000d0f76002877287b300147f342d985b2001a1e7c005111d0f264368006878f392400343c5800a30ca1dfc00518c90ef600287f8876f001481643a9a0b6001a1d2c0050ef10e8e00289c687331d840034397800a3ea21cac0051d9d0e3664c800686f33dd4003436f9eda001a1b5c0051e890da60028f3c86cf001441c43659dd6001a1b0cf07000d0d76606800686b73b440034357800a301a1a0cbb3000d0cc67288006863300147084317800a339a183c0050c610bee5ef800685db2f2400342e59712001a158c00505610b7e3028006859b17f400342c58bee001a11fc643000d08f62f98006847317c400342178bda001a102c5d9000d07a62eb800683bf001441f41d9800a0b7a0e1c005108506d6002823c82ab00140aa41b3800a1e320d8c005108906ae29e8006834f15040034199800a08e20b3c543000d058e2fd80068293180c00341158c02001a03cc0050ef500d62fa8006803f17e40034017800e000c00f8035002e01e40a481150e8621b405e4115800e07a41578163022a0db20b1c00710da00148aa8fdc8293024452b81ab151d01e60028239002f005c01a8a9f003e06ac5774035800e007c00b8003006a085c03c81a51ea60456224838080f301dc001801f002e00d413081a100f2001c30e86171ca6361c5ef80bd0552040c5df904f0f16282453f828914c101e600f8003002e00d403b8005000e176412e82170472309c649838106fa17e4224833d0a260bc405e803104ca13b45bc81bb220e2f2c08880df0f1500d657781b114d241540b38767040a15dc6f3806f06f9007e0038017000601dc2fd85430a82007c01a905500f2413c5344079800a31a410b81a500260b3201ac007000a01dc2a085f10bf62a7c63480350b7e0bea01ac00700ee150c2f882c9209e295a00fc1a70006007c01a8ef5000e00142a088450a86)))) (q (q (q (ReplayFast.packedGroup 6 0x18416982d51d92133c0308249062e045c102801b01e5017604b8061014210640d0807f0c2e0e1c36a81d907ea110c1e8805d08b603ca050c061012e01fc30b83870daa076408d8ef2812f018404b80f106a2185c2be80a10146046c7788ef31b7a11540b2411b8276104a051c26d05e1028604b80f10c2a0d4403083630a322e5c687409780c2025c1b1850d22b5025e04b8019084e113204bc06122b614341b1806d803206ac8ad850d006a081416481ef052601b203fc3f5070e1b5417b81d880d7081413e827b04460f3a030c205003205dc26c817900e200c4030817b031e3a0c5f382490f16375c883805500450186035817700c2061450f406182ee018403f818513d101fe00c817902ee025c1bb807700fe0dd408d818514e629c41e19077190210cc32c87bb14f21bcc106857f14f9025e26c8185075a29ea035c20508a201840e5817902aa006403881bd034a371c0078013049609ec05984470376087a030c20502f201842288319077e311c097800f00220bfc204834b06fa139c0d28e2680c338740c8820502f205dc26c8061019604ec20f809706c6389c03582c90219025e03080cb00ca057c0bc801900e238740c8819701e20ddc0bb8be5030a3a92035c20502ea389c13c80291f4d01860bc801900e238740c8819701e2081405080a3012e02cc086819f00c239dc10c838c80c338740c88179012e04340cf806100d201ac0af8025036209cc6e38182833f003c0d2843d0361057e0c880e102be313462883e70569065e30b8cc31cbd06460bc818d8032062e0388022830712243c58a1115fa0a24567417982ee13640bc8547079905e600c844d070e1b540bb84d9040a066c2a38411037a03c40ec86150492067c13e40f7840a438487180a717ca2f8c07b900520d105de00c8177089a1ec43db87bb01360714249857522162c3c7ad833682ef1ec40b380f10c2a3ef410284c9033e0c020b2cb97029f0b1c0c1414d8692018c0338164829344b41c5411987ea456a08ac063022a018c00c80711fa20d0c0aa831104dd045600c80710d0a1d0c1a1915b0832389a003c00700ed03ce0c7904f084a2992056c4c703563d8204dc01900e20fd4036c3ed00ed013e2a38340805f113400cc04f073201b400c802f015a0a940b38373031e0e14539842f08563e142f58a7880db00bc0cc40198032065c1724019809e08140a48167003201b419d802f031e081408a861503322e9c6e38e2680db081408a86150732064200cc02f040a0524294819900ee0064036809b05c62b7a04dc39902be0b3a036c4ad0159006601782050292066400c824903a601b40c68301049208140a4818d04fa045430b85571c3a0a82036c24900d2081408a86170c2a0e6404d81a504f20fa42ae81c301c200f40a6401980d2081408a8615005e06640368177029e0e0c00c406d8732115c10281150c2a0524017818d07c23e5c13f82fc805f013c0dc802f07b60f941bd402f840a04540dc804f02f2185401783f1223900be0178487037210c405680f300320e0c03683e881e706e4027833b02f2081408a861501e60e645d38257038e115c13f402f837210c4027817902321e541f1802e823306e4031839903f2115c08c818b1655046602781f9073206e422b806302320fc40c59110823306e421880630032062c08c41f9840a04540dc84310c2a03cc13f855d03a70e0c1c880188373074c20f80f303720c5c10c81f784ee07d61c680ca83a708140a4804f03720dcc07980011c4a03cc00080ad03a610ac7d041d381e60e6489e41b9840a013c0bc81150c2a0e6414f819183220d2a0d8ce27106a059c7414175906a389c0b38c7e81e705d4079841f086231ca079c1b1040a045430b8615029203cc17a41b1840a06c40a44175840a04540a480ad0c2a185c0ba81b19b8e065e0d3804e82eb07ec0fc841f08623aec6e08077034e074a079c167009d01b620280f300320e0c215806c823315ec1c1802f809e05e40178ade80db013c0bc83991b7614e456f8597005f065c6e381c2803303cc0278179015a0e640fa81f702ea36ec29c873b163206e435b8c3720f2081c036808b131a0b4400c802f0cb21aa437990c10236046457e89f9007a0e541398acf050e080c0004175873202b4027817901e607d40ba81b10372083458d83df095210bc09e89fa83732cac58c854f0aaa15640dc41b18732013c0bc81b100ca057c5958b190aaa329410281e3851a3d3a0d8c3990362057c1128b2a836305e46e381a50016003c1028115029218540c68b3e82eb0e64056804f02f203cc0fa81f7036207f400082df03c60d140ba42df82be088c57e41fd89f21eda0d8c04f02f201dc0fe82d107320acc1a281750362226c16f82b7106608147444345809e05e403b81fd05a20e6427984f900020b7c0d782e39652059c0c78449030a29e216fc04f02f211440f142d1873228f451b815f07be0b3e28882d1095107f625b80ac83ef2b6456f83df095204f421789f083eb03cc21580ac83c7371c5f2820503ea0452079c0f300ee0e646dd8b0f015a12bc2228a3482f3069c17240f3815a0e6425b84ad146a06bc587404f809e03cc0568a0103f9013e05681e9022a18540278077024a07f2056c0ad03d20b9408a81a70c2a078c0fb8077024a05e20fbc2e5034e07dc56e850d1619) (ReplayFast.packedGroup 6 0x58c11f832106e2010400d80bd008a0abc017899912b20db2017c001017a0b64130802f06b602742328f70808b00047a9804102c61ce44cc90610835006e000804100220c8411f801b04c200bc1bc835b0b76011416c8465021a021c61b83fb16f20ecc5b98562808b0044038831100020104190804382c621544d7404186520c5a00dc0010642058c0388999144e05ec00d83110002058c4cc8321040a0b6402083790086043470e82811fba0f0430e909680870814043802907f610b41d54041800208140ad817b0566096c13180b30f161a8c066810d005202a40c9401b944e08142dd85bf0242032417f8e3f0f160acc16d86a3019a0c440868ec9010e0fec191801a802300040b18205089a004419083f508321b540cd804301763994016821b04c20d944cc83db031e0ff40e7804112e9010e000841907ea0c842268163047e0814210802f1332289c0df80ff05920a4c65580ad153a07142304011800211340b1823f040a00241fb803d06860bcc009801108160c7c12e804301561a1400182751332066414983ec808700241fb8325007b164c1f18364805b08fc0164035800200ce0b18516805f000413081f105d9008e1708855039e02f4117815503320c444d04019800202f40cc825d031e0cca004c001053e058c07c400780020a7c0b1837c80030064000823f0682002403881670086001c1498022800f00041a08009034e00640ce82d702ce01c43c587a70c16441c0188529086a3964003402d807e0d6a004c00106820814004819d06b60b0c176400980020b74017800901960b5c11f802d007a456c01a83f51f6600cc0278bdd1e3e2aec1584033800200bc01e915b05ba0d0401985bf0042207c10d8364807b00bc000834107ee054c2058032806b00bc00082db047e456c1fa8293006a03dc0274035800208fc20b80428067000411f8417005e0b740048341040a0c9c019800d02a60b9c2ca8d3d022900ce000800904660054019816b07e900ce004800105ae00bc1a0915b027e2e5c05d806d01d5002601780010012004420682bf005a32dc213402d80020d047f481bc80370f6c1b240078b4a1ec2000c019000201c400d4001800201840d584c7000e00f40224001800e010c00d80011c3a09cc70f878b209e001c70e8c150d722d8c3dd830b03d5006e00d802280030d8c0008007040a387404981ed1c4e1104218841f0951001e00d8061040a001c01682771de63bc480481d9078a028414a8227034e149c017857d00663e8a016c061005a069c017809b00c2068401681a7003606ac0178fb30a1a140400c8035000e0554021807b20e21074784808504de06141ee402d803600b4017809b01e218540aa801906220ba4137402d80360632003c01b00c200640168007031600f6033801b00321b5403a8350800f05540d3850d0daa001a016c061083e019413b8ef307b204dc7d1802d034e00bc019c489088100b620f88348037006c030803d005a00cc02e86d503ea011428080f10c2e104a02ec205003201dc02e8067026a04f4226844100d609fc2938b9705f101ae102827105e6456a02ec1f5008a14042898350808b081417f403380c200b400d803d04ee006401980350356143402182930231010e0cc80f28067081413d8277034603c45b38615003211345cb812501360ee415e8bbd012d00b601e801b00c2081400c811700e2069c01880f11d96185430b8581008a00cc70e827704f6068c5b3833d1f4e3c5c0168043033206d485180ab0f16441c5e5404381e2185c85d80f3008608c2016c0cd01e2185c30a843f01ba04e4016817b212e408c0db8bcd0f1500ce03081a701e2185c00c807100360174019812f082500ce00c801b00e201840d380f100ba06bc01e8045040a1854327827b00662d9c19e8fa71e2e1f04687405d8c2e08147b88197049a09ea022c1a7003208141b88b6704f60efc70e80a2807b018400c805d07b601fc088811700e2069c07882130c2a00f422283fb010e2574079403d8032017403f811100c20f6c00d83f310ce069c078861500e200f41f584350b1a046c7b883bf00d60e8c8a6821501d23e9c0228ef70775046e030805d00fe04440d383f31f761634109811707b6006c10281351d522db413d80e91f4e42ec74980f28223018400d803d07b608141fe83f50daa110c26780870ae2048c08880ed02560eea03fc0610c2e0abc07884170332063c155405d8036081402e838d1f2e09fc13b807f00c2006462382ff083e028c22683090126389a051c01900e2069c0cb80f080bb0174030407f80c2006c03f813504ee0176283805c80ff018400d820500fe13f428381e280ff006c0fb806100bb14641be8350807b08142c0401b80c201740d380f10c2e006c03f841301423bcc01e851906f900f6030805d034e03c430b807f0826028477981a105a6185408b80a3063210fc08d803d01e6105439a81928237185483940a380c201740d380f10c2a028c01e90728147018400c805d034e03c430b807f08260284779801b00e23dc45b480a306f9028607881d9060e068c6de8ef080ff018402e81a701e2185c00c8071026204dc7b88737049a2da40ac401b80c201740d380f10c2e045c00d8457072e111c1fd807f00ca04dc0888fdf012f10f4079407f834e03c400c81d9060e068c290401b80ba)) (q (ReplayFast.packedGroup 6 0x96000801102c6004c14f850d03322e0c2188dab01a1006600881ab034e091c000801102c6069c009829f0a0a2e5c02b40178022069c18c8342802700440d383f50022069c02d8ec0802300040f48141002610d400f801106ae0e8c0aa812d0032133c2b882150212110c1b880c3077602cc1c18401002d00662228011802244c200bc4890a5900460008451005e08dc00b818f13320554008802f055218745b9851920e500460008013003e051400081e90022006412e81cd22610066268800f00260c640f485230d5e0cf418e831b089a109c016816080230044000802f002e063c228823713310046000825d04c200bc228815503d20064008829b053a00cc19684cf0532036c22781ba802306842b3801302aa00bc00b84350282004400a803b0062003c01b86551bca2f0c2438025091a034c261403b8342004400c86ce8023000412e8013063207a401d8071002100ee01780190ace055400b8141006200dc0c790d900760ef40a4403b884a3c8201bc00f007500660d08013005e055400b8435028200dc00a80b7089a000401880ab0ace003c1be83610802006401dc60704690066391870b0db6006201bc1e9099e0992019c10701ba0daa017c001002602bc0aa402d82720b1a015c0730439005e01a8013802607a4166861702aa114400b802d00560fe405380491c820db4089812d1d9100ae015802d83d2110c04f831908da00042218017087e027c1b0808c802f05540098017088639041058422802f004c0f48155205600e47f7820b0165004e00b8013007200ae22283808027004c00b401b845e202200bc199002e110c7b3842515d6052c579401983be30b4404401786fe0c640aa84510702111404586d3021e3aa40f482cd0c2a379c00b85bf1c7e40447fc9112802f00040c781990795004e00783190d5e110c21481390882027c5cb82c680230bcc004400f801e004c74580010022004c198820502a614140e6825b05d9004e00b8019002608fc0cc843f0655005e0008011066214a4016801b031e2f8c0b380170391006e015878b005a05ec60a801b00320044198842d005e059c1fa80d8805f006c0188040805b006c018802b0f160064008802d085a00bc1b78041209e3052017c011001e296400d8f66805b003c0088a5900360cc401681671ecd00b600d803100561e2c56b828a8037004c0214019803200ac3c582430566004c008801b02f6094c35c86c50eee3f241108019056600ac3c58243003605ec12986b90d8a1ddc7e486c10e1a00bc06680310f4e00b40588181080235ba016c7a700561e2c121801b02f6094c35c8711070600b424481dc805b000400c825b006200ac3c58243003605ec129815100220a7c0958011066201040b383f48037000400c825b02a20b6c131800f00220ffc18b829e803300ac00782ed06b600642ab8559006640d46268e3f03020bb400c8557006600fc015823f040a1e9c3c580cf0eed006600d8033001e0414125835b189a38fc00883310032059c01f8f6706f20d24015903505da0554009823f0c42081465c856f028a0ac4022802d0b1e00dc095803b07ea0fb405f816915a2035450b404582ce0a8a01fc35b0026003c0088c4d1cdd0066008801b00660de40078105007e118c3ca8059003100fe007801b00660414120835b189a38fc008802b206a004c01f8221030200c40958041066a094c0c28dfc808300ac3c5860b220e2e6201fc041001e006c019810504820d6c00883310a8e121c11f8205007e107c022803919b200c41c1804d008e07cc0bd82530d721e9c38881dc809b008c203877f04aa1162022c35b040a08fc01f80110662151c39d837a80830004007801b00660414125835b189a38fc0159035002208fc1028193006e00fc02f841f002a21c402681f304bd00de06b8180806700040078205049a0c14140401b85da00ac00782050b7616f41408d0b003615540c0402b801e081412482d702420bb4140855704d5004e00980bd05b200cc0098031002200ac1b7838501562b5c6eb8e5d105e168401b40338026010405e402b8002004c76680bd00220cc4294823f002e002420c83f502fe0a4c212401780220cc411f820502a64322009c01105720004009875b00220cc411f8205005a00cc205804506ca00740278cef00ba05b401582cb1f36163c0c783c9002d0176008800f07fd013e008833106ca007414f404584360e3c14f40338022108a009c011001e08fc10290cf05ba38fc211400f80020044198823f040a09841bc82ed023e141c22e8171008a003c7a980210b0a00b4134805f228600e41fd400f80020814008833104c20bb408f817106b600cc16c846502e605bc009800f008606ec0be81570ac618741b44043802210a2019c00100220cc413082ed023e0c0c214800104c2099c102801106620bb408f817106b6341c0aa89df060605cc0b7815d0026003c0dd802302fa158c2b98199028e1dfc4ca899f1342264c4d2809505120804347401b800208fc1028263219e00b2008c04300220004019818e802300040b180110086066400d837d008a2662021c0410622013c020823f0086079c21d8144808700040088071017a0554021404f80020044020801b02c605541be804506222872022c00104c2400c1764041847e0b2a017c6a30f15006e000801100e2) (ReplayFast.packedGroup 6 0x2943c5824900160db4891400b8af201241578d750226114418c8bdb1d51002600780030eee02c43dd87b10c0e137436d800105c202f40aa831105d608ac4d740078002222a002c1e10189000e3d380018016007c0028001000e0bec0048003001a004c76980831e120054898808f00420094153800f19ea00740b040258002001400382fb002a1b5489840218002007c00980152262019c1538282802b004c002800705f6007c3428b97068632d40b08067054d004e0028001000e0bec00f801306be002400a4013803e0014000800705f61a14004801319560052009c005000e0bec00f80010d0a44c45cb803d196a0b1c009401f801a092400381e900060222003c00d003e001c016802104920c32010c0012262007c0068005069a00240008014803f00040388005012100761fa807b0726051c1488dc90055002e001842680130034002801102aa001c0388319069a0d2400440078846000e000800d000a16dc2df82cd00e2000c0088155061a0d348984003800a00042db82cd00e2000c00f8003004200042db800f01c200141668071081a16fc8988b9705e606240a74003804200042db800f01c200141668071001a0bdc1a683ed0459000600c84290002001417d83c900320034211800305820aa405b803716be001c21d8baf031e020c70b400796be093c00640038032108c2068c570006000401c8303053e1cec00c829f000200e400282fb0336101429c81a507fd000e00c84230042182420585bf004a000401c800505f60f240a8834b08ce007403384310336000c071806f0502122488387bb05662b24014828480070c0c00580190846102c002800105f60d2c001801d007200843e0840d0b7600340998007052e1592003c2a900c609446fa40038002001417d80190846102c001800706320d2a001c00100721112000c019000614a400680050012106400083f500f61092001c019085200cc006801921ba0924012839f039a13fc055847f0006009c1c483ec806700341248025073e001401982f701560fb40014033803210a2006c00f001a00141028071059a00e41e4852900821eea00fc129002b0c44047401380422e5c00f8160801b0054006801900260384019803509120c445258a4f03ae290a01ac03507d600ec094826e807711cc1d2822900a215ec01485671a1e118201acb97003244c41c1843507d6351a019c01308e6003400c80150076010c01a8033075e043421080b5016e00fa019c3d5040a0bbc74d830f18fe413c019403f840a02e47ef818f209e0c54019c0e1006612243528a94806b00d401f8426806b03341c1840108be00d438a904f1786130a021c03b0026010c01f84270daa3f8a01fc0b5007d010e00280150076004c00680e1008a0abc30e80190086109c2dd84e9031e413c2448a9503aa2a0a021c005002a00ec022810b0085011607e81448087005401d905707760fd201fc6d501d900ee006801301c2006401f8043008a108405a814f01da019402f8067069206d4244803b067e2b1a022c043007e003400980e1003243bc1a3834300ce115c1638e1d01da031c12690748087003400c9130807f003400c80428027003400c8013007e0584021cb97226100fe006801300320084898801f87c62e5c0254013937a110405d809900261b54072401382c21104002810307260fd2006c00d07d610640e082b901c211cc3c5848915e206b40ff400d8382001410282cd001a01a4031806708ae0ae400f8101002606d428684ff14b20bfc71f8092801b0ae40028205059a007c009850d14aa0bcc1a18211049a003470d90ee80270384009401f81c24374009401580220c641a4801508860a7a00ac4430032004418c83492261001600b803f204a00e40178d67047e00140e082ad0285001600f803f007200bc00b8d67047e108c010801501c2063c8278004803f005c2144005805e08fc00b8499000a07445484015807e185401c8017204a00bc6b38617003e16ec206808105d23cc428e81db053e41544ab904d002900fe11f87bb007e1ec4017801707920bbc4cb403f830a1e842b480170c0e00fa014c029008601140238043005214a430381670f060b843d88ad7129612cc36e4047808600a400c804702ce06640c78385084a29aa023c04300520116278857b005e0064294819904d210946a58d5f0001010e014802f0af60b8419c878b056e010c50381b7081d010e3c584f10f6206146dc8045220d00a628b87b10a5e0b8430380290062173c278857b030a252c2b38ad7220e01140e380430ac2123409540458c421e2c02a83110cad010e77e80fb05660f4c3bb402980520f2427883ad079200e4020c6070f620a3c3d04029808213c42bd81e50a2e00a42b9814d0f620614122402989e2278463f83471d06073c0c98d1b0052002422183870daa10645f280cb12e9010602184f103ca011401a81e5070a0102022d0dd132e0fd46b3818f070a08ea021c3c90f620e142978041884a082201fc429084602ac01084771cb900060bf800080770d840004037832a0002019c25d000100be1628000805b08f400040258472000200fc217000100660b18000802f007c000401389120472008c0010022058c00c801308460a7c20580168033006400881a71ecd006600080190022058c009829f0a1a2ae401281a915c9))) (q (q (ReplayFast.packedGroup 4 0x1f24000801d078e005c3d380090032066405880bd084a10e44e2401d80061e0200bc017001e1eea00bc01f002e00a430382e10036109407a82b3056e1e2c79682a904920ec4896847500fa1e0a00dc0030f61005e000801b002e209c00f82f6803700040ef82b71f6a202200bc00b0036005c0008ec48037000485c40178002077c01485cf0eca181c00d80f50566209c40482a9049201f423b832c8017000443140038016000a00ac01f0595002e00f8015001e002c75f801d0f0e005c14987a2802f06142978481002d007600f81850a5e15ac7428db90e5e1e2c36182f704a60c4c3d1400b803e14bc303801d00160bdc19787a08017002c01485cf030a1e2c26187650d7e3c0403c400b803e007414980290b9e0614297800b0f16130c3b286bf03661b5c350400b803a09240148efd1a9e0acc005401f805e002200ece130029005e2b48052802b003c00a852f030a149426082590d821c343dd87690e62173c014862509f6100c6b64015830a083a009c547001100360d380088017033406f8c01091a1c5c3b6862a8013145c000800f0f761e9c3d8818500121e8472c848101cd002600087b1001e00243dd81850c0e0b843d3800b084a066456b818f041235e41d6878b002200c417b8b7b0576005c510400b8002003c00487bb05c2) (ReplayFast.packedGroup 2 0x181c00485290002128c060800b003a006a000c0010061007600f82928037000440440198f62000401880010f4e000442a8004802f000444040038036005c001801f12b21dda001c001001e03bc05e801700061ec400087a701621eec2bb8009003213c4014843713ba0edc093885c802f000400b8023002e)) (q (ReplayFast.packedGroup 1 0x5411a40018f62000400c80070026002400780110a5200144a581870156002c56b80090a520074020400b8da235d440b4007801e001c00b8019030a) (ReplayFast.packedGroup 0 0x800d0005000600080090356000e00187b68003006400780010c0e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26135 : (runProg 6 (evenMask 217) (s26135,get4 s26135 0) p26135).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h4 h12 h28 h30 h56 h64 h68 h76 h84 h90 h91 h98 h107 h110 h112 h117 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4037 u12 12) u56 56) u76 76) u120 120)
  have u67 := (R (R (R (R Z4038 u12 12) u56 56) u76 76) u120 120)
  have u5 := (R (R (R (R Z4039 u12 12) u56 56) u76 76) u120 120)
  have u69 := (R (R (R (R Z4040 u12 12) u56 56) u76 76) u120 120)
  have u20 := (R (R (R (R (R Z4765 u12 12) u56 56) u76 76) u84 84) u120 120)
  have u26 := (R (R (R (R (R Z4796 u12 12) u56 56) u76 76) u90 90) u120 120)
  have u43 := (R (R (R (R (R Z4873 u12 12) u56 56) u76 76) u107 107) u120 120)
  have u48 := (R (R (R (R (R Z4886 u12 12) u56 56) u76 76) u112 112) u120 120)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s26135 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5265 u56 56) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1132 7),(R Z7299 u98 98),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2083,Z3120⟩,⟨⟨(R u7 Z344 7),(R (R Z5776 u56 56) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1393 91),(R Z7541 u98 98),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u62 Z2365 62),Z3422⟩,⟨⟨Z683,Z6514,Z683,Z683⟩,⟨Z1650,(R (R Z7742 u28 28) u98 98),Z1650,Z1650⟩,Z2643,Z3691⟩,⟨⟨(R u20 Z877 20),Z6985,(R u20 Z877 20),(R u20 Z877 20)⟩,(R (R Z1870 u68 68) u98 98),(R (R Z2848 u53 53) u56 56),(R (R Z4778 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5539 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1171 71),Z7407,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2166,Z3211⟩,⟨⟨(R u65 Z427 65),Z6050,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1498 u125 125),Z7584,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R (R Z2448 u107 107) u112 112),Z3501⟩,⟨⟨(R u7 Z716 7),(R Z6610 u98 98),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),(R Z7761 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2662,Z3762⟩,⟨⟨(R u91 Z958 91),Z7071,(R u91 Z958 91),(R u91 Z958 91)⟩,Z1928,(R u57 Z2942 57),(R (R (R (R Z4856 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨Z289,Z5638,Z289,Z289⟩,⟨Z1235,(R Z7461 u98 98),Z1235,Z1235⟩,(R u43 Z2250 43),(R Z3263 u125 125)⟩,⟨⟨(R Z491 u90 90),Z6162,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1578 u27 27),Z7624,(R Z1578 u27 27),(R Z1578 u27 27)⟩,(R u57 Z2509 57),Z3569⟩,⟨⟨Z758,Z6886,Z758,Z758⟩,⟨Z1803,(R Z7809 u98 98),Z1803,Z1803⟩,Z2700,Z3837⟩,⟨⟨(R u117 Z1053 117),Z7113,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u7 Z1981 7),(R (R u121 Z2964 121) u125 125),Z4926⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5709,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u91 Z1372 91),Z7507,(R u91 Z1372 91),(R u91 Z1372 91)⟩,Z2321,Z3359⟩,⟨⟨Z641,Z6374,Z641,Z641⟩,⟨Z1606,(R Z7695 u28 28),Z1606,Z1606⟩,(R Z2582 u58 58),Z3620⟩,⟨⟨(R u1 Z817 1),Z6925,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1830,(R (R u117 Z2769 117) u125 125),Z3878⟩,⟨⟨Z1105,Z7179,Z1105,Z1105⟩,(R u71 Z2019 71),Z3071,Z5019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5274 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1141 7),Z7315,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u121 Z2115 121),(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u71 Z368 71),(R (R Z5786 u56 56) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1461,Z7555,Z1461,Z1461⟩,(R u48 (R u43 Z2402 43) 48),Z3441⟩,⟨⟨Z692,(R (R Z6538 u28 28) u98 98),Z692,Z692⟩,⟨Z1654,(R (R Z7746 u28 28) u98 98),Z1654,Z1654⟩,Z2647,Z3708⟩,⟨⟨Z897,(R Z6995 u28 28),Z897,Z897⟩,(R (R Z1894 u5 5) u53 53),(R u117 Z2862 117),(R (R Z4821 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5549,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1177,(R Z7413 u28 28),Z1177,Z1177⟩,(R (R Z2188 u98 98) u110 110),(R Z3234 u64 64)⟩,⟨⟨Z436,Z6098,Z436,Z436⟩,⟨(R u126 Z1536 126),(R Z7590 u28 28),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R (R Z2452 u107 107) u112 112),Z3517⟩,⟨⟨(R u7 Z723 7),Z6634,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1723,(R Z7766 u28 28),Z1723,Z1723⟩,Z2666,Z3778⟩,⟨⟨(R u20 (R u4 Z976 4) 20),Z7075,(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,Z1936,(R u57 Z2947 57),(R (R Z4866 u12 12) u76 76)⟩⟩,⟨⟨⟨Z293,(R (R Z5651 u56 56) u120 120),Z293,Z293⟩,⟨(R u121 (R u91 Z1274 91) 121),Z7472,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,Z2282,(R (R Z3315 u112 112) u120 120)⟩,⟨⟨(R u91 Z531 91),Z6206,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1582,Z7631,Z1582,Z1582⟩,(R u121 (R u117 Z2538 117) 121),Z3593⟩,⟨⟨(R u48 Z778 48),Z6890,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R (R Z1816 u67 67) u107 107),Z7823,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,(R Z2716 u84 84),Z3860⟩,⟨⟨(R u117 Z1064 117),(R Z7132 u28 28),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u7 Z1990 7),(R u57 Z3019 57),(R (R Z4934 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5729 u56 56) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1376 91),Z7517,(R u91 Z1376 91),(R u91 Z1376 91)⟩,Z2339,Z3380⟩,⟨⟨(R Z649 u69 69),Z6402,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R Z1630 u30 30) u64 64),Z7716,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R Z2607 u98 98),Z3642⟩,⟨⟨(R u65 Z843 65),Z6939,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u4 Z1834 4),(R u62 Z2789 62),Z3882⟩,⟨⟨Z1114,(R Z7205 u28 28),Z1114,Z1114⟩,Z2024,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z5044 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5302,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1148 7),(R Z7359 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 Z2128 121),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,⟨⟨(R u1 Z389 1),Z5837,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1481,Z7561,Z1481,Z1481⟩,(R u48 (R u43 Z2406 43) 48),Z3449⟩,⟨⟨(R Z702 u110 110),(R Z6555 u28 28),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1658,(R Z7752 u28 28),Z1658,Z1658⟩,Z2652,Z3733⟩,⟨⟨(R Z913 u84 84),Z7032,(R Z913 u84 84),(R Z913 u84 84)⟩,(R u117 Z1900 117),(R u117 Z2866 117),(R (R Z4833 u12 12) u76 76)⟩⟩,⟨⟨⟨Z247,Z5576,Z247,Z247⟩,⟨(R Z1206 u56 56),Z7442,(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R u43 Z2204 43),Z3246⟩,⟨⟨(R u26 Z459 26),Z6126,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R Z1547 u90 90),(R Z7594 u28 28),(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R u48 Z2463 48),Z3524⟩,⟨⟨(R u71 Z739 71),Z6650,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1734,Z7787,Z1734,Z1734⟩,Z2674,Z3786⟩,⟨⟨(R u20 (R u4 Z986 4) 20),Z7082,(R u20 (R u4 Z986 4) 20),(R u20 (R u4 Z986 4) 20)⟩,Z1960,(R u121 Z2952 121),(R (R (R (R Z4891 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z5669 u56 56) u120 120),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u121 Z1280 121),Z7490,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2292 u76 76) u107 107),Z3321⟩,⟨⟨(R Z620 u5 5),Z6294,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1589,Z7678,Z1589,Z1589⟩,(R u121 Z2547 121),Z3609⟩,⟨⟨(R Z805 u76 76),Z6894,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1820,Z7828,Z1820,Z1820⟩,(R u117 Z2749 117),Z3864⟩,⟨⟨Z1077,Z7158,Z1077,Z1077⟩,(R u7 Z1996 7),(R u57 (R u43 Z3030 43) 57),Z4985⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z5744 u56 56) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 Z1381 91),(R (R Z7523 u28 28) u98 98),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R (R Z2346 u110 110) u125 125),Z3386⟩,⟨⟨Z653,(R Z6418 u98 98),Z653,Z653⟩,⟨Z1637,Z7727,Z1637,Z1637⟩,Z2613,Z3651⟩,⟨⟨(R u65 Z851 65),Z6952,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1849,(R u126 (R u117 Z2806 117) 126),(R (R Z4734 u12 12) u76 76)⟩,⟨⟨Z1121,(R Z7238 u28 28),Z1121,Z1121⟩,Z2057,Z3106,(R (R Z5232 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z5511,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u71 Z1163 71),Z7390,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2157 u58 58),(R u126 Z3204 126)⟩,⟨⟨(R u65 Z418 65),(R (R Z5866 u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1490,Z7573,Z1490,Z1490⟩,(R u43 Z2413 43),Z3471⟩,⟨⟨(R u7 Z707 7),Z6574,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1672 1),(R Z7756 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2658,Z3756⟩,⟨⟨Z917,Z7061,Z917,Z917⟩,(R Z1919 u69 69),(R u57 Z2938 57),(R (R Z4843 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z5595 u56 56) u120 120),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z7448 u28 28),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R u43 Z2244 43),Z3257⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z6150,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1562,(R Z7608 u98 98),Z1562,Z1562⟩,(R (R u48 Z2475 48) u64 64),Z3563⟩,⟨⟨(R u71 Z746 71),Z6694,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1788 u3 3),(R Z7801 u98 98),(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R u20 Z2681 20),Z3823⟩,⟨⟨(R Z1044 u5 5),(R Z7097 u28 28),(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R Z1974 u110 110),(R u121 Z2957 121),(R (R (R (R Z4901 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5696,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z7497,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,Z2316,Z3351⟩,⟨⟨Z628,Z6359,Z628,Z628⟩,⟨Z1595,(R Z7691 u28 28),Z1595,Z1595⟩,Z2560,Z3614⟩,⟨⟨(R (R Z809 u76 76) u112 112),Z6898,(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨(R u4 Z1825 4),Z7846,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2761 117),Z3874⟩,⟨⟨(R Z1098 u30 30),Z7167,(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R u71 Z2012 71),(R u121 (R u91 Z3048 91) 121),Z5010⟩⟩,⟨⟨⟨(R u7 (R u4 Z340 4) 7),Z5763,(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u91 Z1389 91),(R Z7528 u28 28),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u62 Z2358 62),Z3413⟩,⟨⟨(R Z675 u30 30),(R Z6494 u28 28),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1642,(R Z7736 u28 28),Z1642,Z1642⟩,Z2632,Z3668⟩,⟨⟨Z859,Z6966,Z859,Z859⟩,(R Z1865 u98 98),(R u126 Z2818 126),(R (R Z4750 u12 12) u76 76)⟩,⟨⟨Z1126,(R Z7254 u28 28),Z1126,Z1126⟩,(R Z2079 u120 120),Z3116,Z5241⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5266,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1135 7),Z7300,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u57 (R u43 Z2086 43) 57),Z3121⟩,⟨⟨(R u71 Z362 71),Z5777,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 Z1427 91),(R Z7543 u98 98),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u62 Z2367 62),Z3425⟩,⟨⟨Z684,Z6518,Z684,Z684⟩,⟨Z1651,(R (R Z7743 u28 28) u98 98),Z1651,Z1651⟩,Z2644,Z3694⟩,⟨⟨(R u26 (R u20 Z878 20) 26),Z6988,(R u26 (R u20 Z878 20) 26),(R u26 (R u20 Z878 20) 26)⟩,Z1871,(R (R Z2849 u53 53) u56 56),(R (R (R (R Z4781 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5545,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1172 71),Z7408,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2183 u98 98) u110 110),Z3231⟩,⟨⟨(R u65 Z428 65),Z6058,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1499 u125 125),Z7586,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R (R Z2449 u107 107) u112 112),Z3503⟩,⟨⟨(R u7 Z719 7),(R Z6614 u98 98),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),(R Z7763 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2663,Z3763⟩,⟨⟨(R u91 Z961 91),(R Z7072 u28 28),(R u91 Z961 91),(R u91 Z961 91)⟩,Z1930,(R u57 Z2944 57),(R (R Z4858 u12 12) u76 76)⟩⟩,⟨⟨⟨Z290,(R (R Z5640 u56 56) u120 120),Z290,Z290⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z7465 u98 98),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,(R u48 Z2253 48),(R u126 Z3291 126)⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z6166,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1579 u27 27),Z7625,(R Z1579 u27 27),(R Z1579 u27 27)⟩,(R u57 Z2522 57),Z3570⟩,⟨⟨Z772,Z6887,Z772,Z772⟩,⟨(R (R Z1813 u67 67) u107 107),(R Z7810 u98 98),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,Z2706,Z3854⟩,⟨⟨Z1054,Z7123,Z1054,Z1054⟩,(R u7 Z1984 7),(R u126 (R u121 Z2992 121) 126),Z4927⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5714 u56 56) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 Z1373 91),Z7510,(R u91 Z1373 91),(R u91 Z1373 91)⟩,Z2332,Z3372⟩,⟨⟨Z644,Z6390,Z644,Z644⟩,⟨Z1614,(R Z7705 u98 98),Z1614,Z1614⟩,(R Z2584 u58 58),Z3633⟩,⟨⟨(R u1 Z823 1),Z6927,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u4 Z1831 4),(R (R u117 Z2770 117) u125 125),Z3879⟩,⟨⟨Z1106,Z7193,Z1106,Z1106⟩,(R u71 Z2021 71),(R (R Z3092 u58 58) u64 64),Z5030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5275,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1143 7),(R Z7322 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u121 Z2117 121),(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u71 Z369 71),(R (R Z5787 u56 56) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1469 u30 30),Z7557,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u48 Z2403 48),Z3443⟩,⟨⟨Z695,(R Z6542 u28 28),Z695,Z695⟩,⟨Z1655,(R Z7749 u28 28),Z1655,Z1655⟩,Z2648,Z3710⟩,⟨⟨Z909,(R Z6996 u28 28),Z909,Z909⟩,(R (R Z1895 u5 5) u53 53),(R u117 Z2863 117),(R (R (R (R Z4823 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5550,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1182,Z7418,Z1182,Z1182⟩,(R u43 Z2194 43),(R Z3235 u64 64)⟩,⟨⟨Z440,Z6102,Z440,Z440⟩,⟨(R u126 Z1541 126),(R Z7591 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R Z2453 u107 107),Z3519⟩,⟨⟨(R u7 Z725 7),Z6638,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1724,(R Z7767 u28 28),Z1724,Z1724⟩,Z2668,Z3780⟩,⟨⟨(R u20 (R u4 Z980 4) 20),Z7077,(R u20 (R u4 Z980 4) 20),(R u20 (R u4 Z980 4) 20)⟩,Z1937,(R (R u57 Z2948 57) u58 58),(R (R Z4867 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z5660 u56 56) u120 120),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z7480,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R (R Z2289 u107 107) u112 112),Z3317⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z6214,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1583,Z7636,Z1583,Z1583⟩,(R u121 Z2541 121),Z3596⟩,⟨⟨(R Z779 u12 12),(R Z6891 u28 28),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1817 u67 67) u107 107),Z7824,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,(R (R Z2717 u84 84) u120 120),Z3861⟩,⟨⟨(R u117 Z1067 117),Z7141,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u7 Z1992 7),(R u57 Z3020 57),Z4973⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z5730,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u91 Z1377 91),Z7518,(R u91 Z1377 91),(R u91 Z1377 91)⟩,(R (R Z2342 u110 110) u125 125),Z3382⟩,⟨⟨(R Z650 u69 69),Z6406,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7723,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2608,Z3644⟩,⟨⟨(R u65 Z845 65),Z6941,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u4 Z1836 4),(R u62 Z2790 62),Z3883⟩,⟨⟨Z1115,Z7216,Z1115,Z1115⟩,Z2030,Z3102,Z5046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5304 u56 56) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1149 7),(R Z7372 u98 98),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2131 u107 107),(R u126 Z3200 126)⟩,⟨⟨(R u1 Z392 1),(R (R Z5854 u56 56) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1484,Z7562,Z1484,Z1484⟩,(R u48 (R u43 Z2407 43) 48),Z3452⟩,⟨⟨(R Z703 u110 110),(R Z6562 u28 28),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1659,(R Z7753 u28 28),Z1659,Z1659⟩,Z2655,Z3735⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z7038,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u117 Z1903 117),Z2868,(R (R (R (R Z4835 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨Z267,(R (R Z5578 u56 56) u120 120),Z267,Z267⟩,⟨Z1210,(R (R Z7445 u28 28) u98 98),Z1210,Z1210⟩,(R u43 Z2207 43),Z3247⟩,⟨⟨(R Z462 u12 12),(R Z6130 u28 28),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1553,(R Z7595 u28 28),Z1553,Z1553⟩,(R u48 Z2467 48),Z3528⟩,⟨⟨(R u71 Z740 71),Z6682,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1735,Z7792,Z1735,Z1735⟩,(R u20 Z2675 20),Z3789⟩,⟨⟨(R u20 (R u4 Z989 4) 20),Z7084,(R u20 (R u4 Z989 4) 20),(R u20 (R u4 Z989 4) 20)⟩,Z1966,(R u121 Z2953 121),(R (R Z4892 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5686,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z7491 u28 28),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,(R (R (R Z2293 u76 76) u107 107) u112 112),Z3326⟩,⟨⟨(R Z621 u5 5),Z6342,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u91 Z1590 91),Z7683,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u121 Z2548 121),Z3610⟩,⟨⟨(R (R Z806 u76 76) u112 112),Z6895,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R u4 Z1822 4),Z7835,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2755 117),Z3866⟩,⟨⟨Z1079,Z7163,Z1079,Z1079⟩,(R u7 Z1997 7),(R u57 (R u43 Z3032 43) 57),Z5002⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z5750 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 Z1384 91),(R Z7524 u28 28),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u62 (R u48 Z2351 48) 62),Z3388⟩,⟨⟨Z654,Z6430,Z654,Z654⟩,⟨Z1638,Z7728,Z1638,Z1638⟩,Z2619,Z3661⟩,⟨⟨(R u65 Z853 65),Z6957,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1850,(R u126 (R u117 Z2807 117) 126),(R (R Z4745 u12 12) u76 76)⟩,⟨⟨Z1123,Z7244,Z1123,Z1123⟩,Z2069,Z3107,Z5235⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z5515,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u71 Z1165 71),Z7393,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R Z2159 u58 58),(R u126 Z3206 126)⟩,⟨⟨(R u65 Z421 65),(R (R Z5867 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1495 u125 125),(R Z7578 u28 28),(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u43 Z2414 43),Z3472⟩,⟨⟨(R u7 Z710 7),Z6582,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1698 65),(R Z7758 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2659,Z3758⟩,⟨⟨(R u20 Z924 20),Z7063,(R u20 Z924 20),(R u20 Z924 20)⟩,Z1924,(R u57 Z2939 57),(R (R (R (R Z4846 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨Z285,(R (R Z5605 u56 56) u120 120),Z285,Z285⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z7449 u28 28),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R u43 Z2245 43),(R Z3258 u125 125)⟩,⟨⟨(R Z488 u76 76),Z6154,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1563,Z7616,Z1563,Z1563⟩,(R (R u48 Z2477 48) u64 64),Z3564⟩,⟨⟨(R u71 Z748 71),Z6710,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1792,(R Z7803 u98 98),Z1792,Z1792⟩,(R u20 Z2682 20),Z3824⟩,⟨⟨(R (R Z1046 u5 5) u53 53),Z7102,(R (R Z1046 u5 5) u53 53),(R (R Z1046 u5 5) u53 53)⟩,(R (R Z1975 u98 98) u110 110),(R u121 Z2961 121),(R (R (R (R Z4902 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z5699 u56 56) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u91 Z1368 91),Z7498,(R u91 Z1368 91),(R u91 Z1368 91)⟩,Z2318,Z3352⟩,⟨⟨Z631,(R Z6362 u28 28),Z631,Z631⟩,⟨(R u91 Z1597 91),(R Z7692 u28 28),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2576,Z3615⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z6899,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u4 Z1827 4),Z7849,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2764 117),Z3875⟩,⟨⟨(R Z1101 u30 30),Z7168,(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R u71 Z2013 71),(R u121 Z3055 121),Z5013⟩⟩,⟨⟨⟨(R u7 (R u4 Z341 4) 7),(R (R Z5765 u56 56) u120 120),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u91 Z1390 91),(R Z7529 u28 28),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u62 (R u48 Z2360 48) 62),Z3415⟩,⟨⟨(R Z676 u30 30),Z6498,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1643,(R Z7737 u28 28),Z1643,Z1643⟩,Z2634,Z3670⟩,⟨⟨Z864,Z6969,Z864,Z864⟩,(R (R Z1866 u68 68) u98 98),Z2825,(R (R Z4771 u12 12) u76 76)⟩,⟨⟨Z1127,(R Z7256 u28 28),Z1127,Z1127⟩,(R (R Z2080 u112 112) u120 120),Z3117,(R (R Z5244 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z5269,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1137 7),Z7302,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u57 Z2089 57),Z3123⟩,⟨⟨(R u71 Z363 71),Z5778,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z7544 u98 98),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R u62 Z2368 62),Z3427⟩,⟨⟨Z686,Z6526,Z686,Z686⟩,⟨Z1652,(R (R Z7744 u28 28) u98 98),Z1652,Z1652⟩,Z2645,Z3696⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z6990,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,Z1873,(R Z2850 u56 56),(R (R Z4782 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5546,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1174 71),Z7409,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2186 u98 98),(R Z3232 u64 64)⟩,⟨⟨(R u65 Z430 65),Z6074,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1530 126),(R Z7588 u28 28),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R (R Z2450 u107 107) u112 112),Z3505⟩,⟨⟨(R u7 Z720 7),(R Z6622 u98 98),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1706 u98 98),(R Z7764 u28 28),(R Z1706 u98 98),(R Z1706 u98 98)⟩,Z2664,Z3774⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z7073,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,Z1931,(R u57 Z2945 57),(R (R Z4862 u12 12) u76 76)⟩⟩,⟨⟨⟨Z291,(R (R Z5644 u56 56) u120 120),Z291,Z291⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z7466 u98 98),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,(R u48 Z2254 48),(R u126 Z3294 126)⟩,⟨⟨Z493,Z6190,Z493,Z493⟩,⟨(R u91 Z1580 91),Z7628,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R Z2530 u53 53),Z3589⟩,⟨⟨(R u48 Z773 48),Z6888,(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R Z1814 u67 67),(R Z7813 u98 98),(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R (R Z2714 u84 84) u120 120),Z3858⟩,⟨⟨(R u117 Z1056 117),Z7124,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u7 Z1986 7),(R u126 (R u121 Z2996 121) 126),Z4929⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5715,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 Z1374 91),(R Z7512 u28 28),(R u91 Z1374 91),(R u91 Z1374 91)⟩,Z2334,Z3373⟩,⟨⟨(R Z646 u69 69),Z6394,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7708 u98 98),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R Z2585 u58 58),Z3635⟩,⟨⟨(R u1 Z825 1),Z6928,(R u1 Z825 1),(R u1 Z825 1)⟩,Z1832,(R (R u117 Z2771 117) u125 125),Z3880⟩,⟨⟨Z1108,Z7202,Z1108,Z1108⟩,(R u71 Z2022 71),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z5033 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5300 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1145 7),(R (R Z7354 u28 28) u98 98),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u121 Z2119 121),(R u62 Z3181 62)⟩,⟨⟨(R u71 Z370 71),Z5827,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1470 u30 30),Z7558,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u48 Z2404 48),Z3445⟩,⟨⟨(R Z700 u110 110),(R Z6550 u28 28),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1656,(R Z7750 u28 28),Z1656,Z1656⟩,Z2649,Z3713⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6998 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R (R Z1897 u5 5) u53 53),(R u117 Z2864 117),(R (R Z4827 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R (R Z5563 u56 56) u120 120),(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨Z1184,Z7421,Z1184,Z1184⟩,(R u43 Z2196 43),Z3242⟩,⟨⟨(R u26 Z450 26),Z6110,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u126 Z1542 126),(R Z7592 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u48 Z2459 48),Z3521⟩,⟨⟨(R u71 Z733 71),Z6642,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1726,Z7777,Z1726,Z1726⟩,Z2669,Z3782⟩,⟨⟨(R u20 (R u4 Z982 4) 20),Z7078,(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,Z1953,(R u121 Z2949 121),(R (R (R (R Z4880 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5662,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z7484,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R (R (R Z2290 u76 76) u107 107) u112 112),Z3318⟩,⟨⟨Z599,Z6218,Z599,Z599⟩,⟨(R u91 Z1586 91),Z7641,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u121 Z2542 121),Z3606⟩,⟨⟨Z787,Z6892,Z787,Z787⟩,⟨Z1818,Z7825,Z1818,Z1818⟩,(R (R Z2718 u84 84) u120 120),Z3862⟩,⟨⟨(R Z1070 u69 69),(R Z7147 u98 98),(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u7 Z1993 7),(R u57 (R u43 Z3021 43) 57),(R (R Z4976 u56 56) u120 120)⟩⟩,⟨⟨⟨Z334,(R (R Z5740 u56 56) u120 120),Z334,Z334⟩,⟨(R u91 Z1378 91),Z7519,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R (R Z2344 u110 110) u125 125),Z3384⟩,⟨⟨(R Z651 u69 69),(R Z6410 u28 28),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1633,Z7724,Z1633,Z1633⟩,(R Z2610 u98 98),Z3645⟩,⟨⟨(R u65 Z847 65),Z6942,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u4 Z1837 4),(R u62 Z2792 62),Z3885⟩,⟨⟨Z1118,(R Z7217 u28 28),Z1118,Z1118⟩,(R u48 Z2041 48),Z3104,(R (R Z5054 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5310 u56 56) u120 120),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u71 Z1158 71),(R Z7375 u98 98),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2136,(R u126 Z3201 126)⟩,⟨⟨(R u1 Z398 1),(R (R Z5860 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1485,Z7564,Z1485,Z1485⟩,(R u48 (R u43 Z2408 43) 48),Z3458⟩,⟨⟨(R Z704 u110 110),(R Z6566 u28 28),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u1 Z1663 1),(R Z7754 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2656,Z3737⟩,⟨⟨(R Z915 u90 90),Z7053,(R Z915 u90 90),(R Z915 u90 90)⟩,(R u117 Z1905 117),Z2869,(R (R Z4837 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z5584 u56 56) u120 120),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1222,(R Z7446 u28 28),Z1222,Z1222⟩,Z2242,Z3254⟩,⟨⟨Z473,Z6134,Z473,Z473⟩,⟨Z1555,(R Z7596 u28 28),Z1555,Z1555⟩,(R u48 Z2469 48),Z3531⟩,⟨⟨(R u71 Z742 71),Z6686,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1738,(R Z7798 u98 98),Z1738,Z1738⟩,(R u20 Z2676 20),Z3821⟩,⟨⟨(R (R u20 Z992 20) u28 28),Z7090,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,(R (R Z1971 u98 98) u110 110),(R u121 Z2955 121),(R (R Z4893 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5693,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z7494,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,Z2295,Z3327⟩,⟨⟨(R Z623 u5 5),Z6350,(R Z623 u5 5),(R Z623 u5 5)⟩,⟨(R u91 Z1591 91),(R (R Z7689 u28 28) u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u121 (R u117 Z2550 117) 121),Z3611⟩,⟨⟨(R (R Z807 u76 76) u112 112),Z6896,(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1823,Z7843,Z1823,Z1823⟩,(R u117 Z2757 117),Z3868⟩,⟨⟨Z1082,Z7164,Z1082,Z1082⟩,(R u71 Z2007 71),(R u121 Z3045 121),Z5006⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z5751 u56 56) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1387 91),(R Z7526 u28 28),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u62 Z2354 62),Z3390⟩,⟨⟨Z657,Z6442,Z657,Z657⟩,⟨Z1639,Z7730,Z1639,Z1639⟩,Z2620,Z3663⟩,⟨⟨(R u65 Z854 65),Z6960,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1852,(R u126 Z2815 126),(R (R Z4746 u12 12) u76 76)⟩,⟨⟨Z1124,Z7246,Z1124,Z1124⟩,(R (R Z2077 u112 112) u120 120),Z3114,Z5236⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5518 u56 56) u120 120),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u71 Z1167 71),Z7398,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2161 u58 58),(R u126 Z3208 126)⟩,⟨⟨(R u65 Z422 65),(R (R Z5872 u56 56) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1496 u125 125),Z7581,(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2441,Z3498⟩,⟨⟨(R u7 Z713 7),Z6594,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1700 65),(R Z7759 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2660,Z3759⟩,⟨⟨(R (R Z943 u3 3) u27 27),Z7064,(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,Z1925,(R u57 Z2940 57),(R (R Z4847 u12 12) u76 76)⟩⟩,⟨⟨⟨Z287,Z5609,Z287,Z287⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z7450 u28 28),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R u48 (R u43 Z2247 43) 48),(R Z3259 u125 125)⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z6155,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1574 u27 27),Z7618,(R Z1574 u27 27),(R Z1574 u27 27)⟩,(R (R u48 Z2480 48) u64 64),Z3566⟩,⟨⟨(R u71 Z749 71),Z6884,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1794,(R Z7806 u98 98),Z1794,Z1794⟩,Z2694,Z3830⟩,⟨⟨(R (R Z1049 u5 5) u53 53),Z7103,(R (R Z1049 u5 5) u53 53),(R (R Z1049 u5 5) u53 53)⟩,(R (R Z1976 u98 98) u110 110),(R u121 Z2962 121),(R (R Z4903 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z5705 u56 56) u120 120),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u91 Z1369 91),Z7499,(R u91 Z1369 91),(R u91 Z1369 91)⟩,Z2319,Z3353⟩,⟨⟨Z632,Z6366,Z632,Z632⟩,⟨(R u91 Z1598 91),(R Z7693 u28 28),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2579,Z3616⟩,⟨⟨Z811,Z6900,Z811,Z811⟩,(R u4 Z1828 4),(R (R u117 Z2766 117) u125 125),Z3876⟩,⟨⟨(R Z1102 u30 30),Z7169,(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R u71 Z2016 71),(R u121 (R u91 Z3057 91) 121),Z5015⟩⟩,⟨⟨⟨(R u7 Z342 7),Z5766,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 Z1391 91),(R Z7530 u28 28),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u62 (R u48 Z2362 48) 62),Z3417⟩,⟨⟨Z679,(R Z6502 u98 98),Z679,Z679⟩,⟨Z1646,(R Z7738 u28 28),Z1646,Z1646⟩,Z2640,Z3689⟩,⟨⟨(R u26 (R u20 Z866 20) 26),Z6975,(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,(R (R Z1867 u68 68) u98 98),Z2842,(R (R Z4772 u12 12) u76 76)⟩,⟨⟨Z1128,Z7288,Z1128,Z1128⟩,(R (R Z2081 u112 112) u120 120),Z3118,Z5258⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5271,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u7 Z1139 7),Z7303,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u57 (R u43 Z2095 43) 57),(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u71 Z364 71),(R (R Z5780 u56 56) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1447,Z7550,Z1447,Z1447⟩,Z2401,Z3428⟩,⟨⟨Z689,Z6530,Z689,Z689⟩,⟨Z1653,(R (R Z7745 u28 28) u98 98),Z1653,Z1653⟩,Z2646,Z3707⟩,⟨⟨(R u26 Z882 26),(R (R Z6993 u28 28) u98 98),(R u26 Z882 26),(R u26 Z882 26)⟩,(R Z1893 u5 5),(R Z2851 u53 53),(R (R Z4783 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5548 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1175 71),Z7412,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2187 u98 98) u110 110),(R Z3233 u64 64)⟩,⟨⟨(R u65 Z431 65),Z6094,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1535 126),(R (R Z7589 u28 28) u98 98),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R Z2451 u112 112),Z3512⟩,⟨⟨(R u7 Z722 7),(R Z6626 u98 98),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1717,(R Z7765 u28 28),Z1717,Z1717⟩,Z2665,Z3776⟩,⟨⟨(R u20 (R u4 Z973 4) 20),(R Z7074 u98 98),(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,Z1935,(R u57 Z2946 57),(R (R (R (R Z4865 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨Z292,(R (R Z5650 u56 56) u120 120),Z292,Z292⟩,⟨(R u57 (R u26 Z1245 26) 57),Z7470,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,(R u48 Z2259 48),(R u126 Z3303 126)⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u27 27),(R Z6202 u98 98),(R (R (R Z514 u3 3) u12 12) u27 27),(R (R (R Z514 u3 3) u12 12) u27 27)⟩,⟨Z1581,Z7630,Z1581,Z1581⟩,(R u121 Z2535 121),Z3591⟩,⟨⟨(R u48 Z774 48),Z6889,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z7815 u98 98),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R (R Z2715 u84 84) u120 120),Z3859⟩,⟨⟨(R u117 Z1058 117),Z7126,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u7 Z1987 7),(R u126 (R u121 Z2997 121) 126),Z4931⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5726,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1375 91),Z7515,(R u91 Z1375 91),(R u91 Z1375 91)⟩,Z2336,Z3375⟩,⟨⟨(R Z647 u69 69),Z6398,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7714,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2590,Z3641⟩,⟨⟨(R u65 Z840 65),(R Z6938 u98 98),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u4 Z1833 4),Z2772,Z3881⟩,⟨⟨Z1113,Z7204,Z1113,Z1113⟩,(R u71 Z2023 71),(R (R (R Z3094 u28 28) u58 58) u64 64),Z5034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5301,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1146 7),(R Z7357 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 Z2126 121),(R u62 Z3191 62)⟩,⟨⟨Z387,(R (R Z5835 u56 56) u120 120),Z387,Z387⟩,⟨(R Z1472 u30 30),Z7559,(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u48 Z2405 48),Z3446⟩,⟨⟨(R Z701 u110 110),(R Z6554 u28 28),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1657,(R Z7751 u28 28),Z1657,Z1657⟩,Z2651,Z3715⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6999 u28 28),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z1899,(R u117 Z2865 117),(R (R Z4832 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u12 12),(R (R Z5574 u56 56) u120 120),(R (R u4 (R Z163 u3 3) 4) u12 12),(R (R u4 (R Z163 u3 3) 4) u12 12)⟩,⟨(R u20 Z1193 20),Z7440,(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R u43 Z2198 43),Z3245⟩,⟨⟨(R u26 Z457 26),Z6114,(R u26 Z457 26),(R u26 Z457 26)⟩,⟨(R u126 Z1546 126),(R Z7593 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u48 Z2461 48),Z3522⟩,⟨⟨(R u71 Z736 71),Z6646,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1729,Z7778,Z1729,Z1729⟩,(R u20 Z2670 20),Z3783⟩,⟨⟨(R u20 Z983 20),Z7080,(R u20 Z983 20),(R u20 Z983 20)⟩,Z1954,(R u121 Z2951 121),(R (R Z4882 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5666,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u121 Z1279 121),Z7486,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R (R Z2291 u76 76) u107 107) u112 112),Z3319⟩,⟨⟨Z609,Z6226,Z609,Z609⟩,⟨Z1588,(R Z7649 u28 28),Z1588,Z1588⟩,(R u121 (R u117 Z2544 117) 121),Z3608⟩,⟨⟨Z798,(R Z6893 u98 98),Z798,Z798⟩,⟨Z1819,Z7827,Z1819,Z1819⟩,(R u117 Z2748 117),Z3863⟩,⟨⟨Z1076,Z7154,Z1076,Z1076⟩,(R u7 Z1995 7),(R u57 Z3029 57),Z4978⟩⟩,⟨⟨⟨(R u7 (R u4 Z335 4) 7),Z5742,(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u91 Z1379 91),Z7520,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R (R Z2345 u110 110) u125 125),Z3385⟩,⟨⟨Z652,(R Z6411 u28 28),Z652,Z652⟩,⟨Z1635,Z7725,Z1635,Z1635⟩,(R Z2611 u98 98),Z3649⟩,⟨⟨(R u65 Z849 65),Z6948,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u4 Z1838 4),(R u126 (R u117 Z2803 117) 126),Z3886⟩,⟨⟨Z1119,Z7225,Z1119,Z1119⟩,(R Z2053 u56 56),Z3105,(R (R Z5055 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5311 u56 56) u120 120),Z35,Z35⟩,⟨(R u71 Z1161 71),Z7388,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2151,(R u126 Z3203 126)⟩,⟨⟨(R u65 Z415 65),(R (R Z5861 u56 56) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1487,(R Z7568 u28 28),Z1487,Z1487⟩,(R u48 Z2411 48),Z3469⟩,⟨⟨Z705,(R Z6570 u98 98),Z705,Z705⟩,⟨(R u1 Z1666 1),(R Z7755 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2657,Z3739⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z7060 u98 98),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u117 Z1914 117),(R Z2876 u120 120),(R (R Z4839 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z5585 u56 56) u120 120),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R Z1229 u84 84),(R Z7447 u28 28),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u48 (R u43 Z2243 43) 48),Z3255⟩,⟨⟨Z484,Z6146,Z484,Z484⟩,⟨Z1557,(R Z7607 u98 98),Z1557,Z1557⟩,(R u48 Z2472 48),Z3550⟩,⟨⟨(R u71 Z745 71),Z6690,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u43 Z1773 43),(R Z7799 u98 98),(R u43 Z1773 43),(R u43 Z1773 43)⟩,Z2680,Z3822⟩,⟨⟨Z1023,Z7096,Z1023,Z1023⟩,(R (R Z1972 u98 98) u110 110),(R u121 Z2956 121),(R (R (R (R Z4895 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5695 u56 56) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z7496,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,Z2310,Z3333⟩,⟨⟨(R Z625 u5 5),Z6358,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R u91 Z1592 91),(R Z7690 u28 28),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u121 (R u117 Z2551 117) 121),Z3613⟩,⟨⟨(R Z808 u112 112),Z6897,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1824,Z7844,Z1824,Z1824⟩,(R u117 Z2758 117),Z3873⟩,⟨⟨Z1088,Z7165,Z1088,Z1088⟩,(R u71 Z2010 71),(R u121 Z3046 121),(R (R Z5009 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u4 Z339 4) 7),Z5762,(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u91 Z1388 91),(R Z7527 u28 28),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u62 Z2356 62),Z3412⟩,⟨⟨Z663,Z6450,Z663,Z663⟩,⟨Z1640,Z7731,Z1640,Z1640⟩,Z2623,Z3665⟩,⟨⟨(R u65 Z856 65),(R Z6961 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1861,(R u126 Z2816 126),(R (R (R (R Z4748 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨Z1125,(R Z7252 u28 28),Z1125,Z1125⟩,(R Z2078 u112 112),Z3115,Z5237⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5536,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u71 Z1169 71),(R Z7401 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2162 u58 58),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩,⟨⟨(R u65 Z424 65),Z6030,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1497 u125 125),Z7583,(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2443,Z3500⟩,⟨⟨(R u7 Z714 7),(R Z6602 u98 98),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1701 65),(R Z7760 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2661,Z3760⟩,⟨⟨(R u91 Z954 91),Z7070,(R u91 Z954 91),(R u91 Z954 91)⟩,Z1927,(R u57 Z2941 57),(R (R Z4853 u12 12) u76 76)⟩⟩,⟨⟨⟨Z288,(R (R Z5614 u56 56) u120 120),Z288,Z288⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z7451 u28 28),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R u48 (R u43 Z2248 43) 48),(R Z3260 u125 125)⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z6158,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1577,Z7623,Z1577,Z1577⟩,Z2507,Z3568⟩,⟨⟨(R u71 Z751 71),Z6885,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1797,(R Z7808 u98 98),Z1797,Z1797⟩,Z2695,Z3835⟩,⟨⟨Z1051,Z7105,Z1051,Z1051⟩,Z1977,(R u121 Z2963 121),Z4925⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5706 u56 56) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u91 Z1370 91),Z7505,(R u91 Z1370 91),(R u91 Z1370 91)⟩,Z2320,Z3355⟩,⟨⟨Z635,(R Z6370 u98 98),Z635,Z635⟩,⟨Z1603,(R Z7694 u28 28),Z1603,Z1603⟩,(R Z2581 u58 58),Z3619⟩,⟨⟨(R u1 Z814 1),(R Z6924 u98 98),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1829,(R (R u117 Z2767 117) u125 125),Z3877⟩,⟨⟨Z1103,Z7173,Z1103,Z1103⟩,(R u71 Z2018 71),(R u121 (R u91 Z3059 91) 121),(R (R Z5018 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z5774,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u91 Z1392 91),Z7534,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u62 (R u48 Z2364 48) 62),Z3420⟩,⟨⟨Z680,Z6506,Z680,Z680⟩,⟨Z1649,(R (R Z7741 u28 28) u98 98),Z1649,Z1649⟩,Z2642,Z3690⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z6980,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,(R (R Z1868 u68 68) u98 98),Z2843,(R (R Z4774 u12 12) u76 76)⟩,⟨⟨Z1129,Z7298,Z1129,Z1129⟩,(R (R Z2082 u112 112) u120 120),Z3119,Z5260⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26135 ok26135)
