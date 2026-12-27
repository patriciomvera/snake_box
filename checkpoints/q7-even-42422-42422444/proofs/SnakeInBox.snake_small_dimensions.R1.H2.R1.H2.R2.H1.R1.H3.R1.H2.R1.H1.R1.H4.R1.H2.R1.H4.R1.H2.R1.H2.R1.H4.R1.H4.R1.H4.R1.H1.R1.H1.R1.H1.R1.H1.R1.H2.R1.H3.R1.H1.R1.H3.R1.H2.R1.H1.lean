import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s36088 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9328558104) (lf 7969885249331675054128) (lf 90117)) (node (lf 3422871587) (lf 136347495497752) (lf 3422871587) (lf 3422871587)) (node (lf 42336231399437) (lf 100060390490166) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007715) (lf 738672811387944982) (lf 1007715) (lf 1007715))) (node (node (lf 1663115) (lf 112159514787892) (lf 1663115) (lf 1663115)) (node (lf 103365905563788) (lf 8264979100320919928860) (lf 103365905563788) (lf 103365905563788)) (node (lf 14564237461) (lf 1035930175722405946) (lf 14564237461) (lf 14564237461)) (node (lf 17249018081) (lf 114361558433872) (lf 17249018081) (lf 17249018081))) (node (node (lf 10403111059) (lf 125353654517832) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841239) (lf 1035927976698888232) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025195679) (lf 8456421448) (lf 123710025195679) (lf 123710025195679)) (node (lf 3391797) (lf 828750301761896460) (lf 3391797) (lf 3391797))) (node (node (lf 10478164982626875818004) (lf 85766739034136) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 6644359235) (lf 102258876825652) (lf 6644359235) (lf 6644359235)) (node (lf 61029808136231) (lf 1117019159881777254) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473761) (lf 7674755344256643710998) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1204359) (lf 9060728856) (lf 972886383511928902) (lf 1204359)) (node (lf 29139809902597) (lf 1117012562409111576) (lf 29139809902597) (lf 29139809902597)) (node (lf 114362968260748) (lf 918834385313693750) (lf 114362968260748) (lf 114362968260748)) (node (lf 2023543) (lf 891797397742075930) (lf 2023543) (lf 2023543))) (node (node (lf 90119) (lf 100064618414134) (lf 90119) (lf 90119)) (node (lf 12819243183) (lf 981870486714122268) (lf 12819243183) (lf 12819243183)) (node (lf 66526963769431) (lf 1116994970625966138) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326221) (lf 999906878543347780) (lf 3326221) (lf 3326221))) (node (node (lf 30238650343447) (lf 1035940073810214988) (lf 30238650343447) (lf 30238650343447)) (node (lf 11585104751532957909034) (lf 125351036977192) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12986944728738600517664) (lf 981896874993303628) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3309887) (lf 8191210129628363997196) (lf 3309887) (lf 3309887))) (node (node (lf 846764701413179532) (lf 123151745089560) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 13758931139) (lf 126450682822708) (lf 13758931139) (lf 13758931139)) (node (lf 9076870068535266394310) (lf 936830094205911060) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3441009) (lf 8781505947684724785178) (lf 3441009) (lf 3441009)))) (node (node (node (lf 9463472261) (lf 1008892087498440732) (lf 7674737355146901635140) (lf 9463472261)) (node (lf 127005875364007) (lf 85767678656540) (lf 127005875364007) (lf 127005875364007)) (node (lf 14966972619) (lf 981884782781349942) (lf 14966972619) (lf 14966972619)) (node (lf 1693419988264583256) (lf 1071944681372106784) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1695903) (lf 1008908580441292858) (lf 1695903) (lf 1695903)) (node (lf 11215908654132681310224) (lf 85770363387932) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 104576584825608357357961290) (lf 123151745466432) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3490073) (lf 130857454076014) (lf 3490073) (lf 3490073))) (node (node (lf 48930482233365) (lf 9329164374) (lf 48930482233365) (lf 48930482233365)) (node (lf 1564735) (lf 1117004865827602472) (lf 1564735) (lf 1564735)) (node (lf 1153045214564909216) (lf 1026932873683042380) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3162443) (lf 7969687075554907602964) (lf 3162443) (lf 3162443))) (node (node (lf 10671579287) (lf 8456142872) (lf 10671579287) (lf 10671579287)) (node (lf 98531217821735768159698950) (lf 1117004865827602484) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15235375275) (lf 936857582399258694) (lf 15235375275) (lf 15235375275)) (node (lf 3539321) (lf 8191237162221244547104) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1368199) (lf 123154362794024) (lf 1368199) (lf 1368199)) (node (lf 1400995) (lf 1035913683047710748) (lf 1400995) (lf 1400995)) (node (lf 1008921229322190992) (lf 102263037624378) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1121531562716496056) (lf 972868788104658982) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 11879456905) (lf 125351036977163) (lf 11879456905) (lf 11879456905)) (node (lf 11363716796102272647188) (lf 4295393320) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6510321693) (lf 125352782102592) (lf 6510321693) (lf 6510321693)) (node (lf 3227941) (lf 8781316788803793485836) (lf 3227941) (lf 3227941))) (node (node (lf 120409073901723) (lf 123153758814219) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911309471) (lf 1117018059967332392) (lf 105015911309471) (lf 105015911309471)) (node (lf 13134604257418382426180) (lf 8486511200076538052698) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3490135) (lf 5903651740395191353366) (lf 3490135) (lf 3490135))) (node (node (lf 53330676293657) (lf 102263037575192) (lf 53330676293657) (lf 53330676293657)) (node (lf 50032947060803) (lf 123153758814260) (lf 50032947060803) (lf 50032947060803)) (node (lf 7449976913) (lf 675621317093015572) (lf 7449976913) (lf 7449976913)) (node (lf 3539327) (lf 882806693175001126) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 155659) (lf 9328721944) (lf 1044953872617635888) (lf 155659)) (node (lf 11476967587) (lf 1026932871938015256) (lf 11476967587) (lf 11476967587)) (node (lf 100344827939109294114947140) (lf 1026920777310011446) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 679987) (lf 855766401699790870) (lf 679987) (lf 679987))) (node (node (lf 9887797105876965343236) (lf 119856096297012) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3288719403) (lf 837755301054070812) (lf 3288719403) (lf 3288719403)) (node (lf 14094467220) (lf 8412697184591615311930) (lf 14094467220) (lf 14094467220)) (node (lf 3227907) (lf 130854232850542) (lf 3227907) (lf 3227907))) (node (node (lf 14161240211) (lf 136348502523976) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 918836583665713192) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008928926708908190) (lf 1117012562409111624) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522869) (lf 8191102043237306908684) (lf 3522869) (lf 3522869))) (node (node (lf 88521223397525) (lf 1026906483658555416) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235326147) (lf 981886979388424244) (lf 15235326147) (lf 15235326147)) (node (lf 13208400242012120989734) (lf 82472499896342) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3375461) (lf 6272613645666841002010) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1335435) (lf 85765396856843) (lf 999913478834339920) (lf 1335435)) (node (lf 10773348921001831055364) (lf 1117015860944044056) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5436465223) (lf 8486421108292781178934) (lf 5436465223) (lf 5436465223)) (node (lf 8121147447) (lf 738678308946083872) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187979) (lf 1008906381149601846) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 1116978477548503068) (lf 16040452267) (lf 16040452267)) (node (lf 66526426882073) (lf 123151745351744) (lf 66526426882073) (lf 66526426882073)) (node (lf 3260687) (lf 999907978054975558) (lf 3260687) (lf 3260687))) (node (node (lf 84022336846697872777953286) (lf 112158642372619) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105016045559979) (lf 5771952168) (lf 105016045559979) (lf 105016045559979)) (node (lf 123710025179345) (lf 1117004865827684428) (lf 123710025179345) (lf 123710025179345)) (node (lf 3440961) (lf 8191246158425383026700) (lf 3440961) (lf 3440961))) (node (node (lf 4228128799) (lf 8456044568) (lf 4228128799) (lf 4228128799)) (node (lf 13758931077) (lf 5771952180) (lf 13758931077) (lf 13758931077)) (node (lf 9076870068535266164902) (lf 936831193717538838) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3539313) (lf 1044949473094664218) (lf 3539313) (lf 3539313)))) (node (node (node (lf 10000375941) (lf 1035913683047514123) (lf 7674755370644922777670) (lf 10000375941)) (node (lf 1035927981531652230) (lf 1035913683047612444) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040845519) (lf 1026920779055136822) (lf 16040845519) (lf 16040845519)) (node (lf 141303956300009) (lf 882795696045457444) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 2214731789) (lf 1116994971498381370) (lf 2214731789) (lf 2214731789)) (node (lf 3959857203) (lf 9150566931048665137180) (lf 3959857203) (lf 3959857203)) (node (lf 104576584825607806998102042) (lf 8456421440) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3375389) (lf 6051198665889813790732) (lf 3375389) (lf 3375389))) (node (node (lf 1269787) (lf 1026940571136852058) (lf 1269787) (lf 1269787)) (node (lf 69823350956091) (lf 125351037157416) (lf 69823350956091) (lf 69823350956091)) (node (lf 6778806339) (lf 1117012562409111638) (lf 6778806339) (lf 6778806339)) (node (lf 3375437) (lf 1044923084412551188) (lf 3375437) (lf 3375437))) (node (node (lf 14966579351) (lf 100061329932312) (lf 14966579351) (lf 14966579351)) (node (lf 126457663250566) (lf 125351037157428) (lf 126457663250566) (lf 126457663250566)) (node (lf 15168258218) (lf 999913474338046032) (lf 15168258218) (lf 15168258218)) (node (lf 3391869) (lf 1044949473497317408) (lf 3391869) (lf 3391869)))) (node (node (node (lf 79174032212100) (lf 136347495235595) (lf 79174032212100) (lf 79174032212100)) (node (lf 12550758563) (lf 819740898383806492) (lf 12550758563) (lf 12550758563)) (node (lf 123159329734800) (lf 1008908577555415098) (lf 123159329734800) (lf 123159329734800)) (node (lf 1007675) (lf 972870987127914538) (lf 1007675) (lf 1007675))) (node (node (lf 14027202705) (lf 136348770959424) (lf 14027202705) (lf 14027202705)) (node (lf 34638307581975) (lf 119852807651368) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701915) (lf 112155958018120) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309863) (lf 7674521151578461880332) (lf 3309863) (lf 3309863))) (node (node (lf 8043618172539944263818) (lf 1117018059967332363) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015844126878) (lf 136347898544168) (lf 105015844126878) (lf 105015844126878)) (node (lf 13134604257418382180388) (lf 9150612001129799385178) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3440987) (lf 7674539171474529533974) (lf 3440987) (lf 3440987))) (node (node (lf 87046201075363972919787536) (lf 119852807749656) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 120410416455883) (lf 1117019159478976564) (lf 120410416455883) (lf 120410416455883)) (node (lf 202317522370640) (lf 747678911131074580) (lf 202317522370640) (lf 202317522370640)) (node (lf 9060220939) (lf 972878685722574886) (lf 9060220939) (lf 9060220939))))) (node (node (node (node (lf 548899) (lf 123154362794008) (lf 127556101013566) (lf 548899)) (node (lf 12013854883) (lf 123151745466392) (lf 12013854883) (lf 12013854883)) (node (lf 100344827939107644646129676) (lf 918834384642572342) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2023603) (lf 936831194992607254) (lf 2023603) (lf 2023603))) (node (node (lf 112710479126669) (lf 126450682724363) (lf 112710479126669) (lf 112710479126669)) (node (lf 3154468903) (lf 981870486714056732) (lf 3154468903) (lf 3154468903)) (node (lf 48934106488855) (lf 8486511182484352008250) (lf 48934106488855) (lf 48934106488855)) (node (lf 3482023) (lf 972881982244192318) (lf 3482023) (lf 3482023))) (node (node (lf 29139004465171) (lf 9329164360) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653868811560468630) (lf 1026922976333217832) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690051153) (lf 1117015860944044104) (lf 53332690051153) (lf 53332690051153)) (node (lf 3522871) (lf 7453250294686092181516) (lf 3522871) (lf 3522871))) (node (node (lf 103914386186389) (lf 3489988632) (lf 103914386186389) (lf 103914386186389)) (node (lf 14161633475) (lf 1116994970222805044) (lf 14161633475) (lf 14161633475)) (node (lf 135805726957799) (lf 111059802169418) (lf 135805726957799) (lf 135805726957799)) (node (lf 3506533) (lf 7969714100451206758426) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1597603) (lf 837755296490422283) (lf 1071975470918910040) (lf 1597603)) (node (lf 1368103) (lf 125352782102552) (lf 1368103) (lf 1368103)) (node (lf 6375989319) (lf 1026920777310191670) (lf 6375989319) (lf 6375989319)) (node (lf 7986798679) (lf 855771899257929760) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695889) (lf 100064618856502) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 8412634117704157593628) (lf 1450033) (lf 1450033)) (node (lf 66526426767385) (lf 8456306752) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195157) (lf 127556905926730) (lf 3195157) (lf 3195157))) (node (node (lf 819742003734659206) (lf 123151745466379) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015911211163) (lf 126450682888232) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025113761) (lf 8486484170782192386124) (lf 123710025113761) (lf 123710025113761)) (node (lf 3547567) (lf 8781559983183671934988) (lf 3547567) (lf 3547567))) (node (node (lf 6375596059) (lf 4832264216) (lf 6375596059) (lf 6375596059)) (node (lf 1630279) (lf 126450682888244) (lf 1630279) (lf 1630279)) (node (lf 136355080093924) (lf 936836691275677728) (lf 136355080093924) (lf 136355080093924)) (node (lf 3539315) (lf 891813892027105312) (lf 3539315) (lf 3539315)))) (node (node (node (lf 13221666949) (lf 85770362912779) (lf 8191327260602071187536) (lf 13221666949)) (node (lf 162730472685604) (lf 837755296490618908) (lf 162730472685604) (lf 162730472685604)) (node (lf 53331750395977) (lf 102259413745722) (lf 53331750395977) (lf 53331750395977)) (node (lf 136905775456441) (lf 127554355789860) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5436088337) (lf 9328721984) (lf 5436088337) (lf 5436088337)) (node (lf 12550856883) (lf 9150593952646429409308) (lf 12550856883) (lf 12550856883)) (node (lf 122060489244874) (lf 1117012562409111616) (lf 122060489244874) (lf 122060489244874)) (node (lf 3490077) (lf 828743704692031500) (lf 3490077) (lf 3490077))) (node (node (lf 85232590831888008332066826) (lf 119855828156506) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956063) (lf 1008926169741606952) (lf 69823350956063) (lf 69823350956063)) (node (lf 15369789603) (lf 123153758814294) (lf 15369789603) (lf 15369789603)) (node (lf 3490125) (lf 7674638249566820237332) (lf 3490125) (lf 3490125))) (node (node (lf 35736342749209) (lf 102259413696536) (lf 35736342749209) (lf 35736342749209)) (node (lf 48933703852103) (lf 1008926169741606964) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315693645) (lf 693631317556019212) (lf 7315693645) (lf 7315693645)) (node (lf 3506557) (lf 1071984265401319456) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1138699) (lf 100059182432267) (lf 1138699) (lf 1138699)) (node (lf 11476967565) (lf 8264961085922410414108) (lf 11476967565) (lf 11476967565)) (node (lf 1794259) (lf 102263037689914) (lf 1794259) (lf 1794259)) (node (lf 1711434936395595868) (lf 891809492369981488) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1812127763) (lf 9060401224) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091763) (lf 136347495333928) (lf 105015777091763) (lf 105015777091763)) (node (lf 69825364451415) (lf 1035940071326974024) (lf 69825364451415) (lf 69825364451415)) (node (lf 3457321) (lf 828747003226963980) (lf 3457321) (lf 3457321))) (node (node (lf 18143888236565) (lf 1117019160754192486) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926223028256) (lf 918834384642424884) (lf 175926223028256) (lf 175926223028256)) (node (lf 128108474179749) (lf 1117012562812010586) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162463) (lf 7305658333195195957270) (lf 3162463) (lf 3162463))) (node (node (lf 1008894837821505680) (lf 136347495432216) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14698520779) (lf 7527109351664846848054) (lf 14698520779) (lf 14698520779)) (node (lf 974965) (lf 891794099207192596) (lf 974965) (lf 974965)) (node (lf 9060728843) (lf 7674737338654227218470) (lf 9060728843) (lf 9060728843))))) (node (node (node (node (lf 1204357) (lf 126450682494987) (lf 972885284000301124) (lf 1204357)) (node (lf 8338730055520019054755) (lf 8456421400) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 112713566560397) (lf 1026920777310076982) (lf 112713566560397) (lf 112713566560397)) (node (lf 135255098540210) (lf 1071939183813967894) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 13758472325) (lf 9060728884) (lf 13758472325) (lf 13758472325)) (node (lf 7449468967) (lf 1116978477548437532) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151174) (lf 9150611983537613340730) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178765) (lf 891820487486259268) (lf 3178765) (lf 3178765))) (node (node (lf 10537312389) (lf 1008918473160097803) (lf 10537312389) (lf 10537312389)) (node (lf 16644513974) (lf 112155286831144) (lf 16644513974) (lf 16644513974)) (node (lf 53332689952801) (lf 125352782102600) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473723) (lf 972878683977744396) (lf 3473723) (lf 3473723))) (node (node (lf 720662262378037388) (lf 4832165912) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55530236715075) (lf 5771886644) (lf 55530236715075) (lf 55530236715075)) (node (lf 135805324288167) (lf 720652914045222924) (lf 135805324288167) (lf 135805324288167)) (node (lf 3457383) (lf 7674611231267590848538) (lf 3457383) (lf 3457383)))) (node (node (node (lf 2483134469) (lf 85770967367708) (lf 8191291221909447508030) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 837755296490520604) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027448519) (lf 8265123229802647207990) (lf 14027448519) (lf 14027448519)) (node (lf 16712130743) (lf 936836692550746144) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302663) (lf 918836583665713163) (lf 1302663) (lf 1302663)) (node (lf 35737416572945) (lf 1008892084881113116) (lf 35737416572945) (lf 35737416572945)) (node (lf 1794139) (lf 1026932871938015296) (lf 1794139) (lf 1794139)) (node (lf 3277079) (lf 999917873659625560) (lf 3277079) (lf 3277079))) (node (node (lf 819742003734659206) (lf 136348502523990) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 846779546229620890) (lf 981896874993221672) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 141302345441441) (lf 9150593979034708475980) (lf 141302345441441) (lf 141302345441441)) (node (lf 3408201) (lf 1044957168736649228) (lf 3408201) (lf 3408201))) (node (node (lf 10805829787) (lf 123151745187864) (lf 10805829787) (lf 10805829787)) (node (lf 56630687899719) (lf 981896874993221684) (lf 56630687899719) (lf 56630687899719)) (node (lf 16644907236) (lf 15570763899) (lf 16644907236) (lf 16644907236)) (node (lf 3424633) (lf 127555698163744) (lf 3424633) (lf 3424633)))) (node (node (node (lf 319495) (lf 4832165899) (lf 1071984269159415896) (lf 319495)) (node (lf 1342097980609806346) (lf 85767678754844) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 101553310987325458780586000) (lf 1008908577555349562) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 136904835801273) (lf 855775197792813094) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10805715085) (lf 9328836672) (lf 10805715085) (lf 10805715085)) (node (lf 12550824083) (lf 9150620974244193681436) (lf 12550824083) (lf 12550824083)) (node (lf 6510321755) (lf 1117015860944044096) (lf 6510321755) (lf 6510321755)) (node (lf 3244321) (lf 7674512144379207122956) (lf 3244321) (lf 3244321))) (node (node (lf 102814874558611) (lf 1035951066443415563) (lf 102814874558611) (lf 102814874558611)) (node (lf 69823216672815) (lf 1026943867054456872) (lf 69823216672815) (lf 69823216672815)) (node (lf 1859779) (lf 1117019159478976598) (lf 1859779) (lf 1859779)) (node (lf 3342673) (lf 7674728321559367811092) (lf 3342673) (lf 3342673))) (node (node (lf 35736342732817) (lf 1008908577555300376) (lf 35736342732817) (lf 35736342732817)) (node (lf 1477229061658452038) (lf 119855223881780) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 8523735087) (lf 891789701160681484) (lf 8523735087) (lf 8523735087)) (node (lf 3408255) (lf 127555698196516) (lf 3408255) (lf 3408255)))) (node (node (node (lf 614411) (lf 9060286516) (lf 614411) (lf 614411)) (node (lf 12685025421) (lf 837755296893321244) (lf 12685025421) (lf 12685025421)) (node (lf 14698569875) (lf 9150503897146556252218) (lf 14698569875) (lf 14698569875)) (node (lf 14093884496544902529118) (lf 1071953477465129008) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10134659219) (lf 123151745351687) (lf 10134659219) (lf 10134659219)) (node (lf 135802505339063) (lf 100060390408232) (lf 135802505339063) (lf 135802505339063)) (node (lf 69825364418591) (lf 123151745466440) (lf 69825364418591) (lf 69825364418591)) (node (lf 3260715) (lf 8191048000041778364428) (lf 3260715) (lf 3260715))) (node (node (lf 51129237069845) (lf 85764591550488) (lf 51129237069845) (lf 51129237069845)) (node (lf 4765294659) (lf 1026920777309929524) (lf 4765294659) (lf 4765294659)) (node (lf 125909249589412) (lf 1117015861346893920) (lf 125909249589412) (lf 125909249589412)) (node (lf 3342687) (lf 127555698081814) (lf 3342687) (lf 3342687))) (node (node (lf 2617548835) (lf 119852807815192) (lf 2617548835) (lf 2617548835)) (node (lf 8043708269824413548682) (lf 8412553067204515938358) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1007735) (lf 999880490264281108) (lf 1007735) (lf 1007735)) (node (lf 2684551179) (lf 882806693846089776) (lf 2684551179) (lf 2684551179)))))) (node (node (node (node (node (lf 155653) (lf 102263909990424) (lf 1044943977012838448) (lf 155653)) (node (lf 6644097059) (lf 8456306712) (lf 6644097059) (lf 6644097059)) (node (lf 51132727140421) (lf 100061330014262) (lf 51132727140421) (lf 51132727140421)) (node (lf 1007667) (lf 747680010642702358) (lf 1007667) (lf 1007667))) (node (node (lf 1155085) (lf 9060401204) (lf 1155085) (lf 1155085)) (node (lf 103365502861452) (lf 8412553052910864777244) (lf 103365502861452) (lf 103365502861452)) (node (lf 14497235140) (lf 1116994970223034426) (lf 14497235140) (lf 14497235140)) (node (lf 17249009888) (lf 118759604944984) (lf 17249009888) (lf 17249009888))) (node (node (lf 12013723795) (lf 126452897726536) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 100064014286888) (lf 100617327796375) (lf 100617327796375)) (node (lf 123160269373646) (lf 1008926169741606984) (lf 123160269373646) (lf 123160269373646)) (node (lf 3424565) (lf 7969714092754625363980) (lf 3424565) (lf 3424565))) (node (node (lf 10478164982626875817996) (lf 85767678558232) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 13356277955) (lf 102259413696564) (lf 13356277955) (lf 13356277955)) (node (lf 65427854647335) (lf 81372988219412) (lf 65427854647335) (lf 65427854647335)) (node (lf 3490145) (lf 8191291199919214952470) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1335431) (lf 8455913483) (lf 999907981276201030) (lf 1335431)) (node (lf 55528894308389) (lf 119855223881752) (lf 55528894308389) (lf 55528894308389)) (node (lf 112713499443340) (lf 8043699250522946633782) (lf 112713499443340) (lf 112713499443340)) (node (lf 8523817079) (lf 936833394015862810) (lf 8523817079) (lf 8523817079))) (node (node (lf 253963) (lf 100064886849590) (lf 253963) (lf 253963)) (node (lf 16040468655) (lf 1008892084880998428) (lf 16040468655) (lf 16040468655)) (node (lf 53332287348761) (lf 112155286896704) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162383) (lf 127556503273540) (lf 3162383) (lf 3162383))) (node (node (lf 47830836387863) (lf 1117004865827602439) (lf 47830836387863) (lf 47830836387863)) (node (lf 11585104751532957909018) (lf 136347495432232) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12986944728738600452128) (lf 1008918473160179788) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3350935) (lf 8191237151226128269324) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 125351036780568) (lf 1302559) (lf 1302559)) (node (lf 125907840311491) (lf 136347495432244) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394278) (lf 936830094608564244) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457393) (lf 7674737332057157451802) (lf 3457393) (lf 3457393)))) (node (node (node (lf 10000343173) (lf 1008892084880637963) (lf 7969930296323065118788) (lf 10000343173)) (node (lf 819750800901554310) (lf 981870486713860124) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040714443) (lf 1008906380545622070) (lf 16040714443) (lf 16040714443)) (node (lf 206716307161204) (lf 747687707224096804) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1695919) (lf 1026922976333217803) (lf 1695919) (lf 1695919)) (node (lf 11879694480) (lf 8265123215508996046876) (lf 11879694480) (lf 11879694480)) (node (lf 104576584825608357357961242) (lf 125351037157440) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162395) (lf 5534689831825006821388) (lf 3162395) (lf 3162395))) (node (node (lf 10330573015638421454868) (lf 1008926169741606923) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 35738356244535) (lf 112158642372648) (lf 35738356244535) (lf 35738356244535)) (node (lf 1153045214162190496) (lf 9150621000632472748108) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3195211) (lf 1044919785877618708) (lf 3195211) (lf 3195211))) (node (node (lf 12819095707) (lf 837769590141796376) (lf 12819095707) (lf 12819095707)) (node (lf 113263053914246) (lf 112158642372660) (lf 113263053914246) (lf 113263053914246)) (node (lf 15973761226) (lf 936859781019861066) (lf 15973761226) (lf 15973761226)) (node (lf 3187075) (lf 7674755349754201849888) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1630343) (lf 123154631229480) (lf 1630343) (lf 1630343)) (node (lf 1532075) (lf 1116978477548339228) (lf 1532075) (lf 1532075)) (node (lf 114912791199888) (lf 918836583665827898) (lf 114912791199888) (lf 114912791199888)) (node (lf 1153058409375531192) (lf 999890385868931110) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 14026940553) (lf 126450682822667) (lf 14026940553) (lf 14026940553)) (node (lf 1387172460461588500) (lf 4832264232) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6241755165) (lf 1117019159478976576) (lf 6241755165) (lf 6241755165)) (node (lf 3211559) (lf 6272568601973985820684) (lf 3211559) (lf 3211559))) (node (node (lf 120409073868947) (lf 123154631475296) (lf 120409073868947) (lf 120409073868947)) (node (lf 860289795624386718) (lf 125352782102568) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 13134604257418382426148) (lf 9150593986731289870426) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3178841) (lf 6125012669280108625942) (lf 3178841) (lf 3178841))) (node (node (lf 87045020344130017658339344) (lf 4832362520) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 99739700883462732043010058) (lf 1035953265466703924) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449976881) (lf 693635715602530324) (lf 7449976881) (lf 7449976881)) (node (lf 9059893259) (lf 891813892429758502) (lf 9059893259) (lf 9059893259))))) (node (node (node (node (lf 548875) (lf 112159246352408) (lf 1044957171152568368) (lf 548875)) (node (lf 12013838499) (lf 1117004865827602456) (lf 12013838499) (lf 12013838499)) (node (lf 100344237589254090412032012) (lf 1035927976698970166) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 111830139851395718072385586) (lf 882787999464062998) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9887797112474236461066) (lf 123151745187847) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 3288719399) (lf 85766739329052) (lf 3288719399) (lf 3288719399)) (node (lf 14497120404) (lf 9150566947541339553850) (lf 14497120404) (lf 14497120404)) (node (lf 3318163) (lf 882809989696618558) (lf 3318163) (lf 3318163))) (node (node (lf 7748434236364146507923) (lf 136347495497739) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 102260353220648) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123160269275294) (lf 119855223881800) (lf 123160269275294) (lf 123160269275294)) (node (lf 3359031) (lf 828755799320117260) (lf 3359031) (lf 3359031))) (node (node (lf 88521223397517) (lf 1035913683047514136) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624729795) (lf 1008908577555300404) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777123) (lf 87970058035232) (lf 131407277777123) (lf 131407277777123)) (node (lf 3391845) (lf 828750302701420570) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597579) (lf 819740897712504839) (lf 127557308973136) (lf 1597579)) (node (lf 15369281699) (lf 123153758814232) (lf 15369281699) (lf 15369281699)) (node (lf 6376005711) (lf 9150503894947532996662) (lf 6376005711) (lf 6376005711)) (node (lf 8523800679) (lf 747685508200841248) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187975) (lf 1008906378532012043) (lf 1187975) (lf 1187975)) (node (lf 12819226791) (lf 85770363273244) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769417) (lf 125351037042752) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293455) (lf 127556637491270) (lf 3293455) (lf 3293455))) (node (node (lf 84023517438318590189256710) (lf 119855827861590) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105016045559963) (lf 119852807815208) (lf 105016045559963) (lf 105016045559963)) (node (lf 141302345490649) (lf 112158642454604) (lf 141302345490649) (lf 141302345490649)) (node (lf 3473729) (lf 8781541968785162420236) (lf 3473729) (lf 3473729))) (node (node (lf 6375612447) (lf 100059182432280) (lf 6375612447) (lf 6375612447)) (node (lf 125907840311429) (lf 119852807815220) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076870067985174806694) (lf 936831194120192022) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359091) (lf 828753601639006240) (lf 3359091) (lf 3359091)))) (node (node (node (lf 11074117765) (lf 1116978477548142599) (lf 1044957172628963398) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 1116978477548240924) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1712209) (lf 9150620988537844842550) (lf 1712209) (lf 1712209)) (node (lf 141303956299993) (lf 891802895300214820) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 3288473613) (lf 102263642112058) (lf 3288473613) (lf 3288473613)) (node (lf 3557187603) (lf 981870489130188828) (lf 3557187603) (lf 3557187603)) (node (lf 122610245066907) (lf 1008926169741606976) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391773) (lf 6124985642184786214924) (lf 3391773) (lf 3391773))) (node (node (lf 32437673631771) (lf 1035947767908483083) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738356211743) (lf 126450683002920) (lf 35738356211743) (lf 35738356211743)) (node (lf 15504023779) (lf 119855223881814) (lf 15504023779) (lf 15504023779)) (node (lf 3391821) (lf 7674584206371291693076) (lf 3391821) (lf 3391821))) (node (node (lf 14966841503) (lf 1008906378532012056) (lf 14966841503) (lf 14966841503)) (node (lf 1035941177349128326) (lf 126450683002932) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 130857051963562) (lf 999913474740699216) (lf 130857051963562) (lf 130857051963562)) (node (lf 3416479) (lf 8191327234213792120864) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9195012228) (lf 9060728872) (lf 9195012228) (lf 9195012228)) (node (lf 12685025451) (lf 819740898920677404) (lf 12685025451) (lf 12685025451)) (node (lf 1728595) (lf 1026922976333332538) (lf 1728595) (lf 1728595)) (node (lf 1007725) (lf 101166882029616) (lf 1007725) (lf 1007725))) (node (node (lf 1204243) (lf 9060728896) (lf 1204243) (lf 1204243)) (node (lf 65424633159703) (lf 123151745187880) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332690001999) (lf 981896874993221704) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326247) (lf 8191029985643268849676) (lf 3326247) (lf 3326247))) (node (node (lf 8043618171440365453450) (lf 1117018061242564708) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015575691422) (lf 837769590141796404) (lf 105015575691422) (lf 105015575691422)) (node (lf 128108474425541) (lf 1026940570264436826) (lf 128108474425541) (lf 128108474425541)) (node (lf 3473755) (lf 6125039690877872898070) (lf 3473755) (lf 3473755))) (node (node (lf 123705863954589) (lf 123151745286168) (lf 123705863954589) (lf 123705863954589)) (node (lf 13893214411) (lf 136347898544180) (lf 13893214411) (lf 13893214411)) (node (lf 202317522370608) (lf 792714907404861460) (lf 202317522370608) (lf 202317522370608)) (node (lf 9060401163) (lf 999900283486847014) (lf 9060401163) (lf 9060401163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 123151744958475) (lf 1071961177267748926) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 125351037157400) (lf 15235080355) (lf 15235080355)) (node (lf 100344827939109294114897932) (lf 100061330079798) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1859795) (lf 972859992011636758) (lf 1859795) (lf 1859795))) (node (node (lf 13758505101) (lf 136347495333895) (lf 13758505101) (lf 13758505101)) (node (lf 4228243499) (lf 1008892084880932892) (lf 4228243499) (lf 4228243499)) (node (lf 47834326425623) (lf 9150593969139103825978) (lf 47834326425623) (lf 47834326425623)) (node (lf 3514795) (lf 999903580008464446) (lf 3514795) (lf 3514795))) (node (node (lf 29139004497941) (lf 112159246434380) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515702) (lf 1116994970222805032) (lf 1515702) (lf 1515702)) (node (lf 53332690051105) (lf 123153758814280) (lf 53332690051105) (lf 53332690051105)) (node (lf 3359035) (lf 7969759128750899150860) (lf 3359035) (lf 3359035))) (node (node (lf 103914386186381) (lf 100059182333976) (lf 103914386186381) (lf 103914386186381)) (node (lf 15235375299) (lf 102263037575220) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777095) (lf 111059802218570) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359079) (lf 1044923084815204378) (lf 3359079) (lf 3359079)))) (node (node (node (lf 7158066364012550996100) (lf 85766202163211) (lf 130857454469230) (lf 7158066364012550996100)) (node (lf 56628540153895) (lf 1117019159478976536) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449731143) (lf 1035927976699150390) (lf 7449731143) (lf 7449731143)) (node (lf 7986798647) (lf 882793497022201888) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302667) (lf 102258876825611) (lf 1302667) (lf 1302667)) (node (lf 35737416622121) (lf 8486421093999130017820) (lf 35737416622121) (lf 35737416622121)) (node (lf 12691900407449987498056) (lf 112155958018112) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3227925) (lf 972891877848842320) (lf 3227925) (lf 3227925))) (node (node (lf 86871553228934) (lf 125351037157387) (lf 86871553228934) (lf 86871553228934)) (node (lf 855787295844221098) (lf 136347495497768) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 141302345490593) (lf 9150566957436944203852) (lf 141302345490593) (lf 141302345490593)) (node (lf 3227975) (lf 7969930265536739541004) (lf 3227975) (lf 3227975))) (node (node (lf 4228112407) (lf 112155286732824) (lf 4228112407) (lf 4228112407)) (node (lf 47833655337027) (lf 136347495497780) (lf 47833655337027) (lf 47833655337027)) (node (lf 15638249700) (lf 936836691678330912) (lf 15638249700) (lf 15638249700)) (node (lf 3252619) (lf 936849888300892192) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221798021) (lf 9328558120) (lf 1044953874765119568) (lf 13221798021)) (node (lf 162730942472230) (lf 85766202359836) (lf 162730942472230) (lf 162730942472230)) (node (lf 5436448841) (lf 918836583665762362) (lf 5436448841) (lf 5436448841)) (node (lf 141303956185305) (lf 765703205245239334) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 5436219409) (lf 112155286831115) (lf 5436219409) (lf 5436219409)) (node (lf 12282388643) (lf 1008892086894460956) (lf 12282388643) (lf 12282388643)) (node (lf 122060489244826) (lf 119855223881792) (lf 122060489244826) (lf 122060489244826)) (node (lf 3522845) (lf 7231790286609372577804) (lf 3522845) (lf 3522845))) (node (node (lf 87421711769747) (lf 119855223881739) (lf 87421711769747) (lf 87421711769747)) (node (lf 69823216705591) (lf 1026940568519524392) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892579) (lf 1035953265466703958) (lf 1892579) (lf 1892579)) (node (lf 3178833) (lf 936849887495585812) (lf 3178833) (lf 3178833))) (node (node (lf 53328528793625) (lf 918836583665713176) (lf 53328528793625) (lf 53328528793625)) (node (lf 48933703852101) (lf 1026940568519524404) (lf 48933703852101) (lf 48933703852101)) (node (lf 1957999) (lf 720652915320291340) (lf 1957999) (lf 1957999)) (node (lf 3539325) (lf 828753601907441700) (lf 3539325) (lf 3539325)))) (node (node (node (lf 106507) (lf 102258474123275) (lf 106507) (lf 106507)) (node (lf 12684976269) (lf 8412535038512355262492) (lf 12684976269) (lf 12684976269)) (node (lf 1728707) (lf 8265060181606887161914) (lf 1728707) (lf 1728707)) (node (lf 2105533) (lf 936845488643768368) (lf 2105533) (lf 2105533))) (node (node (lf 3422740499) (lf 5771952139) (lf 3422740499) (lf 3422740499)) (node (lf 101717107957927) (lf 8456142888) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825364451407) (lf 1117004865827602504) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522857) (lf 7010456379322219577356) (lf 3522857) (lf 3522857))) (node (node (lf 18143888236557) (lf 126452293746699) (lf 18143888236557) (lf 18143888236557)) (node (lf 1441187619047604256) (lf 100061329932340) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 127558718603460) (lf 8486529217773582450784) (lf 127558718603460) (lf 127558718603460)) (node (lf 3244383) (lf 855785094336987158) (lf 3244383) (lf 3244383))) (node (node (lf 123156108132508) (lf 8456241176) (lf 123156108132508) (lf 123156108132508)) (node (lf 13893198019) (lf 837769592020877366) (lf 13893198019) (lf 13893198019)) (node (lf 958563) (lf 909808497716707348) (lf 958563) (lf 958563)) (node (lf 85770966892568) (lf 7969885243834116915238) (lf 85770966892568) (lf 85770966892568))))) (node (node (node (node (lf 1335429) (lf 136348502523928) (lf 127556503666756) (lf 1335429)) (node (lf 1351717) (lf 1008926169741606936) (lf 1351717) (lf 1351717)) (node (lf 114912724033677) (lf 1035927976699035702) (lf 114912724033677) (lf 114912724033677)) (node (lf 991349) (lf 720660611901685786) (lf 991349) (lf 991349))) (node (node (lf 13758603405) (lf 8456142859) (lf 13758603405) (lf 13758603405)) (node (lf 7449600047) (lf 85770363207708) (lf 7449600047) (lf 7449600047)) (node (lf 103367511432038939215151126) (lf 1026922978078392378) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195149) (lf 909834885995774020) (lf 3195149) (lf 3195149))) (node (node (lf 85771907383428) (lf 1026932871938015243) (lf 85771907383428) (lf 85771907383428)) (node (lf 16644513974) (lf 5771886632) (lf 16644513974) (lf 16644513974)) (node (lf 53332555735073) (lf 1117019159478976584) (lf 53332555735073) (lf 53332555735073)) (node (lf 3506491) (lf 127555697999884) (lf 3506491) (lf 3506491))) (node (node (lf 846764701413228692) (lf 112155286634520) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 55530505150531) (lf 119852807749684) (lf 55530505150531) (lf 55530505150531)) (node (lf 128108608413863) (lf 720652914447876108) (lf 128108608413863) (lf 128108608413863)) (node (lf 3285391) (lf 8191120065332397817882) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630618117) (lf 85767678558219) (lf 8191327250706466537534) (lf 4630618117)) (node (lf 100617059360931) (lf 85766202261532) (lf 100617059360931) (lf 100617059360931)) (node (lf 14966989007) (lf 8412697182392592056374) (lf 14966989007) (lf 14966989007)) (node (lf 16577781943) (lf 972865489569775648) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433735) (lf 102263641784378) (lf 1433735) (lf 1433735)) (node (lf 4362477609) (lf 1026906483659030556) (lf 4362477609) (lf 4362477609)) (node (lf 52233044189211) (lf 1117004865827602496) (lf 52233044189211) (lf 52233044189211)) (node (lf 3326231) (lf 127557845450840) (lf 3326231) (lf 3326231))) (node (node (lf 18143619768341) (lf 136347495612427) (lf 18143619768341) (lf 18143619768341)) (node (lf 1548475) (lf 1008918473160097832) (lf 1548475) (lf 1548475)) (node (lf 141302345375905) (lf 1008918475173527628) (lf 141302345375905) (lf 141302345375905)) (node (lf 3424585) (lf 8781650055176219508748) (lf 3424585) (lf 3424585))) (node (node (lf 10805829783) (lf 125351036878872) (lf 10805829783) (lf 10805829783)) (node (lf 98530627489893313900199942) (lf 1008918473160097844) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040878283) (lf 936853183950094398) (lf 16040878283) (lf 16040878283)) (node (lf 3449251) (lf 7674701306558673305632) (lf 3449251) (lf 3449251)))) (node (node (node (lf 581639) (lf 9328721960) (lf 581639) (lf 581639)) (node (lf 12550791339) (lf 981870486713958428) (lf 12550791339) (lf 12550791339)) (node (lf 123709085573325) (lf 1026922976333267002) (lf 123709085573325) (lf 123709085573325)) (node (lf 1153058410315186392) (lf 882796795557085222) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 11879456909) (lf 119852807749643) (lf 11879456909) (lf 11879456909)) (node (lf 837769598262853778) (lf 1116978477951549468) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6241869901) (lf 123153758814272) (lf 6241869901) (lf 6241869901)) (node (lf 3277089) (lf 7969660049559096819724) (lf 3277089) (lf 3277089))) (node (node (lf 120407060603027) (lf 1117015861950873696) (lf 120407060603027) (lf 120407060603027)) (node (lf 96111964126363120197550110) (lf 1035951066443415592) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1859747) (lf 126452293746774) (lf 1859747) (lf 1859747)) (node (lf 3359063) (lf 7674737328758622568468) (lf 3359063) (lf 3359063))) (node (node (lf 53328528777233) (lf 1026922976333217816) (lf 53328528777233) (lf 53328528777233)) (node (lf 1477229061658452036) (lf 1026943867054456884) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 16040911055) (lf 936825697434468364) (lf 16040911055) (lf 16040911055)) (node (lf 3441023) (lf 828755801064947750) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1155211) (lf 4832264203) (lf 1155211) (lf 1155211)) (node (lf 12684927117) (lf 837755297430192156) (lf 12684927117) (lf 12684927117)) (node (lf 14564352197) (lf 981886979388653626) (lf 14564352197) (lf 14564352197)) (node (lf 14093884496544902529086) (lf 104465953783870) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10403094675) (lf 123154362794056) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 918834384642424872) (lf 101717107859607) (lf 101717107859607)) (node (lf 105784551419033653416149022) (lf 125351037157448) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309867) (lf 1044919785340747788) (lf 3309867) (lf 3309867))) (node (node (lf 18143888187405) (lf 85765396856856) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033730115) (lf 1035927976698888244) (lf 5033730115) (lf 5033730115)) (node (lf 127558718357668) (lf 9150621013826612281444) (lf 127558718357668) (lf 127558718357668)) (node (lf 3375457) (lf 7674737329858134196246) (lf 3375457) (lf 3375457))) (node (node (lf 2885984291) (lf 123151745351704) (lf 2885984291) (lf 2885984291)) (node (lf 1679437) (lf 8486340043499488362550) (lf 1679437) (lf 1679437)) (node (lf 974947) (lf 127553282048020) (lf 974947) (lf 974947)) (node (lf 9328459800) (lf 891813893100847152) (lf 9328459800) (lf 9328459800)))))) (node (node (node (node (node (lf 548869) (lf 4295163915) (lf 7969930285327948841008) (lf 548869)) (node (lf 3422904355) (lf 981896874993221656) (lf 3422904355) (lf 3422904355)) (node (lf 59928820162629) (lf 981884780365217846) (lf 59928820162629) (lf 59928820162629)) (node (lf 811091) (lf 792716006916489238) (lf 811091) (lf 811091))) (node (node (lf 9887580933094851559428) (lf 5771788299) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103365905514636) (lf 8486340029205837201436) (lf 103365905514636) (lf 103365905514636)) (node (lf 14497235092) (lf 102263037804602) (lf 14497235092) (lf 14497235092)) (node (lf 3162371) (lf 122058139828318) (lf 3162371) (lf 3162371))) (node (node (lf 14161207443) (lf 126450682888203) (lf 14161207443) (lf 14161207443)) (node (lf 135802505322647) (lf 102258876825640) (lf 135802505322647) (lf 135802505322647)) (node (lf 1008928926708908190) (lf 1026940568519524424) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3473717) (lf 1044923083875680268) (lf 3473717) (lf 3473717))) (node (node (lf 10478164980977407000588) (lf 981870486713761816) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13624713411) (lf 918836583665713204) (lf 13624713411) (lf 13624713411)) (node (lf 13208400242012121219142) (lf 81372988268564) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3514795) (lf 8191327228716233981974) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597575) (lf 85764591550475) (lf 127556637884486) (lf 1597575)) (node (lf 55528894275589) (lf 1026943867054456856) (lf 55528894275589) (lf 55528894275589)) (node (lf 114362968211596) (lf 8265060179407863906358) (lf 114362968211596) (lf 114362968211596)) (node (lf 8121147495) (lf 972862191034892314) (lf 8121147495) (lf 8121147495))) (node (node (lf 385035) (lf 100064618528822) (lf 385035) (lf 385035)) (node (lf 11745452199) (lf 1026906483658915868) (lf 11745452199) (lf 11745452199)) (node (lf 66526426882121) (lf 5771952192) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211535) (lf 936857583271673926) (lf 3211535) (lf 3211535))) (node (node (lf 47832447000599) (lf 1117004865827602443) (lf 47832447000599) (lf 47832447000599)) (node (lf 11585104751532957843482) (lf 8456241192) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12986944728738332016672) (lf 1026932871938097228) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3375425) (lf 7453376395475658784780) (lf 3375425) (lf 3375425))) (node (node (lf 2214846491) (lf 126450682626072) (lf 2214846491) (lf 2214846491)) (node (lf 15369543875) (lf 8456241204) (lf 15369543875) (lf 15369543875)) (node (lf 8781695141208057757862) (lf 972858891627593748) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3482023) (lf 7674755346455666966554) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074084997) (lf 1026906483658555399) (lf 1044949475913236548) (lf 11074084997)) (node (lf 1035923583015338118) (lf 1008892084880736284) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966972615) (lf 8486529194683838267446) (lf 14966972615) (lf 14966972615)) (node (lf 1693419988264583256) (lf 792723703497883684) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 7600842271574581133446) (lf 1035930175722176523) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466419) (lf 8412697168098940895260) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357895706) (lf 126450683002944) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195163) (lf 5682263784414951669772) (lf 3195163) (lf 3195163))) (node (node (lf 1261056275853262868) (lf 1008926172627337306) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 35738356244527) (lf 119852807929896) (lf 35738356244527) (lf 35738356244527)) (node (lf 1859683) (lf 1117004866230616140) (lf 1859683) (lf 1859683)) (node (lf 3244363) (lf 828750302298767380) (lf 3244363) (lf 3244363))) (node (node (lf 14966579355) (lf 100059853537304) (lf 14966579355) (lf 14966579355)) (node (lf 1035941177349128326) (lf 119852807929908) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15973761194) (lf 972891876573773904) (lf 15973761194) (lf 15973761194)) (node (lf 3219847) (lf 7969930276531855818784) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79174032212100) (lf 126450682626059) (lf 79174032212100) (lf 79174032212100)) (node (lf 11745452195) (lf 85770363109404) (lf 11745452195) (lf 11745452195)) (node (lf 1008921229322190992) (lf 102260353335354) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1040507) (lf 127554490007590) (lf 1040507) (lf 1040507))) (node (node (lf 11879587985) (lf 136348502523968) (lf 11879587985) (lf 11879587985)) (node (lf 1499191) (lf 112155286732840) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 126452293746752) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 7010438364923710062604) (lf 3227943) (lf 3227943))) (node (node (lf 6862900449933387776138) (lf 1035953265466703883) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015844192430) (lf 1117019159478976552) (lf 105015844192430) (lf 105015844192430)) (node (lf 13134604253569890156580) (lf 1008926171754922074) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3359067) (lf 6272586621870053474326) (lf 3359067) (lf 3359067))) (node (node (lf 87046200935750735069642768) (lf 112155286831128) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12175202411205714526218) (lf 1117018059967332404) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 7449747505) (lf 720657313366802452) (lf 7449747505) (lf 7449747505)) (node (lf 85770966892555) (lf 909828290939273254) (lf 85770966892555) (lf 85770966892555))))) (node (node (node (node (lf 286739) (lf 9060401176) (lf 936853188446388286) (lf 286739)) (node (lf 15235063971) (lf 112158642372632) (lf 15235063971) (lf 15235063971)) (node (lf 100344827885064449117683724) (lf 1116992771199598646) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2023651) (lf 891795198718820374) (lf 2023651) (lf 2023651))) (node (node (lf 9731940485) (lf 123154631229492) (lf 9731940485) (lf 9731940485)) (node (lf 4228259887) (lf 918820090991345692) (lf 4228259887) (lf 4228259887)) (node (lf 52232775721031) (lf 981886981804605498) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326211) (lf 891817188951375934) (lf 3326211) (lf 3326211))) (node (node (lf 1220629) (lf 136348770959432) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 981886979388424232) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610177917086) (lf 1026943867054456904) (lf 122610177917086) (lf 122610177917086)) (node (lf 3408183) (lf 7010528436916257636364) (lf 3408183) (lf 3408183))) (node (node (lf 103914654638235) (lf 1116978477548142616) (lf 103914654638235) (lf 103914654638235)) (node (lf 14161600707) (lf 1026922976333217844) (lf 14161600707) (lf 14161600707)) (node (lf 128108608643271) (lf 90169081290788) (lf 128108608643271) (lf 128108608643271)) (node (lf 3424613) (lf 7010483408616565243930) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1335443) (lf 819740897712504843) (lf 999917876880851032) (lf 1335443)) (node (lf 15369281669) (lf 1035953265466703896) (lf 15369281669) (lf 15369281669)) (node (lf 5302214727) (lf 918834387998048310) (lf 5302214727) (lf 5302214727)) (node (lf 8523800663) (lf 792721504474628128) (lf 8523800663) (lf 8523800663))) (node (node (lf 1302673) (lf 1035927976698888203) (lf 1302673) (lf 1302673)) (node (lf 16040452263) (lf 8043699236229295472668) (lf 16040452263) (lf 16040452263)) (node (lf 53332287234073) (lf 126450682888256) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326223) (lf 936859782294929482) (lf 3326223) (lf 3326223))) (node (node (lf 84023517546408279848181766) (lf 119852807929867) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 103916399583387) (lf 123151745351720) (lf 103916399583387) (lf 103916399583387)) (node (lf 123710025179297) (lf 8265123241897275113548) (lf 123710025179297) (lf 123710025179297)) (node (lf 3506497) (lf 8191264172823892541452) (lf 3506497) (lf 3506497))) (node (node (lf 2080595991) (lf 102258474123288) (lf 2080595991) (lf 2080595991)) (node (lf 15369543813) (lf 123151745351732) (lf 15369543813) (lf 15369543813)) (node (lf 136904835916005) (lf 936833392740794394) (lf 136904835916005) (lf 136904835916005)) (node (lf 3391859) (lf 7969786161343779700768) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13221601413) (lf 1116978477548142603) (lf 1071984267951456326) (lf 13221601413)) (node (lf 26940786663461) (lf 85770363011100) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465225) (lf 1035927978309894198) (lf 5436465225) (lf 5436465225)) (node (lf 141303956299961) (lf 936838891574001700) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 5435957261) (lf 102263037575179) (lf 5435957261) (lf 5435957261)) (node (lf 3959873587) (lf 8412724189696705167388) (lf 3959873587) (lf 3959873587)) (node (lf 122610245001371) (lf 1026940568519524416) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440925) (lf 6272559594774731063308) (lf 3440925) (lf 3440925))) (node (node (lf 50031738724379) (lf 1117012562409111563) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823350956087) (lf 136347495612456) (lf 69823350956087) (lf 69823350956087)) (node (lf 1876195) (lf 1026943867054456918) (lf 1876195) (lf 1876195)) (node (lf 3440973) (lf 828753600833699860) (lf 3440973) (lf 3440973))) (node (node (lf 1318945) (lf 100064014286872) (lf 1318945) (lf 1318945)) (node (lf 44535120453701) (lf 136347495612468) (lf 44535120453701) (lf 44535120453701)) (node (lf 893029) (lf 666609719791747084) (lf 893029) (lf 893029)) (node (lf 3441021) (lf 1044953871543894048) (lf 3441021) (lf 3441021)))) (node (node (node (lf 9664798854) (lf 8456044555) (lf 9664798854) (lf 9664798854)) (node (lf 11879669901) (lf 7527091322972686172188) (lf 11879669901) (lf 11879669901)) (node (lf 6107619411) (lf 1035930175722291258) (lf 6107619411) (lf 6107619411)) (node (lf 1007709) (lf 855780695350951984) (lf 1007709) (lf 1007709))) (node (node (lf 1543675923) (lf 8456241163) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503578662) (lf 125351036878888) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825498701911) (lf 1008918473160097864) (lf 69825498701911) (lf 69825498701911)) (node (lf 3408169) (lf 8781325796003048243212) (lf 3408169) (lf 3408169))) (node (node (lf 8043618172539877081226) (lf 125352782102539) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356162593) (lf 100059853537332) (lf 35738356162593) (lf 35738356162593)) (node (lf 128108474425509) (lf 9150621008329054142554) (lf 128108474425509) (lf 128108474425509)) (node (lf 3490139) (lf 7010483406417541988374) (lf 3490139) (lf 3490139))) (node (node (lf 123705863938193) (lf 125351036977176) (lf 123705863938193) (lf 123705863938193)) (node (lf 120410282221763) (lf 837769590544482358) (lf 120410282221763) (lf 120410282221763)) (node (lf 202317522141232) (lf 101165002981396) (lf 202317522141232) (lf 202317522141232)) (node (lf 126452897726475) (lf 127555698212902) (lf 126452897726475) (lf 126452897726475))))) (node (node (node (node (lf 1106053) (lf 125353386082328) (lf 891820490707484740) (lf 1106053)) (node (lf 12013887651) (lf 126450683002904) (lf 12013887651) (lf 12013887651)) (node (lf 114912724082885) (lf 981884780365283382) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859763) (lf 999881589775908886) (lf 1859763) (lf 1859763))) (node (node (lf 10537246853) (lf 136347495333899) (lf 10537246853) (lf 10537246853)) (node (lf 7449468971) (lf 1026906483658850332) (lf 7449468971) (lf 7449468971)) (node (lf 52232641372183) (lf 1008908579568877626) (lf 52232641372183) (lf 52232641372183)) (node (lf 3547567) (lf 127556100620350) (lf 3547567) (lf 3547567))) (node (node (lf 10182728842672787832836) (lf 112155958018059) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16644513974) (lf 102263037575208) (lf 16644513974) (lf 16644513974)) (node (lf 53332690018385) (lf 1035953265466703944) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391803) (lf 8191120057635816423436) (lf 3391803) (lf 3391803))) (node (node (lf 103914654638229) (lf 102258474024984) (lf 103914654638229) (lf 103914654638229)) (node (lf 8338874188302428700867) (lf 4832362548) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777063) (lf 118756383563864) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408231) (lf 828753601236353050) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1089541) (lf 85766739034123) (lf 7674728344649111994430) (lf 1089541)) (node (lf 88858040197222780681601030) (lf 136347898544152) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449862223) (lf 1116992771199778870) (lf 7449862223) (lf 7449862223)) (node (lf 7986667575) (lf 891800696276959264) (lf 7986667575) (lf 7986667575))) (node (node (lf 1433739) (lf 102263641669690) (lf 1433739) (lf 1433739)) (node (lf 3288719401) (lf 9150503880653881835548) (lf 3288719401) (lf 3288719401)) (node (lf 16711950553) (lf 981896874993221696) (lf 16711950553) (lf 16711950553)) (node (lf 3211543) (lf 999913475613114448) (lf 3211543) (lf 3211543))) (node (node (lf 100065692762246) (lf 126450683002891) (lf 100065692762246) (lf 100065692762246)) (node (lf 855787295844221082) (lf 8456306728) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 141302345441489) (lf 981896877409255500) (lf 141302345441489) (lf 141302345441489)) (node (lf 3260743) (lf 8191291194421656813580) (lf 3260743) (lf 3260743))) (node (node (lf 6375596055) (lf 5771788312) (lf 6375596055) (lf 6375596055)) (node (lf 47834058006599) (lf 8456306740) (lf 47834058006599) (lf 47834058006599)) (node (lf 136355080093924) (lf 118759604789336) (lf 136355080093924) (lf 136355080093924)) (node (lf 3375481) (lf 972878685319921696) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1105927) (lf 102258474024971) (lf 1044957173300052048) (lf 1105927)) (node (lf 162730942472228) (lf 85766739230748) (lf 162730942472228) (lf 162730942472228)) (node (lf 6510223437) (lf 102260353269818) (lf 6510223437) (lf 6510223437)) (node (lf 141303956185273) (lf 792724803009511462) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10035389090458612408332) (lf 9060401216) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 12282388627) (lf 9150611967044938924060) (lf 12282388627) (lf 12282388627)) (node (lf 122060489179290) (lf 1026943867054456896) (lf 122060489179290) (lf 122060489179290)) (node (lf 3178785) (lf 7305577262904345001996) (lf 3178785) (lf 3178785))) (node (node (lf 102815008792731) (lf 119856096591962) (lf 102815008792731) (lf 102815008792731)) (node (lf 69823216705583) (lf 1117012562409111592) (lf 69823216705583) (lf 69823216705583)) (node (lf 15504007363) (lf 1117018059967332438) (lf 15504007363) (lf 15504007363)) (node (lf 3211601) (lf 972878684514615316) (lf 3211601) (lf 3211601))) (node (node (lf 35736342732825) (lf 102260353220632) (lf 35736342732825) (lf 35736342732825)) (node (lf 12101460473106039095364) (lf 1035947767908483124) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 8523735143) (lf 747674513084563468) (lf 8523735143) (lf 8523735143)) (node (lf 3359103) (lf 936849888569327652) (lf 3359103) (lf 3359103)))) (node (node (node (lf 221195) (lf 4295393291) (lf 221195) (lf 221195)) (node (lf 12685025445) (lf 9150404801462079504412) (lf 12685025445) (lf 12685025445)) (node (lf 1728659) (lf 8412634134196832010298) (lf 1728659) (lf 1728659)) (node (lf 2097340) (lf 972874285662797872) (lf 2097340) (lf 2097340))) (node (node (lf 5570224147) (lf 9328836680) (lf 5570224147) (lf 5570224147)) (node (lf 105015777091751) (lf 837769590141796392) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825364451359) (lf 112158642372680) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195179) (lf 7453178237092054122508) (lf 3195179) (lf 3195179))) (node (node (lf 51129505521691) (lf 136347898544139) (lf 51129505521691) (lf 51129505521691)) (node (lf 1441187619047604256) (lf 981884780365135924) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 127558718603428) (lf 1026943868799320160) (lf 127558718603428) (lf 127558718603428)) (node (lf 3277151) (lf 936849887629803542) (lf 3277151) (lf 3277151))) (node (node (lf 123156108132496) (lf 112155286896664) (lf 123156108132496) (lf 123156108132496)) (node (lf 14698537163) (lf 8043618185729653817398) (lf 14698537163) (lf 14698537163)) (node (lf 958547) (lf 936830095480979476) (lf 958547) (lf 958547)) (node (lf 85763786211339) (lf 8191327237512327004198) (lf 85763786211339) (lf 85763786211339))))) (node (node (node (node (lf 1597573) (lf 136347495104523) (lf 1071964475802632260) (lf 1597573)) (node (lf 29139809902627) (lf 1026940568519524376) (lf 29139809902627) (lf 29139809902627)) (node (lf 114362968260804) (lf 1116992771199664182) (lf 114362968260804) (lf 114362968260804)) (node (lf 958565) (lf 101165405634586) (lf 958565) (lf 958565))) (node (node (lf 7526974222789667537028) (lf 837769590141796363) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702699) (lf 918820090991411228) (lf 11879702699) (lf 11879702699)) (node (lf 1777753) (lf 9150620990736868098106) (lf 1777753) (lf 1777753)) (node (lf 3244301) (lf 936856483760046148) (lf 3244301) (lf 3244301))) (node (node (lf 1237015) (lf 1026932874555457612) (lf 1237015) (lf 1237015)) (node (lf 2031801) (lf 119852807749672) (lf 2031801) (lf 2031801)) (node (lf 53332287299617) (lf 126452293746760) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522875) (lf 7305766414088694906892) (lf 3522875) (lf 3522875))) (node (node (lf 846764701413228684) (lf 5771690008) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 55530505183301) (lf 123151745286196) (lf 55530505183301) (lf 55530505183301)) (node (lf 127008828350631) (lf 999876090942701580) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375473) (lf 936849887898239002) (lf 3375473) (lf 3375473)))) (node (node (node (lf 2483200005) (lf 981870486713761803) (lf 1044953873557159998) (lf 2483200005)) (node (lf 127005338427555) (lf 85766739132444) (lf 127005338427555) (lf 127005338427555)) (node (lf 16040730831) (lf 8486484158687564480566) (lf 16040730831) (lf 16040730831)) (node (lf 136356019617974) (lf 999887087334047776) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1695879) (lf 102260353220619) (lf 1695879) (lf 1695879)) (node (lf 3288670225) (lf 1035913683047989276) (lf 3288670225) (lf 3288670225)) (node (lf 51133398278171) (lf 112158642372672) (lf 51133398278171) (lf 51133398278171)) (node (lf 3408153) (lf 1071975467697684568) (lf 3408153) (lf 3408153))) (node (node (lf 48929945346069) (lf 9060728918) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685107357) (lf 1026932871938015272) (lf 12685107357) (lf 12685107357)) (node (lf 1153045214564909264) (lf 8486529206778466173004) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3457353) (lf 7674521155976508391444) (lf 3457353) (lf 3457353))) (node (node (lf 12819112095) (lf 126450682724376) (lf 12819112095) (lf 12819112095)) (node (lf 98531217785703672605851654) (lf 1026932871938015284) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040878251) (lf 972885279906660420) (lf 16040878251) (lf 16040878251)) (node (lf 3473785) (lf 7969849211738563002400) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1122439) (lf 9060401192) (lf 1122439) (lf 1122439)) (node (lf 1433771) (lf 1008892084880834588) (lf 1433771) (lf 1433771)) (node (lf 123709085556881) (lf 1035930175722225722) (lf 123709085556881) (lf 123709085556881)) (node (lf 1153058410315186360) (lf 891803994811842598) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14026940557) (lf 119856096297024) (lf 14026940557) (lf 14026940557)) (node (lf 1387172460461703204) (lf 100059182432296) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6241869853) (lf 1035953265466703936) (lf 6241869853) (lf 6241869853)) (node (lf 3326241) (lf 8191020978444014092300) (lf 3326241) (lf 3326241))) (node (node (lf 120409073885339) (lf 1117015860944044043) (lf 120409073885339) (lf 120409073885339)) (node (lf 96114251522628260181950494) (lf 1117015860944044072) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1876069) (lf 136347898544214) (lf 1876069) (lf 1876069)) (node (lf 3408215) (lf 7969930269934786052116) (lf 3408215) (lf 3408215))) (node (node (lf 53330676293661) (lf 1035930175722176536) (lf 53330676293661) (lf 53330676293661)) (node (lf 1663051) (lf 1035951066443415604) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 972854494453497868) (lf 16040911023) (lf 16040911023)) (node (lf 3473791) (lf 828759099599880230) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1269899) (lf 9328721972) (lf 1269899) (lf 1269899)) (node (lf 103365905563812) (lf 7527109337371195686940) (lf 103365905563812) (lf 103365905563812)) (node (lf 14564352149) (lf 1008908577555529786) (lf 14564352149) (lf 14564352149)) (node (lf 14093884496544902398014) (lf 107764488667204) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12013707411) (lf 123154631229512) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 981884780365135912) (lf 135802102669479) (lf 135802102669479)) (node (lf 105785658228184424664121374) (lf 126450683002952) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178801) (lf 8781343810401557757964) (lf 3178801) (lf 3178801))) (node (node (lf 51129505521685) (lf 837755296490422296) (lf 51129505521685) (lf 51129505521685)) (node (lf 5033746499) (lf 1116992771199516724) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 1035953267077333092) (lf 1892455) (lf 1892455)) (node (lf 3408225) (lf 7969885235038023893014) (lf 3408225) (lf 3408225))) (node (node (lf 3422855203) (lf 125351037042712) (lf 3422855203) (lf 3422855203)) (node (lf 44535388921925) (lf 9150422830154240180278) (lf 44535388921925) (lf 44535388921925)) (node (lf 974931) (lf 693636815114158102) (lf 974931) (lf 974931)) (node (lf 3489857543) (lf 972878686393663536) (lf 3489857543) (lf 3489857543)))))) (node (node (node (node (node (lf 548871) (lf 9060286488) (lf 8191327243009885143088) (lf 548871)) (node (lf 11208532131) (lf 1008918473160097816) (lf 11208532131) (lf 11208532131)) (node (lf 44535388872717) (lf 1008906378532094006) (lf 44535388872717) (lf 44535388872717)) (node (lf 811059) (lf 101165137199126) (lf 811059) (lf 811059))) (node (node (lf 81000833945388945089052676) (lf 119852807651339) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 9150422815860589019164) (lf 1433647) (lf 1433647)) (node (lf 118761350267028) (lf 8265123232001670463546) (lf 118761350267028) (lf 118761350267028)) (node (lf 3195139) (lf 15570763912) (lf 3195139) (lf 3195139))) (node (node (lf 12013756563) (lf 126453166161992) (lf 12013756563) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 102259413696552) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123160269373598) (lf 1035947767908483144) (lf 123160269373598) (lf 123160269373598)) (node (lf 3506485) (lf 828753600296828940) (lf 3506485) (lf 3506485))) (node (node (lf 10478164982626875768844) (lf 1008892084880637976) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 14161584323) (lf 102260353220660) (lf 14161584323) (lf 14161584323)) (node (lf 13208400242012121219110) (lf 82472499847190) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3539297) (lf 6125039693076896153626) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1204363) (lf 85765396856839) (lf 972891881070067792) (lf 1204363)) (node (lf 10773132748219717271556) (lf 1035951066443415576) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 5436465227) (lf 8412634131997808754742) (lf 5436465227) (lf 5436465227)) (node (lf 8121147479) (lf 127553684701210) (lf 8121147479) (lf 8121147479))) (node (node (lf 81605370723245044590002182) (lf 981884780365135883) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 1035913683047874588) (lf 12819226795) (lf 12819226795)) (node (lf 48934106505241) (lf 119852807815232) (lf 48934106505241) (lf 48934106505241)) (node (lf 3244303) (lf 972886380290703430) (lf 3244303) (lf 3244303))) (node (node (lf 47832447049751) (lf 1117004867103031372) (lf 47832447049751) (lf 47832447049751)) (node (lf 11585104749883086422042) (lf 112155286896680) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12986944727638820388896) (lf 1035940071327055948) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3408193) (lf 7674737324360576057356) (lf 3408193) (lf 3408193))) (node (node (lf 2214846487) (lf 136347495235608) (lf 2214846487) (lf 2214846487)) (node (lf 15369609413) (lf 112155286896692) (lf 15369609413) (lf 15369609413)) (node (lf 9076843046387410583718) (lf 909809595953266710) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3506545) (lf 8191291202118238208026) (lf 3506545) (lf 3506545)))) (node (node (node (lf 13221568645) (lf 1026906483658555403) (lf 1044957172494745668) (lf 13221568645)) (node (lf 1035927981061849222) (lf 1026906483658653724) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714439) (lf 9150611981338590085174) (lf 16040714439) (lf 16040714439)) (node (lf 206716307144792) (lf 101166076723236) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1187857) (lf 1116994970222805003) (lf 1187857) (lf 1187857)) (node (lf 3691421747) (lf 8486484144393913319452) (lf 3691421747) (lf 3691421747)) (node (lf 104576584816600607743361050) (lf 136347495612480) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3277083) (lf 5903624713299868942348) (lf 3277083) (lf 3277083))) (node (node (lf 1261056276323049492) (lf 1026940568519524363) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 35738356244511) (lf 123151745466408) (lf 35738356244511) (lf 35738356244511)) (node (lf 6913040483) (lf 1026940568519524438) (lf 6913040483) (lf 6913040483)) (node (lf 3342667) (lf 7969714097152671875092) (lf 3342667) (lf 3342667))) (node (node (lf 12819095703) (lf 100060390408216) (lf 12819095703) (lf 12819095703)) (node (lf 126457193447558) (lf 123151745466420) (lf 126457193447558) (lf 126457193447558)) (node (lf 15973564586) (lf 972891876976427088) (lf 15973564586) (lf 15973564586)) (node (lf 3375485) (lf 8191291205416773091360) (lf 3375485) (lf 3375485)))) (node (node (node (lf 79174032212100) (lf 136348502523944) (lf 79174032212100) (lf 79174032212100)) (node (lf 12550791339) (lf 6863008536317934354460) (lf 12550791339) (lf 12550791339)) (node (lf 123159329751184) (lf 981886979388538938) (lf 123159329751184) (lf 123159329751184)) (node (lf 1007707) (lf 101166479376426) (lf 1007707) (lf 1007707))) (node (node (lf 14027071633) (lf 136347495432203) (lf 14027071633) (lf 14027071633)) (node (lf 30239992635415) (lf 5771788328) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332690034775) (lf 136347898544192) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260711) (lf 7453160222693544607756) (lf 3260711) (lf 3260711))) (node (node (lf 8043492070650799079562) (lf 1117018060974129252) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015844192414) (lf 126452293746728) (lf 105015844192414) (lf 105015844192414)) (node (lf 107598678076771388835266596) (lf 8486529214475047567450) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391835) (lf 7010456384819777716246) (lf 3391835) (lf 3391835))) (node (node (lf 87046201075363972919820304) (lf 5771886616) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12175256455500754599946) (lf 125352782102580) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7315529777) (lf 738671711876317204) (lf 7315529777) (lf 7315529777)) (node (lf 102263641554955) (lf 936849888703545382) (lf 102263641554955) (lf 102263641554955))))) (node (node (node (node (lf 548883) (lf 119856096296984) (lf 972881985465417790) (lf 548883)) (node (lf 11476983971) (lf 119852807929880) (lf 11476983971) (lf 11476983971)) (node (lf 100344827939109294114947084) (lf 100064014368822) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2023635) (lf 909809597228335126) (lf 2023635) (lf 2023635))) (node (node (lf 10537279629) (lf 125351036878859) (lf 10537279629) (lf 10537279629)) (node (lf 7449485359) (lf 85767678853148) (lf 7449485359) (lf 7449485359)) (node (lf 52232775720983) (lf 8412724206189379584058) (lf 52232775720983) (lf 52232775720983)) (node (lf 3449251) (lf 936853185225162814) (lf 3449251) (lf 3449251))) (node (node (lf 29138736029715) (lf 9060728904) (lf 29138736029715) (lf 29138736029715)) (node (lf 9076653869361651826838) (lf 1008908577555300392) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843297) (lf 1035951066443415624) (lf 1843297) (lf 1843297)) (node (lf 3424567) (lf 7305676342096147333132) (lf 3424567) (lf 3424567))) (node (node (lf 86322065875085) (lf 85770362912792) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235342531) (lf 1035930175722176564) (lf 15235342531) (lf 15235342531)) (node (lf 128108608643239) (lf 108860778913862) (lf 128108608643239) (lf 128108608643239)) (node (lf 3457381) (lf 7674566195271317061658) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1597587) (lf 819740903416971292) (lf 127557845844056) (lf 1597587)) (node (lf 125355399856260) (lf 1117018059967332376) (lf 125355399856260) (lf 125355399856260)) (node (lf 6375989323) (lf 981884780365398070) (lf 6375989323) (lf 6375989323)) (node (lf 8523800631) (lf 101165808287776) (lf 8523800631) (lf 8523800631))) (node (node (lf 1433745) (lf 1116992771199516683) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 8265060165114212745244) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769369) (lf 136347495497792) (lf 66526963769369) (lf 66526963769369)) (node (lf 3457297) (lf 972888579313958986) (lf 3457297) (lf 3457297))) (node (node (lf 84023517546408279781031942) (lf 123154362794070) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015911276699) (lf 125351037042728) (lf 105015911276699) (lf 105015911276699)) (node (lf 141302345490641) (lf 8412697194487219961932) (lf 141302345490641) (lf 141302345490641)) (node (lf 3522881) (lf 1044946173620207628) (lf 3522881) (lf 3522881))) (node (node (lf 4228112411) (lf 4295393304) (lf 4228112411) (lf 4228112411)) (node (lf 1026932878448541828) (lf 125351037042740) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136355080093924) (lf 909815093511405600) (lf 136355080093924) (lf 136355080093924)) (node (lf 3424627) (lf 1044931881311010848) (lf 3424627) (lf 3424627)))) (node (node (node (lf 11074183301) (lf 85770967695388) (lf 1044957172897398858) (lf 11074183301)) (node (lf 1333091880732508196) (lf 819740897712701468) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 6510223439) (lf 1116992771602710582) (lf 6510223439) (lf 6510223439)) (node (lf 136905775456473) (lf 972867688593031204) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3288604689) (lf 9060286528) (lf 3288604689) (lf 3288604689)) (node (lf 3959840803) (lf 8486511165991677591580) (lf 3959840803) (lf 3959840803)) (node (lf 120410684874907) (lf 1035947767908483136) (lf 120410684874907) (lf 120410684874907)) (node (lf 3473693) (lf 6493920523659648335884) (lf 3473693) (lf 3473693))) (node (node (lf 85231410240267290920763402) (lf 1117012563684425818) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823350956079) (lf 8456421416) (lf 69823350956079) (lf 69823350956079)) (node (lf 15369789635) (lf 1117015860944044118) (lf 15369789635) (lf 15369789635)) (node (lf 3457357) (lf 7674593213570546450452) (lf 3457357) (lf 3457357))) (node (node (lf 53328528793629) (lf 102258876825624) (lf 53328528793629) (lf 53328528793629)) (node (lf 48933166964805) (lf 8456421428) (lf 48933166964805) (lf 48933166964805)) (node (lf 893005) (lf 675616919046504460) (lf 893005) (lf 893005)) (node (lf 3473789) (lf 1044957170078826528) (lf 3473789) (lf 3473789)))) (node (node (node (lf 9664798852) (lf 9329164328) (lf 9664798852) (lf 9664798852)) (node (lf 12684976293) (lf 8043600157037493141532) (lf 12684976293) (lf 12684976293)) (node (lf 5839151171) (lf 1116994970222919738) (lf 5839151171) (lf 5839151171)) (node (lf 893021) (lf 882802293115224112) (lf 893021) (lf 893021))) (node (node (lf 1812111379) (lf 5771952135) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578646) (lf 126450682724392) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825498701903) (lf 1026932871938015304) (lf 69825498701903) (lf 69825498701903)) (node (lf 3424553) (lf 6272586616372495335436) (lf 3424553) (lf 3424553))) (node (node (lf 1286173) (lf 1117019159478976523) (lf 1286173) (lf 1286173)) (node (lf 175926223028272) (lf 100060390408244) (lf 175926223028272) (lf 175926223028272)) (node (lf 125909316706469) (lf 1035947769519194202) (lf 125909316706469) (lf 125909316706469)) (node (lf 3539291) (lf 828753600967917590) (lf 3539291) (lf 3539291))) (node (node (lf 88521290514576) (lf 126450682822680) (lf 88521290514576) (lf 88521290514576)) (node (lf 13758980291) (lf 837769591081353270) (lf 13758980291) (lf 13758980291)) (node (lf 202317387923504) (lf 882786899952435220) (lf 202317387923504) (lf 202317387923504)) (node (lf 136348502523915) (lf 1071957877524906022) (lf 136348502523915) (lf 136348502523915))))) (node (node (node (node (lf 1138821) (lf 126452897726488) (lf 936856486981271620) (lf 1138821)) (node (lf 15235113123) (lf 136347495612440) (lf 15235113123) (lf 15235113123)) (node (lf 114912724082829) (lf 1008906378532159542) (lf 114912724082829) (lf 114912724082829)) (node (lf 1728691) (lf 127553416265750) (lf 1728691) (lf 1728691))) (node (node (lf 112710479093893) (lf 136348770959412) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228243495) (lf 1035913683047809052) (lf 4228243495) (lf 4228243495)) (node (lf 65426780905495) (lf 8486529196882861523002) (lf 65426780905495) (lf 65426780905495)) (node (lf 3383707) (lf 1071961174046523454) (lf 3383707) (lf 3383707))) (node (node (lf 10537312403) (lf 981896874993221643) (lf 10537312403) (lf 10537312403)) (node (lf 16644513974) (lf 4832362536) (lf 16644513974) (lf 16644513974)) (node (lf 53332690018337) (lf 1117018059967332424) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440955) (lf 8781415867995595816972) (lf 3440955) (lf 3440955))) (node (node (lf 103914654638221) (lf 4295295000) (lf 103914654638221) (lf 103914654638221)) (node (lf 1613893) (lf 112155286831156) (lf 1613893) (lf 1613893)) (node (lf 135805324288199) (lf 118756383613016) (lf 135805324288199) (lf 135805324288199)) (node (lf 3424615) (lf 7010528444612839030810) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1409392645) (lf 918820090991050763) (lf 7969930293024530235454) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 85765396955164) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027448523) (lf 100064014549046) (lf 14027448523) (lf 14027448523)) (node (lf 16712130791) (lf 909815094786474016) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695883) (lf 102259413696523) (lf 1695883) (lf 1695883)) (node (lf 4362477615) (lf 981870486714236956) (lf 4362477615) (lf 4362477615)) (node (lf 16644833497) (lf 1008918473160097856) (lf 16644833497) (lf 16644833497)) (node (lf 3227927) (lf 127557308579920) (lf 3227927) (lf 3227927))) (node (node (lf 100066162565254) (lf 126453166162006) (lf 100066162565254) (lf 100066162565254)) (node (lf 855787295844155546) (lf 112155958018088) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123709622460577) (lf 8412724216084984234060) (lf 123709622460577) (lf 123709622460577)) (node (lf 3342663) (lf 1044949472155140108) (lf 3342663) (lf 3342663))) (node (node (lf 6375858207) (lf 119852807651352) (lf 6375858207) (lf 6375858207)) (node (lf 56630151028807) (lf 112155958018100) (lf 56630151028807) (lf 56630151028807)) (node (lf 16644907238) (lf 118759604838488) (lf 16644907238) (lf 16644907238)) (node (lf 3408249) (lf 999900283084193824) (lf 3408249) (lf 3408249)))) (node (node (node (lf 188423) (lf 9060286504) (lf 1044957173836922968) (lf 188423)) (node (lf 1400875) (lf 918820090991247388) (lf 1400875) (lf 1400875)) (node (lf 6510223433) (lf 981886979388473402) (lf 6510223433) (lf 6510223433)) (node (lf 141303956054201) (lf 101166210940966) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 9731940489) (lf 5771886603) (lf 9731940489) (lf 9731940489)) (node (lf 12550824099) (lf 1026906485403975708) (lf 12550824099) (lf 12550824099)) (node (lf 120410617757850) (lf 1035951066443415616) (lf 120410617757850) (lf 120410617757850)) (node (lf 3211553) (lf 7453151215494289850380) (lf 3211553) (lf 3211553))) (node (node (lf 120407194837147) (lf 1026943867054456843) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823216705567) (lf 119855223881768) (lf 69823216705567) (lf 69823216705567)) (node (lf 15504007331) (lf 125352782102614) (lf 15504007331) (lf 15504007331)) (node (lf 3244369) (lf 127555698065428) (lf 3244369) (lf 3244369))) (node (node (lf 53328528777241) (lf 981886979388424216) (lf 53328528777241) (lf 53328528777241)) (node (lf 1477224663142154308) (lf 1117012562409111604) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 8523735119) (lf 882782501905924108) (lf 8523735119) (lf 8523735119)) (node (lf 3383707) (lf 972878685588357156) (lf 3383707) (lf 3383707)))) (node (node (node (lf 352267) (lf 4832264199) (lf 352267) (lf 352267)) (node (lf 11879620749) (lf 819740902544556060) (lf 11879620749) (lf 11879620749)) (node (lf 14698569923) (lf 8486421110491804434490) (lf 14698569923) (lf 14698569923)) (node (lf 69826438225983) (lf 127555161096240) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 3422773267) (lf 119852807815179) (lf 3422773267) (lf 3422773267)) (node (lf 105015777091735) (lf 100059853537320) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825364418639) (lf 119852807929928) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244331) (lf 7969687071156861091852) (lf 3244331) (lf 3244331))) (node (node (lf 15944730714125) (lf 136348771008632) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926222913568) (lf 1008906378532012084) (lf 175926222913568) (lf 175926222913568)) (node (lf 1044961022799544484) (lf 1035951068054077536) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3318163) (lf 972878684648833046) (lf 3318163) (lf 3318163))) (node (node (lf 123156108116112) (lf 5771952152) (lf 123156108116112) (lf 123156108116112)) (node (lf 14698504387) (lf 8264979114614571089974) (lf 14698504387) (lf 14698504387)) (node (lf 958515) (lf 972858892500008980) (lf 958515) (lf 958515)) (node (lf 2684551175) (lf 855785096081817648) (lf 2684551175) (lf 2684551175))))) (node (node (node (node (lf 1138823) (lf 136348770959384) (lf 936857586492899398) (lf 1138823)) (node (lf 55528894275619) (lf 1035947767908483096) (lf 55528894275619) (lf 55528894275619)) (node (lf 936861435992506508) (lf 100064014434358) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 958517) (lf 882790198487318554) (lf 958517) (lf 958517))) (node (node (lf 139275) (lf 100059853537291) (lf 139275) (lf 139275)) (node (lf 11879702695) (lf 85767678918684) (lf 11879702695) (lf 11879702695)) (node (lf 53332287348809) (lf 1035930177333149754) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260685) (lf 972885280779075652) (lf 3260685) (lf 3260685))) (node (node (lf 47830433718291) (lf 1035940071326973963) (lf 47830433718291) (lf 47830433718291)) (node (lf 1531963) (lf 123151745286184) (lf 1531963) (lf 1531963)) (node (lf 12986944728738600517712) (lf 136347898544200) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3277119) (lf 7453340366678639755276) (lf 3277119) (lf 3277119))) (node (node (lf 846763051944411276) (lf 119852807553048) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 55530505150469) (lf 125351036977204) (lf 55530505150469) (lf 55530505150469)) (node (lf 135805189808295) (lf 909808496441638932) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408241) (lf 7674701303260138422298) (lf 3408241) (lf 3408241)))) (node (node (node (lf 4630683653) (lf 981870490002604060) (lf 1044957172092092478) (lf 4630683653)) (node (lf 127005875298467) (lf 918820090991149084) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893198023) (lf 9150566945342316298294) (lf 13893198023) (lf 13893198023)) (node (lf 2039929) (lf 127554087354400) (lf 2039929) (lf 2039929))) (node (node (lf 1433759) (lf 981886979388424203) (lf 1433759) (lf 1433759)) (node (lf 4362477585) (lf 1116978477548617756) (lf 4362477585) (lf 4362477585)) (node (lf 52232909840411) (lf 119852807929920) (lf 52232909840411) (lf 52232909840411)) (node (lf 3424537) (lf 127558248104030) (lf 3424537) (lf 3424537))) (node (node (lf 48930482233367) (lf 8456421387) (lf 48930482233367) (lf 48930482233367)) (node (lf 1548445) (lf 1035940071326973992) (lf 1548445) (lf 1548445)) (node (lf 1013431976446263456) (lf 9150611993433217990732) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3490121) (lf 828747003763834900) (lf 3490121) (lf 3490121))) (node (node (lf 14966595743) (lf 136347495333912) (lf 14966595743) (lf 14966595743)) (node (lf 98531217821735768226848774) (lf 1035940071326974004) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16040681643) (lf 936857581996605510) (lf 16040681643) (lf 16040681643)) (node (lf 3506553) (lf 8191210140623480274976) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1237127) (lf 119852807553035) (lf 1237127) (lf 1237127)) (node (lf 12550758563) (lf 1026906483658752028) (lf 12550758563) (lf 12550758563)) (node (lf 123159329751244) (lf 1116994970222854202) (lf 123159329751244) (lf 123159329751244)) (node (lf 1153058410315055288) (lf 936839991085629478) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10805715081) (lf 123151745286155) (lf 10805715081) (lf 10805715081)) (node (lf 1387172460461703188) (lf 102258474123304) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6510321741) (lf 1117018059967332416) (lf 6510321741) (lf 6510321741)) (node (lf 3195173) (lf 1044916486805815308) (lf 3195173) (lf 3195173))) (node (node (lf 120407194820755) (lf 123154363039840) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015911309487) (lf 123153758814248) (lf 105015911309487) (lf 105015911309487)) (node (lf 59930162520133) (lf 8412724223781565628506) (lf 59930162520133) (lf 59930162520133)) (node (lf 3424599) (lf 1044949472692011028) (lf 3424599) (lf 3424599))) (node (node (lf 35736342700049) (lf 1116994970222805016) (lf 35736342700049) (lf 35736342700049)) (node (lf 50033081294923) (lf 1117015860944044084) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407076245678) (lf 127552745177100) (lf 131407076245678) (lf 131407076245678)) (node (lf 3506559) (lf 855785095410728998) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1400971) (lf 112155286732811) (lf 1400971) (lf 1400971)) (node (lf 96768433094796) (lf 8043618171436002656284) (lf 96768433094796) (lf 96768433094796)) (node (lf 14161584277) (lf 1026922976333447226) (lf 14161584277) (lf 14161584277)) (node (lf 14093884496544365527102) (lf 108864000294982) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14161191059) (lf 125351037042699) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669463) (lf 1026920777309929512) (lf 135802102669463) (lf 135802102669463)) (node (lf 123710025195727) (lf 136347495612488) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375413) (lf 6272613637970259607564) (lf 3375413) (lf 3375413))) (node (node (lf 10477894764999764770828) (lf 85766202163224) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 5570617411) (lf 100064014286900) (lf 5570617411) (lf 5570617411)) (node (lf 56631493189671) (lf 1117018060370149476) (lf 56631493189671) (lf 56631493189671)) (node (lf 3440993) (lf 1044943975268007958) (lf 3440993) (lf 3440993))) (node (node (lf 2886000675) (lf 126450682888216) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921869) (lf 837769594705231926) (lf 44535388921869) (lf 44535388921869)) (node (lf 974899) (lf 720658412878430230) (lf 974899) (lf 974899)) (node (lf 3489857547) (lf 127555698294832) (lf 3489857547) (lf 3489857547)))))))
set_option maxRecDepth 524288 in
private def p36088 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf22852c38b214947260238770a0c70184831413180be04c20a7c07501de05c40a751c78ab200ca8e2c41b08c50f2e03183caa38706fc28651c18cb212da8dfc52d237b06fc285517983e2142a363d1790d8d1dde07384628e431ddc39047478e461d1a361c7c30d8546ee03980cb007202128dcc0ed027604a28dbc283236b036c16151b380fa07148d451b181f600ca8d7c0ad016214328d6c045212d1aa622285aa814f1aa405346e78082017437351ab808a1dc28d4c0e908760312032c023003601928a0d1410111469e533834d14f101be023806ea34b0a8c16151a38f521cc439783768e871f143a151a180fe0a740625131814e44c4095519f80c20a7c062519d81620b0a356c6ad014d1a8e35180a6a3371bf411b47ad8f961eb4305519986922bd28cbc04f02351c7e3cd871ea257004c053912b0d0d1bee3bb86faa32b03e48c8413580be04d28c9c0c308cd464602f81c90265463602f80f92319463e1048280a31b06ec09947378e461cda8a0d141014d1a9635280a6a31745bc1bb518989b211b427384c2a30f139c6ba512780c2449a8c2c1c305420da28bbc0bf22ed459630d9164a3070d241b7518184fa0a0c8bfc0db22e545f63ec87158f961c528bdc6b70db145e63cd86f8a2ef02b4161509580ba010c84a51758cb20c72350c7590e461a821e1c06308720e0c1e15173853e0b0a8b8c62309d21c428b7c7b90e5145b6321916b8ce21edc3e587c8a2d30e9c2bc46f18f4a1bc28b3c05f01f204d2893c29f224d45963118642a2c71f643b3c7cb0ecd45862d68574a2bf0aec1b747b98f761ee2355c6ab014d1d863b087850fbd457630f813b05bd440630f82c905bd1c4e88087128cfb18b4276867ca2b70b2416e5159859a0d4c19147d58fae1f5488651578c360b2419187130fae1ed43215155887a03128a7c61f229d44a602f81c72251453e164914e8deb0964053912b0de9454e022806a8dcb1ecc372413780be04da8a8c057014e44c4097514f85ba43b4191514d8fae1c4a8a5c61f05ba442c321514980861dc234dc7c50d3541fe305867120fe1eaa8a3c6970cf945168388788a27b01dc02c81ff227a096437191438f8a1bd28a0c6a30f861a62353c6a7014d44fe05383bd0d4e1cce3d98732a27b07fc11b513b81e244ba89cc045212544de0409135886e0312899d131014d44be89780a68d6f1ecc35b51318d6e1ecc353512f8d5242cc094512d8f361b1a362c7c50d8944ae3e286a48dd31b540f2416980fa05a2373c0d700c904c607c81308d731ae43cd86e68d631f14358468b8d161ba2894c2f702611bf637480a70d161aaa0b6c07d020205b2160c2c1014e1bf43e186a2a24f081c12151258fba1e8e2f586918d221e8a891c6230cf644868398640a23f018c1c183c680cf011c033511d8cf61a5e3ea86970f8f1f1c338511b80fa05b288cc4450a1941d6311907486cf111429e436586ce02fc1b2511781820da2388c4ab08ae431a34ac6950e2143b68768712842308441098618a22b13840eb8520a227024421251118c4a1902887c14d0301443631190f0a1b7436c389510b8f6e1c063e587008d1f1ee4347872906dd4426158836ea20f18c41dc8498a20b11c424250f5839643dc1b445238ce2148c87a87c88d271e0c349872d06e1440e8538032a2031a5c39250ff8c5e19f287ec1e106e143ee1b882ef21f31c94385c7d70e1543de061850aa1eb1f2c3be50f383ba0dc2878c6650cf91c0e38183710d1e1ca2877c7d521db1f5c37f50eb85be42a633890a90e0543a609282eea1cf0b1c11982ec8f5f1ebc30547658eca1f5c36450e5820e1862360c6930d81438e1dc8e7ea1c31db43c2871aa1bf1f5c3b250dd8eca436e3eb87b4a1b31a3c38782ee8eb71f5c3ad50d78d9a43563dd8702a1a702440f6819ca1a318d425181250935433e30690cd896a1a0432d50cb87e21072864c6650cf217a43ea87d70f39431e32084698a3e1ee43dd877e88bf117c0588468a18b18bc1a682ec8417082c104833880d7017403550c381fa046a844c38b2111430607c811aa17f1a0433150bd823600b411750bb8d0216e285cc33b067107c605880c103e142de1e88eaaa16b018c1e150b38f361ae2858c58d0b2e1862857c0b7017a00ca856c5cd0c3a15a4855c6710f1a42a63dd87cca14f082c1068618a14b018c21f83c2a147112406250a1837e141284fc6370cc1427627485228ee3037c84941f78f861dc20f9c1f7015a07ca84dc531213310ec233509780ba42560708068a1270174034509181ca0b0a847c2a30bbd4226040843f07f114ee29d86748a5f14bc33a450781020e1484443c580c60e0c1e245038a0e0304281508d8872119a845c1bf0a6210ec284406780ba038c0335089882a10dc1fc508788720f0a842c67106de1f243e58726a1070cfc33a5081898219c43b2907f8fae1f1a83ec61b0c86158c3db878b8f961e2a83dc4d9098541e607f8109033541de30d86230cca16ac2e990758c8619ec839c7b520e31f5c3ea46458c36189c2548644a0df04240b3506d8c3612ac323506b8c3618a4322506988e611d401950678c3619142ff82dca0cb19a416683430641418e10782a50495418626c866709ce11b4260505b893e114482d505f8b9e137c20446418c36190282ec45308ae34e282dc3b907a9) (ReplayFast.packedGroup 6 0x1d403b88e30fda2314923c34906491fb63f6807100ea01cc03b925f04c621248f184dd248d102e94387b70816256438a817f2526136c271894b109211c491b8485118a0cf40ae86750a72066a949d2870f7225cc30d86652523173c357440ba50e1edc3b3874102fe102a947c15d033d49d6311854d07e2134493a85c2881701e4039928f24d212241cb83a7120a247c228840aa51f136426f894b123e4a362389289874e1222943d16512e549d62e984e50cf14976163834d05dd05fe4b9862324ba190c42487b700e6043403a86cb02fe238c0ea8818a4bb4a244a58471021a25cc311881911224a1c462833d02ba134c27289350c8a1edc3da870120e2497493a90f0a51304344b9807500f2206444892890f6e1c043b382df0c124a2e26484f112694a263228934a50f48dc942c71725074354880528184c642e293fc4e509a549f6311861b0cca45b293dc7b90c8549e62a685c2a46f01d403b9236a4ef023c0ce525d858a497293ac341066949ce1f884d0a4e31b443e4526f8efa147a936c15d09a549ae2a88032898b13a4262526980ea01e42358471098e252a933c609064d49963118640a4c70a9c1b4526188aa103e2e7840ea4bf153404d867304c617241418eef07de08b411581590065497616f8890a4b7046424452598aa2153c019522f89c248ba92bc47109a149560ae925388e2134a91cc07500ee0cec91c5251a2de0dc2927c1ed03d60312926c33b0ce9492e1a08370a493098c2e2524787e2252a922c76d098d490e33885f90c8149063e382c9229a0c9a91fc33d118948f61318332a4771d3c3b55239918a48de448923585920c9a918c07900e648c2919d16b0c8148c622a840ea45f01d4039922d83ba060a915d1890ed21ee43204e9780f603640624e79809a0272736c04f045d0a6e74b8e6d053639e2914c5530b853a5e147828d1d2d0106020809ca44f07040808164a44b132c837522381c201ba910c1b305d204a290fc0fb037206240b2521d82ca05a408484d0a437030c23152198a7219d290bc1c70265471e2ad91c6a42b12e428252138876142a908c4b90a19483e23884d6871f0e3c1c68618a41b15f41e3520b88720f2a904c6e50469481e07482c2a40b10ac351520380be071c0625201805a046a8ffc019212547f62a68572a3e70da41b5833d23e547ee26c86aea3f302fc0f751f781d2118a8fac36b23e70b4419c51f18396428a370c1fb04b21b8411451ef8bbe47b62a985c8a3d70794043869b0dad47a62249158a3cf11141e550a3855e428a8f2c4450791478e2a685c8a3c3154c2d351df8706477622290b4a3b70b2419051d9880e021a8ebc2dd0e021c9c1b751d58cb216e28e9c4d70a19474605780ad06d109ee13d8674a39f0e0c85a51cd85ca0c528e5c031075d45ee28b848f03ca45ec09551b9892a04ba374c6a30dd1466e0b7811aa2b30abc2ef46b38d6607928abc1cb0a0904560b78114a29f0de41de51478b9a1d2a8a0c2af06d11ace35986d8a27b071c09b46b38d660452891c67107131cbc1b8438787120e1c30c50ff855e0daa370c6e10ded42f60219092a0f71f243c1851ea0eb039c230505f8ea21f223ebc0f902650c3e32c85b6860f0c1c308830e8fa701cc8a047d180b2466a3e7c665228d1f3631491568f97199483a47c5809e42f23e1c1a7237101a603180688f770a4489e47b38cd2453a3d8c66922b11ebe33291228f4b199487f44c98cce1322262c6670989130633384c08acb18742b245678c3a159a11ac05904690226039808884b301dc12c415180ea05421dec05b07790216039808487cb01e41f243bb80b60eea1e0c05b07810efe02d83be8473016411c423780b208da097c057025d04ae02b812a825b015c096412980ae04a21f1c07907c5021e0398086811701cc045479b88aa417a170c61f05c10b7e30f82de85c7187c17142dd8c3e0b721f3c07907cd190e30d86428cf3199433c43218cd20c82263c667098d130e33384c28f33199c83d43278cd20c9a192c66906490c8e33483228c8f186c323467b8cca19ea33fc6650cfd15a630e85688ac318742b045638c3a158a3cbc7bb0f5d1e363dd87968ebf1eec3af473b8f761cea387c7bb0e1d1bbe3dd86ee8d7f1eec35f47858f761e323a5c7cb0f611d063e5874a8d971f2c36546898f661a22370c7b30dc11ace3d986b28d471f0c35146858f861a12398c7c30e811cbe398872e8e3b1cc438e47098e621c22379c7310de51b4e39886d28f071e143c1476d8f0a1db23a8c7850ea11cfe3c2873e8da31e1436840d58f4a03523c9c7a50f311d3e3d2874e8e7b1e9439e478f8f4a1e3a346c7d70d191de63eb87928e471c8c3bc47598e461d623bac79b0ee91b6e3cd86da8d0f1f1434346df8f8a1b7a338c7d30ce11f263e886708f631f2433847ab8f9e19c2357c7cd0ce1182e3d8860a8d1b1eac30540d58d5e0352009c68d00251a2634480128d0f1a1c00946858d0a004a0a7c1a5029d456e30f915aa313199c8c4467d8cca19f2861c04f2185421e0319086a11b038c846509b81ce426a1fcc08107f1090e030824284970184125424780c2091a122c0610489092603082488273017c09c406d80ba01b204ec07b013904ce02f8132a0df01f4837416780fa059a0b2c07d02c905ae03e816a878f018c1e343c980c6)) (q (ReplayFast.packedGroup 6 0x4e0e4088807093e20329c0c06300be017475c8e1509223aa29bfc2bb11a94df624888f0a6f702f405c850aa6f33a0c09f8e06a6e302f405c850b26e14dd69ba8ded00be01749bbc13b1c0d4dd602e8e2ea6e7384409d8df4a6e301749a98eb4a6df02e405581f4a6db017c02e8e151c7a04ec6fc536b8baa19e29b4c34d0f4a4d9e1b793658e5e1f829b1c24d1ced24d619f8934a6c305740cd535f91f6201c0f088cea6bb02ec05582c2a6b7018c02e8e7e902f205c40383b910194d66031806126af152c2d35355802a008c1175353817a02ac23353518036090a9a7c5bf0b8216829a6c28b0fa143ee0d681af21f54d2e87c8370a693184c30b8218a68f041c07e819aa68b0cec19a5343838204ca9a0c04700d54cfe22383caa55b166c956533d818202c40fa533b8bb6154c2d0533988324cde1c283f88997132c88d53358422090a999c33d0ce94cc602b81b50d554cbe1c98618a65b03f400d811aa65702ac054838500a200ca097c1b3025d4ca61d6804f0af14c9e0c8840ca64b0cfc0ce81a101f6446a991c13306214c863db878b0ac11d963b28182a637174498d531f808601aa98ec6390b66196a98dc39d0ac14c662ff8642a62f11c4298853709a6487c8825315837a4a2a989c79f0bdd4c4613791e2a61f0fc4211530d8a9a09742e2530b8f561d3c209440ba1aa1e1420582dea613109429a8482a60f045c0d0530589b213a4260530389be417c3cd5301867e026c14052ff869a0dc28f6c08100fe47b297ec2b10bd542a630f90a8a5f71e143d052f9821a0b8297bc6af21aa0b7297ac4b50cbd4bce22985e8a5e3151c30e907ea5df020403e84d4a5db4a3429052eb8f6e190a974d0710cf54b9e2ef85ca9e8b174c33d4f3f9e8a3cfc0b98ed0a5cb1edc3809100a5c70b7c970c7090f82190296fc07b00fe0a0296ec56325b71e3c38252d9858e044c16f43e1858e0b7a1efc3df07c244aa96bc61b06a61f2a854d0a922b54b568f785c6a5a71edc380915aa2db186c8b652d18c6a43a2967c08100fa483a966c07b00fa0672965c58b0c314b263d586910bd14b1e3d5878f0ac14b1614080b501520b0a961c017005208ba48ec08100fe173c2e691e312394b06334874aa1b343643ed52bf8b9e1f2295dd2bb05dd4af638492b2a5771a543e052b988ce108295bc2c921d51e5e3cb87daa56b186c32087b70f161d2c3008562a5671f043214f0382ee3c0a958c2a5041e0912302c29f2559085e2fd86050931085610a82170c314abe3b3877d0a414ab6103824488cb142c05684648d0b01640fc8684a5570a5c0db86a6a553032c0678dd2a54f070c1988164a54b18ac33d52a381ca4a860de80c4a53f111c1e4506786e21c9c39487010f72419a94ec5cd11891f563ea87b4a5370ffc1fe8ed2a53317ac94bc6910f794a568b184c2a52712fc1f1528d8f061f22945c07f054e0312944c107223544c602b9130a507014c01952398aaa44ce31d861883f70a240fd825880cb030c0588065048925ce0e0810102711fb621f87ec825b069c899812c92df4354394495986a641ac83990f0926b026c0d048c58a8e158a424c7790f1120663c187de881b03ec0b2417fa4722314424817f12de25cc03a8073081a127425a8959126a206427681d7222a060c365877ca4732314424817f12de13844ac84b508192316462840c929717343e348e38c2615ca462c8c51296238c0bf896f247212d44ac523992e6127403a807909b213a426287670efa14840f08818918b05fc4b7833f0cea1a044ac88e3081a48e4462815d0cae01d423884d309ae2064220850b03c206fc7c5523992e601d403b8349064a1c743f0867d126942b61318eee9e670a9c1b5496588e2120a48fc4b52209241622485de9123037423247ed87160f2a206c90502fe25bc206868112b2115c48f8973090611c43f6894b126a1d9c26c84e9093e49ba206c675081a0434448491f881a04340bf896f123e1a0433a8891a4720cec38b88c52506224248fc959123e19d491c833f0e36212447186d1245d247e4ac891f074e25941cb890500ea01cc33988e308ae42b42708849013620640f084ad1e063ccc77b81b901ce07d2856c5cd12e6187433287c9215a1d2c368821b0f3e48bc2f78849056249a604d8284923f05fc4b7891f24d2137c271895910924a1e3409082a4d30e5c0398079123e173c208874f12e61994448925f8c3e1eaa91bc41508bd103620689049e6f1eac34885ee915b0b1c38482dc90cb07342a0440da20a252c4b9848508d61fb449a87690eda18b427886ef0ebe1f7c206849b21e2047430b860f0682206409288ad0622238c43282310576094a206c4a7103105fe0bf87b7250d102e303856082ff102c4b285cd0ece1d043c5817f12e6188c31f807900e610344ac87ed091212141cb849d0f361584320891f0a8a1ef434889050b5e115c2f485d30b86106420a8f36881b102c4b285cd02fe48dc48f87670e8201e403987ed09120e5c2068453120948de20589650b9a1d9c3c5817f12e601d403c87ed09120e5c2b089350a8a1814264894b07e217242e184d1055213fc2ef47ed92e601d403c846b08e24a2c4a544c989e21322205c17f250e1edc38a87670816247c3f6926925111fb63f68675246e212426e928d129548fe2388488a46f48dc91f47ed92e6) (q (ReplayFast.packedGroup 6 0x37ea6f4c3c10fa2018c030805d1cba37a472d83cd1fe2397a998c53726a54c9e9e99218a5c3152c2b951d58e7a206c3de86469fe314d47f84867892a20321e0c7d110ce017424083c1025a017c6f08495122602f4055805d08c6114c6fa48678fa212044334ff38e5e0dba737c6471271219e1d3886700ba37ec8ea87d0878339bc1e04e7383f208d2737c4810fa139362ea85849bd717541a692a49bcf12d418e4d978172008488d833d02cd363e38482e2925f135425f892a90cf1f4402e84811bd91fc673f83cf1cf91fa631386408fa304b4030805f00ba008c9ae87e9279e1f4443384310dfa1fc473a8eb31c263984069828b079a125474f87eb27724cc4727868b03f2093411a886b85ca0ba49d38e908fe3219c37e84e5091a1fc49c1486780c60174272805f1d4a3a9c7068eab0a2a123c49787f18a7a195449c84b110191fbe321910b05bd1fa6031805f00ba1fbc3f48e7f1c0e3a0c9a993c3004200549e8853a8fd34d4c3f7935d025a1394031805f00ba1fc43f48e751d4e384c21881b5092a219c02e87eb1b2a01847308d9700be384c0318ea700aa19d429d865511aa38ec49c893d057e0db417587ae90cf017475d87e9825a1fbc9ae8867264e21ac24687e890d7018c02e8eaa90cf018c02f805d10ce39c4706848f0fd1219e05580bd08c613943f8805d091a0f3c43387e91cdd219e01193b923991fc633993d30a811fbe9ae812d00c6017c02e8deb1be2378424a87e9a6fe21723e8c06300ba4f1c6f846fd80ba1bf41e88eb68dfb017475d45838176481a2bfc1ff0fa10dfe96d8568825b379c2c1837f00c6017c02e80231fe64b840968ea70afe3a947068eab07a63a649dc8e4b03f24f54340853326ba38d473880d1049a1fa422686fc8fd30174031935d1ce2363c43588670bca1f2a096c05d1fe6008c0968eb31d760f342148e9f2772393c9ea806100ba39840fc805f1c2602ec05c80550d0214cc9ae8e3b1cea069c068828b049a1bf4748836b05ca08d437286a70fde1fc42f287ae8dfb0a2c0d3805505d20db411a87e90df904b602e8ff300c2017c01183d1079e397c7088eb71d3a12449dc8e4d27aa1a04299935d1c7239cc09f824d10d6219c06780550c4645943da90710cf243c4219836d0fd204b29ebc7d522c94f562a1867527a7008400a93d1832a046a9e7c06300ba4f2673f8e8307a23a029e1d3cd1c5d4b8605e80ab25c2118a9dece2127630cec0b2538b9d560f3c75152e18b060dfc6f38ff325c24e2a1dbc28b03f21f4c04483b70d3a1b9411b53a3849a4d329c5c0bd0172120c238850ca64f017473b52e186fe160c6f38ff30a5e008400a932706fe160c6f38ff3082a4b82729c06100ba0a2c1448e52a64f0cf408d52e18a5e02e499380bd08fe474a7f9c0bd017602ac031805d00463ae475483d1079e3ad475f8ea127723fcc339920708c6473620d82849fe702e4055854103de065433a4de78b0601746f385291d0a45d475f4de786fe01746f38ff31d6a0f342408ea09fe70dfc2c1852b1fe319d46fcc021002a0cfc08d4df382ba0b4419a4de780ba018c73f8de3a2ea3aaa6c2d2e12201160e9de80bd017201742c1850b1d71360e2ff82de8b074ec49af858312b5259e38083e08b071294497457f80c601847f9938b1fe10dfe1bf83c180c601746f84381a20a14321bfc05d1bf20dfc9af9383096e37da1bfc05d00c237a402f8de11bda02f402a93c91bca069c9e68df70a5237d49ce93a308520f34068865906fe0ee4249849707020f0411c807300f201d46e68df31bc6133499c43c180ba01846f480bb01560a2c1618dea8473069c355868b04710e0602e8df71bda19646c280611bd2360c0fc82030402379c3c487b50ae2159432089668473473411c420184060804346437f80ba36140308de900be37846c180550fd624e4175837f052e0ba435391510e66003c07980f50782160c2bf93ce86ff01746c193c285d7160414c86a70e660f04007838106fe454417582e7279f190434687b4a79b04fc9e5c49110194f262968531278f37dc1e88df4a7871f2c49e47358e6a1ccc85986a7001204aa9d8c50f26be4ec49e153c58e0a1bc412853c3a6be115c05e80ab00ba119c25b8eb2a783152c2ba5363a6c639929dfc5b90b6e152c2bc53bda6be12da9ddc5470ac14ee62b88e6c8b531c0417145a58b5218342d24f87834e3e1a9dbc57126a94ed63118678a7670fc42e1412d85d20a5c09653b18956127c49c53af813610929d6c34922194eae19e8368a7530df41f153a7817602e41b553978f6e4e4638082dca6f7088c8ad52e5a5ca191a6e8cdd11bca37340b98de29ba337446e981771c3537460bd81711ba14dc605c80ab03ea4dd29afc0b9015601749b8937b272e19649af81f5274e0f3473e848126ea4e429d3c65926b54e963819100a6bf02e405581f526f64e5c32c805d26be38ba9d1c05d1bf54e5e05c80bd0a164e5a9d0c05f00ba385a9cfc05d1c7d4d8619e9360a73b018c02e8df1079a37ba9bac05d26e94e6e26c87cea7331734976539780ba3afa9bdd38326f64e4a9cac2bb1ce94e4e02e8eb8a723115c40851d7858e475a9c7c7010e4e4e3615d8376a717018c030805d07a239729c4c24d1ce94e1e96d82dca70b0d041885383a7064e1449784ad11e14e1625184a711f5) (ReplayFast.packedGroup 6 0x4841db420180ba0184715828b00e614a49b681b5086212548a882e505d24e9c7184129802600fc09481e980ba3adc9988e3e825300fc094850f096e04a4287812d0276053c0f2c86726bd04a6096813b102200fc24e814f00c6018425a880d102e206c24a84970b4a174c4108115a24219e2009c12d05ce04ec195812d05ce04ec22b87e301a2069c0a7806100ba0fec0f281291bbe399420c8eb106fa045473b8013007a09dc7284115827610a4076828b07020ee424b84930229004e0a7837d00ba0184732812d0276069c068845703ca377c3f1842901da015473b82771ca207e4009874707c9079601b8e5e82530e9c09682e7027600fc36b86591036186c22b88110fc603440d3814f08520e5c24e80ed00aa205440683b90766125424b84930c821edc3da87c10f161cbc34e8201007a04a40f286850dfa1b5414b836f03d10796030805d03c904a60d3813b00c2017411c8dd51cc604a4295867504e6394a11cc1f927450806030805d00aa390c6c6935d0402391414582388d3b086c2e68568876f4d5471442e7807e1b5c6f3936f22ea4e7a101c4b5063a1b5a090c1f90516093404483b70d3a048490441e5a6ba3952094c1a701da02ec05c806100ba0154094912f03d20b941b6836b1cb1045606881a7085203b402e8055022a04a4897874303d2079417385e7057605f49a6820307ca36446c9907e8dfb03440d38429025244bc0f482e906dd1b6694685268d6313340b34381834e033c89841158d6a045435241298db21b5435b86a3022b0ed409540c982f605c477b403f825a00fc0a7813d279500fe0a786fd007e0ed4406403f8dfa017409681151c760184730814f10d61f8c0d3805d00c2398407680550f861ad4094912f01a203240678eb31bba39d44058e9f06f200fc8e0826d1cd104a6030805d1cc20a2c9ae8e74822b1bf40a7812d00ba22a475983cd08523a7c6f18e211bb20e04076805d00aa04a489786b500e601e400086b11bba3abc20c81149bb3017405d80d31bb10e06096810d017a02e40da83812725388602e88a91d66018473080b905ca0ba474890ff26ba39d402e85e51d79378e030805d1cc202ec1458dd9a12239d2454c6fd029e02f405588a908cd36561bb8527125f1e0c39648a980ba14c44338eb88dfb04b437e87eb821a122a37ec05d025a04ec71d80b901561bf40fa47238c1e185c18846fd829e0174096810d027638ec39180b9015607bc19f814f00ba3acc21486fd1b2a0184730812d01da1b5c33a935d0caa14cc73a8eb90516034c0da84950fd624e449e85e522a20ba43e5472380ba02e405587231d5e4d4c298853b1d7212540f7818d125e389236bc12d00ba22a436b8dd9027a3a0a6ecc05f00ba381a36bc8a9025a04349ba80b901561b5c9b848a980ba017c703814f10ce378c02e8dd91d024f3c030805f1d0a14b422b935f12b6397445483070682388272ed35f12b6017402f8e0700c2395c1748e21a7ae257a6f1c05d1bb23a040a78429025a017c70380ed00c2395c05d80b900aa38bc3f180d108ae378c35b92210f8639ec172836a9bc7017402f8e07034e018472b805500421b6435381e5052e0a440b781711cf6378c7334dd9817a02ac2338dd9029e017429b85311d063a14246880c9bb3017402f8e07029e38bc9e6880d1d0612542948e84901702f405591c48fe7105423141158156005408a809c8e47441428346d78a7219d419f81ee832f02e4055936f03de14e40cb86748d770cfc3f943c188ae210213cc45704f1064e05c802103264ec213cc17b067e21020a7c06300ba04b473f86d710163a9c72e8e3507821aec752814f0192033c6ec8e7104f20baa0a7c50f00ba018c02f8e0d0276053c17546bb8a1e0174031805f1c1a069c076813b02561adc36c86bb0e4602e401080d103ca053c0b781711c42059c25c86750a563aa421584fa9fe305ec7f851c180ee07fc3434ff18192021a72ed36f00c601744058de71d4d202e02e806300be383409e880c8daf04b402e806300be383436b8ea7091e3aa408680bd01720e0236bc05d00c60f046f38e7e86c70e5c91f432b88a6202a0a7c05d00c6017c70681a701da018472e80bb017201547f881e50db21b5c35b86c50f8648841728e8d06c60c7c195814f1c413fc605c806300ba00840b781712779397e0bd91ea9cb7183c2424e338ae61f463098488878304b402e806300be383405c80ab27063a9c25b935f26a63a941e081f51c690f0609d8519102104b605e80ab025a119c1e0806300ba1f446f8ce7f1cfa0f3474047d187821f446f84e1d80c601746fcce331c720f3471a4df180c601746f7ceab1bb73a8c1e68eb68fa31f4409691c09baf376c1e68dd6825b0f043e8806300ba04b46f78e35264e37c26f7c05d1bf237bc9938e329bf301746fc85371fe237926fcc3cd00ba397c9938e38825b0f043e8806300ba04b46f68e7f1cfa0f347f88e809bc74a9c70e412d8fa2018c02e812d1bc50bae29a8674825b04b43e883c11bf219d429a8de9092a0baa6f4c05f00ba382c1e68e1085d70f043e88de91bf219d429a8657093a24f449c88d50cca188c32087bd0d22396c1754e5f80ba4e746fa4e5b91aa20340ea93af10710bae30d87eb025a10c40d587d1093a015448984530b9e20342f481df05d537e602e91751bf2)))) (q (q (ReplayFast.packedGroup 6 0x77419d90b9066605241a0922d06e6020c1588280a7eb189c66453f384360b729f8c47902c6134a9f7c22311894fb630f9232a72f4e5c8b253eb81860daa1c4c3890fc147d60b391f4a7d30b441b08332a7cf18b43e753e5a1724f8e19981c302cd42ae8558562a7c30b1c9cb53df894a19029eec43708cd4f6e31b85aaa7b307740ea8a24a7ab053455253d3a3aa19029e8c08120d2120c2428385022e00ca885d10b0c8d4f3e27884c0a79b18b427887cea797206428f53c78cca1b62731ce6315294f0e060836aa36302042418485070a46c29dfc40b0d5d4ef62768d46a4b70ea492d53b781f6046a9d8c61b0c3a2f9284ec34321394e9e009890e9213004c48453a38026233a9d0c34d21394e7e9df857a9c47189c711539d854e4e0e0e18368925f24bc1bb526f8ece49ba9bfc14924694dd62e68e44a6e3043416f536d8d0219d28c5d18b0c814dae1cb844b275d4d56317834d0cf54d4e0868149033d43b687691daa56f19a430f92b6a1b70d248b290db23b54d0e880910b22c90e4e1c983850ae54cfe2d69356a6634884781cf030fb54c9e877867aa64307040808166a5c3039c23352ab8f06149a953d3970c8d4a8e38183e09d37199474d4d838e961abc3db90d51b06190a946c5ad0a964762938d271030d49062a385cd258d48c62d692e0a44b196471752218c564daa904d29d0bd647ae1268586a3b318dc2d051d58b521eda8e2c96f06ed47061bb916f0c8545ee86f877aa2d700741175157817e07d28a8d23521da456a3eac7d50c8144a61a48c98a243189c5e7510fa16a16aa85bc34923b5428e0298424a13b49448354ff187563e4611685789e071ee48b24ef7a1aa0b7a757c5d525493ab610d82e29d371d2c3db91649cdf0d243d94e698b9a19c243cc01310f1399e15d8f369ccb0a741614e6383ae27b272fc1e112f5397621a87d29cb342d42d04e55a2fa19ea729c669248139363328623246539168b586469c87189c9194e378c4618a45bf4e23894248ca710c1dd0db1256631789589c3f06ac8bd47cd8cd21f3270ec62b1c99386e02c92aa88cb10ec232486b8b9a21aa2d2c07b0b49385601c80889c2303348ec4e0f85424a8a264c46d0991131626c84c49c17173c91847cb8c361f2a701c4d921390f0621383c084f3071413c4de9838a1ac26f3c0371fe1378e08093429bbf0d343d24ddb839643fa034c0e100d1132e0e284ca9bb307149124dd789b2137c48b4dd582ba13526e9c15d1b9f134c30b83389b2f01d403b92349b27112415480c49b23115428f4d8d821a12226c4c6650cce254a6c3c61f0cd21eaa4adc10d05c5244e103824291530b44184486b8446158a433c29f049121860168019045d21061038246902f17342b048158c2a169a408c54d0ae9202e2f792970c8d1f8e30b830c8f8711248ab40c981923c0c7c846fd8c62189c3168d808daf03a4072853e8d7718ec2a585a08d3b038416146859d6e42dc75d44cb8212132a2d2c05d01ae428a11ac1f9052e08d2020c0d7008110360e2840c8b071374887452f8c320e1c24bc55700650456311811487830dec1fe83e2876f164c99f43818ca619d2195c109099e446a173c0df00d909e622084cd0a11080e0809128840315641f785c283d3071c1b5419784c609f20c9c5d50cf61f6c387878d05da181c2c3414f81c201b2096c06d00d602c400e90b4825317442b041218c4a151c9908642807f174483e4013825a053c009803f00be01740308e131c060f441e78e111c16385c40585831b9e38149a981211c2a12349db8e01049a2172090c05f00ba384c298852f1bfe05040bd86ba807f017c02e8013040600fc9b78dfe807f04b4009805f00ba04846e7817b039a00fc101810d017a02ac0d083c108ce3842090c05d0026017c6c38d890406127436b814f025a4d4c6f48e112742115c32c935d12b63814090809b108205f432387b70bce1d2a090d3a100ba017c0308e03004a00541d785711c020934430403f8406004c0a780bd015600fc1cb84671bd100fe101936f00be0174009814f025a02f40558dff1c1600fc708846110160fec20a8dcf1c1e00dc216837d1fe21a6439883e4807f0174009805f025a115c01f8dcf032637f419f8171108100fe13c812c8027004c01f812d01da1b5c0a7810d024204ec0cb812883cb0f3475a419780ba122423881e51c3a14b40f483cd1d4212540cb892b079a02f4055805d004a005448983f91d360ffc25f8dd71c3e062c04e41e98a5a02f405c805d004a008475a8e9d092a24ac0cb891307f23ab425f84011c46375c0c58166832f065c21241e5817a017401285370a6a14a471e8583092a38b449586751b2e386c25f8e3707f2105c6e992a9040104a625b805d0cb2376c22581e8824300fc0a7812103ca12da090c013007e1b5c0a7805d0242206c32c8ddb101a14a424a8ebe8243004c01f849d029e04b4086806300c2203440b8495092e1224320860f0c261ed42d590710ba619e44104013807e127436b812d072e004c0948659024204ec1954121807e1b5c0948659025a053c00982e702420e5c24e832ba3aa0f6a173c6d7025200fc998865900260e5c24e814f00ba0f6c39e87bd26de14b475a84951cdd0486076810d017a02ac030805d00aa38ac71c880b0b06374c71680372552080423083fb074e) (ReplayFast.packedGroup 6 0x173c94c4f039e064ed2874c2630a9a17142e4844307f20e441c2953f067e550c16285790436174c1408483093a191c3db87b50e021c2c244810d031e0b8419b8e3706821f2c4e08bcf21d22dfaaa1c33f21720ccc0aa90feaa834a9c5ec553f84c60cfc168923922b20ccaa9ed2a7177154ee31f8683249954e665884a5199154de1a687ca86ff0dfc16e54f78c2e496c0ae94f6aa6b16e481755339786136c5ec553182ba135aa97cffd204e1794818552d88e60e84241552b9442136c50555298c563562a93cba3179a2df44df8bd717d613c42368760aa4b02bc056836aa9ef185c96794f709ad126e316849aaa470a841b555218c76168aa8fc34d06dd4a6694c9264aa3b112c2f7551ba9b61f1a9c3c62d0c5e30d29c2d3650cf54a560e6947a8d2f18b4278846d252a19e222ec34d0d2e3aba22dc45d08b60312711c61b1c4515569c38562892f155424b449b8eb641c423684f1093643c408e9384aa33057419a5517874212223b0c62d024a377c3b0849aaa2b0434a8947d58c461f522b3c78521aa0b8c16e810d0c0e159c2445513872e122a915c4a1245554463508458a6eb18749ba550f86e245bc322550da9b61bfa974d2e90f391dd6053877509f5542e316846d09e24a54878550998720d346b255079676136c5a85505812e0682a81c78525391e460a4819a8e7f1cfc3c8550188aa1b62a7fc2bb0bd5159e1cb8566a9fb128c26c918909ce078495754fb9bbe43be8779402a92713a4a4954f9858e53b2a7bc3ed295153d6a7085eea347468c2f754f3a9c20dbaa78d2fb0bdd4aae0f092aaa9df037c0d054eda1fa53ae4b782de8d7b1c0435e54e98466161a282c4410a09539e0ae920ea9cb0e3c1e554e388a61022a70c6910e5548ae313922aa9bf0304230480b8576202aa6ec105026951c6a3890609c9b186c726526f89b249bc26054dba1be130aa6cc1e125d9535e2769220a9ab01340cf50d188da139c86854d385ea0ccaa68d4b509ad3cce19c8f330669533e3158cfca99b1de43ce4d2389e2348aa65c1ab287d53263a587d90cf14a5e22a90c6a223522494b9110a98f0ab412154c5858e43aaa61c1e106ed44ce2a59132a467490c38482dd0c0617fc91954c18c060b72a5fc62f0cf5064e3178192a5730b1c31482eca0a701ec04080a9016e4ae2403c013100d007e03e801f25993f368298fcd0a32415aa5ed4a90665444e0739112a97704cc18354b988aa115c5d354b7896e120aa5ac4410a1552cea5989b109462ea2a59c4ad093e26d2a58d4b117b2139c5e754b189da13a45e254afa95e26e42548bc6a95f12bc25089b481b30cf406c8335295b06f40cd4e458c363912a55c4df09b22ee2966c335066e01fca54503980fa01fc19b49f7895e128425589f6a06f02a405981f525993efe7df84a9096233e27dfc9fb094a28427ddcfbb207214747df4fbb8a2e14547dd4fbd9f7a40dc28c903aa9530b5c16c8032a94f154410c4d9189be3642875c61f21d5529626f84d9140903660cd819f01b207d2921c7c12485528e26f84d91845528606e8466a93f115426f907aa93b188c971549b89ce49bc830513b80ae44eaa0ac4ad282952662d68660a92f17548645495893a122a9b8c46b0c124dc2a49c4ed197d5246307847b0cb5523e9b3867aa91b13c49da548ba5324592756c10d1d5952262ea85e8a90f08fca42c5a70b46520e22390b4a90313b42508114a6e34dc4244547f9872136c61253cf88da4f3aa3ec3a7246151ee3a5872706ed51e601982d70a5d51de08982e2a22b13b488a547587723872a39c4e9244151c63af87689def3bdc2fc860325c551be83e87b70c0e4e429c3c5ff270d47568ea8646a8db075c0c048c5a5b62312a35c46d09814ef627493bca8d3137c26c8d2ea547044c0ea92a2a8cf30fc668834d1ae1519631d85570c31518e2368d58a8c313c42748d4ea8bf517c6b184dd15a1517e26c84e1159151765dd84db17a1513e309860f289d516e1d48424a8b3516452e84dd17a1516626c84e114b53bde30d8ef6a8af34dc26d8d5ea7eb188c9fa54558c46189c6a554538c4a189c6ad545195221364549544f847e16aa8e0c1dd2381513630a8332a89711c4241910528930e14a23c051075d3bde9f686af0bfe3bdaa22cbdf09c2298aa21c2d106be0ccaa20d441156a137c568544189c6138469c543f819e08e2a1ed43d09be1384558543d9a6e138c566543b83ba4bfaa1cd4391776138c52e543989be138452b5437977a138c52f543588e250ce029804f091122b630f88aca8630d34842542f85a218e430c468f8d1e190a234c46924c950b61a691d6a8130ac4a04542b8446475aa13c709284d50a62788d4ca84f17fc16e542583ba4a8a8fac16723ea0cda97bc61f25ed508e11c8ecaa84313b433c541d87721294a0e8640a83f1de43da541d8f7a1e4c2c2541b8a8e189483e5419858e18cc346526b8af615d41d5926aa2130d048845417a5b60b8aa0ac1e10db1504e16894118c760c32a07c729281b1afc0a3540b899e18629f0d3e120d550260e68376a80f07740ea89b8a80b18943215403858e0b726e9c33d1ba54cbe1c8932e9b1f363c33848ad915a19c2a00c01311414ffe025809ca7e70b1c9f953fd83ba448a9fdc34d22454fe6158827ca7ef10dc29e52a3869a4a8a1b9c6d30e5e)) (q (ReplayFast.packedGroup 6 0xa7415185c4a9bf02b4a6f557d80a615ca708c03b1c2155ee0e1911aaaf30e140195575aaea37daabbc0ed025555d67099529827638ea1c8c39107f1485e1869217061109de2a682768e071c0c16e46fd8dfa54a2ab9c2ab048955c60a9819b0376042a92ec62f24b955be6508343189d55b61a48370aad70fb420e556987ee49e281dcfcb20760db4803556782ae134a06cc11702b2036242bc01312be215a95dc62325764992ab2c60f2909554e31d90590c3154e6a9c9552aac70d245f7556196062c541a18b24a33355648cc8af692bf257c7234fbf93ee3efaaafc30d2abb041430c505985a65572467c0610176233a4afc95f1cd509de13b85c4a07b416481e867720ad557616a803288c310ec230555b9c2e12547555559869a0d4c58255578026215aaaac2ad0489554e62f83531819554627284d0a2fb056c26b5107869243c48be832492bf093472b495192be2544273893ca07f11b42789106a017402c81f836d1f9d553e8348033022e1212aa6c4e51e05552e04d84209cab0d2472a83249ca7187c7294bf386920d345f95549936e13c44da554586920c82aa1c34313c1550615d8aeaaa7f139c50c553d89da13a45a25539869a0d245fe553382ae135aa93c70f0fb5538607e80ff0c314d6616a8308a68f06f41b451d7a2b60d2487650ef83ea06626e7d2d322c90b6e24e92a684f743bc9aa42778a9a09dc2ba822b0ae6014c2e4838505b6110c040833f1b9e475c33a868304f6153431b85dd26b2186401980fd268e041c0cf84d3037e3a5a13dc2db0a9a172413b85730aea014c1158dcf070a475c22180810bbe02ec05f803302b609ea9cbc2bb26d1373e1c2844301020cfc1fc933926020a8c16180ab01ca00cc49a80fb033909de6e782db067e15c413b92310d0619d213bc54d0b92110c2ef822d04560b6c2a685c90886020405d80bf054609dc1fb803302b611e413dc50b09a509de980854d0b920fe41c8833f050215c413b827aa4df13a493752778cb2405a874c3491d5d17b6229953e84ef09dc33a427b8d0609ea16dc54d0b92110c0408025067e19d46e7822b045a43a416d85ed0ae60e141fc93970c7617749ac9276a72f15cc1c2844307f2475c04085df017600cc0ad84d30a564f422f6c54d0b92110c6e7802521d20b6c116822b0436174caa185ed0bbd32f626d93cc919f017c05c8369060d17b619f936d010217b44678909197a0fdc93b4cbd87f20e4491c82c5272e32f416e87050e021a4439385eb06de173c63c83491a8932f665e8cc6a72f187ca998cbd05760b745aa8b410e12199c2e784db0ce132f665d8caf19ce114c316953c919f020465e94e107ee49dc009890f119e4e1c45a5277867e493c019939702b649daa70c3f9072248e416282dd0e0a1c2434887c10bd6190c8b285cf0c4e34aa992d24f018a023c9924cbd867e02041588281011e32f41fb93970026233c15d8856a72f55240624cbd87f20e4491c82c5197a0aec16e87090f82190c8b28e438c4e2d3a65ed3971979103e229840e997b187c65e8c6119a654e466485cf0cd2136c72145ed867e4db4a938b9125322e8c5e08beb17660d24229836f29c217b2a93c87901020cfcaa2954105620a0404780c52a4e0fdcaa4c1570a0200ccaa3c47909a55506aa08ba5172e173ca4555458c86459489055418f7a1f04348872f0bd6173c1b78bc306922e12a93d54105762b9c574952715e555065d295411e05550e19f936d0bba16daaa0cb9b09e22e62a9fc5cf1e6d54f665d8cd109e2173c86454bb863a52eaa29c64322ca514aa93c4f11e054e1e1a487caa1d3026c98083f105460b0c05681ed2649373e19f828304fa023c8d242db804a0cfc33a936d0a9a1724221822b045a0c5416d8573070a0fe48eb90e91b9e17747ff869d1d0d475e22180810c1e11e401980bb26b2177a6e7c33f05620a04047854d0b9200949b68675045608b416d831521263a1a16dc443010215346e783f705b6183c23c803300c2018c05d80130bbe242448788a1116a0d4c83b42db87ee110c040854d21d217742c8861905b64d1c010924ea1d3110c04085df017600cc0ad84d30a6618f49a386189b9f110c2a683f9005e0e4416d86190b2218f261ac5cf22d9009619f854d04c61714012815d1b9e0cdc15781cb23e52dce22b845519d50096012854d04c617142e4844321d20fe41c883850ae60cfc33a868304ef194c24140258a9a098c2e285c9088643a41fc8391070a54fc2bc821b004a2dcc04083dd0ba60cfc9b69543058a475c9c382770546493c0d0819d021a0524241849d2a4e0b8438286ff0de241c486f953d099230d49aa8cc6a70f43a45b9854d04c617242e2844307f20e142bc83912a7e0cfc9b69543058a086c2e9828109061274244810d031e549c17083370e0a1bfc1a086f120e254f49c3867aaa7b339c5b4953b857609528ebd46719a22f5c5aa8c3f0576475aa99ccc705762d3294ccba305762bc2874c54d04c6172404085c5067e026c7f8930107de0a0c151822b058602ac072803302b206725b9c54d04c617142e4844301020f742e9833f07f200941c283910af2086ca9f953b2a860b1487482b104ee0a8c92781a1033a04340a48483093a191c3db87010ece0b8494c953309921ebc5cc834d16e554ce5e7953308da131a94cd53d2a82) (q (ReplayFast.packedGroup 6 0xf227eccfd91ffe09347f64f8ba6ca4bfa7a4c53d01ce15027a3c01d21253d0676d8f4102e63d1a780cf0102e23bc20bbc1771f153d0e7a48edf02e63d0a7c9c17b02ee3e4a95ace05027e39d2700ce4f027e380217ec249048a0bf410851ff80560eba8dcd4e10235466e8538e6c84cb177413285c4a2e7070c198921ca2c314a40e4848508ea04ca89ac20f0b2a0912888c4b902cd389631f85b89bfb37f471250d985e60bf4859c58f0c313d9e0d48f669feb0ebc017811a9f7b0a5c3514dfd827e37f27c2c0ad0182118a715c0191c553dc616683229ddf07140b24ed1839204da74dc07700ea3bba715c02f075d362e09d8ed09317038c0364967959e262c0f08a9692a326e44da84ed138124f607184670dce117c21b842292731a042a1492b9f763ef247dc54b22c10a9610782a5048523ae070917291cb037c0fa48d5826e04d405691fe91973abc15d9366917722ec0f081dd130522ee4f381d7151d22c64588cdb13e6075c54d48b191622b4c0ea8a2a916307840ee898e8d130a8c8ce908e88df1adc344846f2aed22961f884d691330ab4124489189fe4fdc2684555912217ec2aa4891a8de190a441c5cd0c3a4ad42fd85f921551e5e3cb90f090bb11041fc484fa0d2120a41cc3f709a1208626e874a9037186c2718e9a8583034c21582c0901b014cabc4417882e22423f2c05f259a040401947378b02409238fc62f21b21e92345c1b900fa039c89a45e781be150a2c4c42d06fa0eea275c0dd086e105c04e801d07f10efe2a685c486bb578c39342e984661622097cfe905d2403a05ec6271b09029e2a99248802b005425b88fb2bba4d7a02ac62d21b219f200ac0a7002a02f405c850b00aa4e4a053cff5274e005405e80b90a1604bc0538938825f23ec2769380814f4d7c02ad1051255005600a93a68043173c9814015817a02e4285805511f60054495935f0042220c49c80a7114a04bc086910d12ce1f62097c0a7114a20347c240a78c460434030805f014e0d0418882d1117620346c240a7901a1f52010c015125602f405c850b2701005605e80b90a1625449c0935f08e204344418939002a029c7fa82c92939005601080152335015647d8055093a0d7431f935f0c7204bc49588b1220a577c08684a3127a220ca5d94f886bb01547fa8908846b4d94ab6405580aa254405e80b90a164d7c09788fb0156206c0fa81e1063a3eda097c8fb11ca04bc9af405580aa208447d812f91aa13b44754055904224ac41088990c1e1394269814900aa23ec0ee88fb09ca188432087b70e2a1c0409784ed1196213a097c60f025e578405340558c1e208427288fb1132188432087b70d961c543f280550bcd04be307893d0692029e41c926d1175015647d86210c821f04397837705760154275885c80ab23ec32087c10e5e0ddc15f82bb0a2219bc1b8828d036e1edc380801300c6018402f8055014e1ab435590b30e3e1cdc3458d8b22024b8c9e982c705960d7411a84ed222204bc1df8f709b1701540db80a7216606dc031806100be01749b78dff1c6a38ac17480ed2371179e31088fb0c821f0439783770f7e1e0c02e85270bce4fb49b78d8a8fcb48bc3f24899904223ec44c8882a46b137c3a548cb8c1e49b446584d322b6052410d9235067e095c9ae827ca97723541a688a4904302e431f80bd00ba142c41083171d09208641080b90c7e018401087d5068252ea410c0ab017207d447d80bd00ba23ac285882103c238f2af4c15d2bcf0cf419a55e587ba170a7fac8fb09422036257880c9f0b018402f8ff505d23e12af1c7152bc11f9e0a691888fcb1f946cb926d0fcd5786164832292a3577447d489989da2262495c8fb12a213b4274892aabbb004caee55df904213b440655dd91e213b448748b1914a13b445855db8e2a0c82aecc13b1c7d575e030805f2bab1854306830c8d1b1c0433482c926e21a32ae9ce570b0239faae8c2cd06860bb291ec33b247948262a385cd0fb21f6c3ee878b0f1a1a4490455cf8fa215e2ae6d24904c6513247dc01311f5572609d95c8ab97026c21145a5839616920cbc33b032d38560658e149c17137c705558f8cca563a9d8c61f27610f7e03c83dea73318749cc512f80ae44ba87dc1a521f51cd602b8734ab93069cabb51c5a38a4402ae3c51f103243c2ae2c4db0d5d570e0899100ab831b9c13f55bf87724082adec58321af435c8805251a4a2190aaddc11325c553aea75956cab7307742708520ab6f13a43d255b580f6020421155b380fa020426b54ab8fda482c20e50ef80fa01ec05480b321dd007e19e807d00fe02cc05a91f3003d5176a55945cab63153c1d28572ab5f0d245c155ad8c2a183418546fd8c461bf24e1c349138556ae0e583688b4f18ec2d340d9a9520362ad4c4df1c45569e23884752235569693181bd0386067206cc0d90065568e2a8822b0ae956860579156ab3f06e488d556faade339aacec1bd0331566e019815925995666276907aa64f0d24993915a85ff0bfc30c486590ca0dc29bbce2f26ee37b2acbc2c92b0156561dc8d5cab270c74812549b89b2526aac8c6691725563e3338669191956361d284730911562e2ff90f0ab13095c8ed558780fa01fc19c55858ce60682abcc0812af1142628482792b07072c19a558186920c8aabfd21309a9551e0ad9546853b) (ReplayFast.packedGroup 6 0x2042767d26d2a624d8ca5a4ecd8ba60f7493c4ecb8396142a764c2630b913b1e98783a11d8b00cc2ad82691d870fc42e44dcd8156444c073880d0841362e04b83a90845270e21581b70d45216615792a08fe7270caa1834d06a6273a3a3c1c32b391ae606892048d4f0134abc43c18bbe110c2e443bd87d648a21ddc2070e890ede21b87f2861f4d748d04287854a449c141400b80163732108c2110489002e76f96591dc2002c76a83b7003a01aa005d6591dc2053c767828713163b6490a82e71d8e42cc76181a700ae10a4aae8edb0016362c9a091531da63b241e683bb0d4e1ccc187914e877701dc42c8ecd049a3b2c2ca92b08017262c76c82e71d8e0f0476b90b31d861d1c35c800b092a3b741dd80751d8a37a426692cb22350eee1738ec721663b0c4c58ed9242a053c76782870852069c02b86a70e660eec4cc83bd22a63b2c1268ec88777262cb2e8ed880170b9c76390b31d86262c76c9215029e3b3c1438429034e002cb2e964e8017053c767828721663b0c4c58ed908520b9c76381a7242a002cb2e83baaabb10a40d3813f07a21244aae800b2c9d59660a78ecf13165962aaec13f07a25572032c59b00ca0f22aaec1a709220eea8a7c429079a453a1dec42900da4d0403580af1da6006c1e68379048a15f41de544f8a9a15e2a11c383076d45561519206a1671d1c8aa473581d21cd23a3c01900d63732356c0b1216916662cc90b287cf0df41f386ac8b3f154c30c459d8b3a167c30c43e78e8e0f9a94dc2d3289e51928aac6b902650bfe16a810505fd0c3e2be830f1dbd1cd6151915487771cd41dd521581a2485235cc6b91b994a0e20a94dea42b3b1c1738dcc8d7302b4036437b871a122209cc1c7027108de213837b07c90046081955c801f003c008812b0d7208da843c38f210d1d161c392828783597406881cd06fa016c2138079029e3b3c14383c10e8a1a9c0d181a7034a3b0c762842707ce12e499092cb02d90f06213837d0e660ef42be80d100b601e414383c11dba06ac28c86a30ea6596c2f2921487830f040d381a51d86378c76243c1850e016c03c842701a21a943a186a3078148567709135815e02c42ef43c1884e01e48a98ec925363b5489a850f268201b476980ad016248541e0529ba3ca15f42cd9422a26b109c3a993411da64a6c1e68458850f0a1c144828b051e3b3476591351dc159761e693411da5596e214845900de4a6ab2cc5e51db115fe03b857ea5970cf40d05129a50a578279fc59125953a7e19f808f0341327e74f83cd1d6502160428f3e989b44a466f4c0b9816327c1a18c4cacaf31246708343193555beab78c0906a6316aab7c34d06922fe25fdcc0b069a0d245fd55439386550c4f949c393862732a9cd5392add59568358c48980f301c1a98c58aca70cecb24565181da44ba6cac4e11b29593e8988735001e0eeab24d0b903860cca4e1c9c31389591eb249646ac9b086c0cb564b86920d345fb5649ac9207840eb8a3aac932c7c0ea8a44ac8f26844cb81dd12f159160838164aac70d34ab15643990a30dc1a18cc8ac8311b424c563f8cca19a463854cf8c5a533a497c1e1125e1482b1ec3cd1d4558ee2df8420ac730fc4281555f8692557aa80c1dd0b053d0626f9500819303247a0563782263bdab1ac3a72b6958ce311911c9f173e2c6ef5631a1c2131a9fec4e127f953ae16494eaa5bf0b0c96f558785a2561ab17c07f00fa0b4485c4e2189c2388240ac611102958b61a987cea5cf02dc05a808100fe4b9a9e2c2c304fd0b869e282e08fa30e9c3e89168ac57138c3a55629805e11dcb13c4d71dde134254bca9b1d5e2a5a9f5c6830a1618e49f55625867609b4150833903860312b11c66f29e15146a2884e109ba332ab10c33b2c42097ca5e556b88e20e8424185352ad5588601981632599587e1f484ff09a158762a6802f04c60b6492491e32172110c0b183f8ac3701fc04091e29f230eb47c8561984c60cec0cb96178506585606d809cac2715441159168a70b0d249c2956cac230b2c08882deac1f13843a5560d86920d74ab6560b8b9a17aab04c44322b1581e2729272ac0b115c5d45391a722181c2b256038ba21552b00cad70446293295ec629257a500aaffc4191cf157f630382dcabf7174c92455f98b9a1552afbc28b046d57d62148458abe7106c73c55f18a8e4b1aaf7c0e5050957b62e685cf1a4957ae0e58540abc718a492855df8c5e19941a9911cabbb154c2e255838446373aa74c63329d155de1a1906506de095c9fc555f8cd24212885c10d221553e6184830d038e557c099510ba2021274885527789ae10342685045a08a410e93b9042a397006c8e554f184461552a5dc21b20f952762a5946f874e15caa05c6670d5d4fde22985eea7db0e9c24153b5a9e215a26eac3f11ba94e4e224844124514d8e0e295829ca34d8c7285381819e034c71c4e0d80ae016c70640298a32079a011c0310052008c00d833d29794dbe1038e6c9e0313a49da46b381da069c3594c5d80a2120a2a4c353059a0c821cdd40b067108a6314864282ef098c19b83330c2a041c6f485c8810b31740bb8f00800b032c00880050dc61a6c36f80851c2a08a427185cd0a920e6c963536781f603fc2694ce58baa18ac8644c5d82f63c02605cce518ba0d4c605535f8c6608ccae853038872))))) (q (q (q (ReplayFast.packedGroup 6 0x2b6a871c33f06762a1c54c8a631496438c10d915b0e0a1bc4b818254a1c70cfc1d38abf2d4245a456c854f29560c74b6f90e315515c7e9f6861322d15c760a4835cae3709842ad8218a1af044c86b52f18b9a4bc2b8cc61d0b9a4b02b8bc257064954065cd8a53029a2e023ccc7150ece0c8c3048798a1c3438426250d7a1ae540235ec1d70226440435e84ad028d5c5614e9206a8570aeca1557138c521fbab88c4550bdd3e4e55184dd1a05360e30d8d829e0b558c638493d80ce24f277dcf931e0a05c477d51ff802e47fab87c34922dd5c367eb8ffd049a3fa2b85c5450f590d761ae83709d37020c74d570994f6044c4e85707a3c60efcb82c44307f1378609f8de086cf19cc21c8366ae070aec525516f86e245bc8b257018b9e17346a056ff848a4ac414f827e804f009c08d56fd84ae5772b7dc5cd0b9e31d2b7cc5cd2d115bde2a081bb1e915bd62ee9228aa1b0534a869100ade7088c1bf42aba4e20aac3f151a7a34e404e8098a9b06a629a20c0c4dd029a044c86b81809e933d240f78540ade32e043d88b6cadcf044cb7356ef869219943e387cf229a17fcac0558b8692562cac056ed9926138454356eb96d20aec67356e986863dc2809c349068629da806c61506193fde8068ff70bca404ab73c1d529d55b962e68b3cadc70d2446556e1927a1092b6fc6e72682262c21256dd863a56b2b5ed6bd1bbd5b6e0f081d515015b662e68a08adaf170430c4293852e0a4c7ed56d5867e3e448dc56d385e20d92b68c21b1cdd5b3e44886deacaf05c4ab6556faade595a09cc103027105ae083816a893311b42788498ac530d4c3d24c378c52188c61b55f389b21c428b8c4d922e154a622b84531a5950863169420a7530fb4b144177867605da672c5cd19c948b630995289d371384916442d885a4ea211bc3fd046d105e074803884cb155c132402b886e105a00fc02b003d07060398e9a82db07040b6559b81ba57ca9fdc66527f514262208508aacb0cf4acd52338c3e48ca921c61b24855076313941ca21f18dc887552988ee559209ec13d2a51007e00b801ea4c3137c930546585a651921bdc38306f533de67b8d0b09da340ab66d0a507861082881c04f22054a2e08d805112c9468602b81b30d553a76026838508320eba74cc1c32515387e09f8e1e8fc7183c3f14c9f9d32327c1e883cf1d393a668d08e9907a63a92b65c4b50d0214f2b64c119022e125ab63c6f5064d36560ee8d94a0b70ac4a8e473f8e7e416ab62c4ed2b8d5b0e1a196a8ad830aec49756bf89da5ab2b5ec8192b7151ee15d947aaaa30f742389550ad773dc40a49252ad73175496456b78c36583ab16c4ed2c595ad62ea92e8a78318dc946935727820ab448956b3a13210ecb58c0ad0a155abe0df9178ad5b07747c5565d8b9e59720e9c1d30fa55aae11f821885d318d41dc82e8a41317549049220acc7173cb3156a9859a4b42b53c62d0692460cb52d36521e15a8e25a8484aa3713740a6951a8f2304343c856a18a9645a2b47c5d50f95385631186431c2a1f02a74c1d52ad946ee15d91a29c2b1cbca8f41238bc60dba08fc123023e44aa371c54729d119160ea864522de55b236fcf4908c614f2165cbb1172a2dbcb478ae2844f04841cb94050f6e1a343da4039887a119a002c24d03f2016401c80730dc6001434d86df0d0e46ec70a82270596138c2e7811121d55a7e2e485c305530aa42ef52e9a5d217a2b4ec5d5224d1bd603b86f4ad3703940fa569985761c9c8c14143824a050ab4bc26904315a5625a8964a82f088ca0b886a861b0c2c18682ab04215a4e2729252ad2312d485f568f869a232ab46c62922d95a2e0ee91a2ad13088cb41568789ca488222ec66508b95a0e30f87ab0ce21e3c3849682ad0b1e2c3809683abfa158a7a2c5450bf63d142e256819d8659fe30988a4acfb12843f4567b869219f20ccc1a103320cf4ad3467fa24a19fab3cc4a911e14eae15781cb275611241b4815d0a194eae9d5819c8c17151c318860a86ff0b241bf567788e20fc493b8488aceb1534761944f04e24c3ab39c595113159c60b2816b038a1342724c039007639221c7c38f216947e605791f8a5270d0c1a98cb0885f10bc949566f833a01240cd566d809e012c0cf566b8d5e18042b053e58676098cb0e802527c959a607d8166accf012404e41438226050c35e83e0accb58dc5da517b8b56174c08a4c0397e6300a290c52122f61302957c4d909d24abc2615605ac0a2f1a99cc5c90506110c99c566388a6468aab3c5012acd4d36111934d05c559862ad8ec2acbf098c19d8282acbb11542f4565b8c3e4212b2cceb72c9f38fc28c8ebeab770d0c0ea95e2ab3b0ea4244555d8c0241f2aa1c1d502264712a79c4e30ce14de619f819aa69b4b6c2b2529189c64a4297ed4f30bd54b2e08990eaa57700bc00e811aa543173c2e68d2e9bdb3a0c703813d1bd949c6307861706154856aaa85c4a40b3ae475e86771d21468664f8ea6a29f154c2a685ae9b37378c1854d999b32366c93851278b9a151c2f492fb0ac10eee03083baa2271114765457f852215fa859d3791c5d3fce16395ba9dc3174c1df4edf857e4d32767c33d1d9d3b7615d8ff2891f0bbc24787a49db715243d882590d8f1b1c0a84ed9824a12a495d4ed7abba09f42e992fc9dab12dc9f64ed38436) (ReplayFast.packedGroup 6 0x4a529bcd1c724914b3685285aaa52f075408993a4a43b487426a468b8026026c49a93af2b961a2c0cf524386de095c1589300a3d30ac4b055179868618a416487ef0f9a578c8b9c10d029243ce0e693789d8f026c1414ddb85762cba6e5c5cd1ca536ae19d97588a670e841d48ec48653098ca268ec882ef1994b1f86671a160ca423885330a9a37046e581771b55372e009833d02ba539c1fb92cc9b5719943338d0b08e214cc2a68329122258fc26883f71b5537061d69329091136ae0098f912c4114ce33286671a1611c4194963f0a660fc493994e702ed19b60098ec707524c3a299c0130cca199c6858329122258fc299866d067a0574a73951907ea0fdca2594a9237e59ba336c32902ee58fa299c53308be199467a8d1308aa199c68584712c7e4fc426892531b56372a299c6650cce342c194963f0cda05dc23885328cdb19943338d0b08e258fc336866b09a24954a258aab093a12d450196651a3d14ce009833d02ba54c499983f70a6659bc96643298cca199c685963f1b8211c41948db39bb60cc445243298cca37040e583291a2633d422f84550cca344c3338d0b2c7e142c50183f529ce2aac8bc81d71b65376e1f88ec30b8e154c8f44dc18cca0ca468986671a1658fc2e58cf508be11546e5925324ae4fc46d5c1610cca340485281331b8212546d545cba4e637543099172865343cc33286671a162444b1f924308e212d448f848300a20ca4762838529ce135cb9c8331070e172c31b91e8865315349b6942f1bb60ca41df52438cca199c68590f30d0211c425a93a2a1e743cc3328d1f1a0212a450150f38cca347c1a093a71a26500494b8aab196219b433590f30e5e490a94bc6650cce342c68984e508e258fc33685f902ba229494b8cf4aa1f112428553a78cca347c336866b28022ed49d386650cce342cb1f866d0cd63bdc08687e38fc64412a00c6651a3e199c685963f0cda19ac5da9255274f2aacb1b8a02a2e70fc4761917309a920e60099749107200ca9d1d2732d9d4a3e19e928ea6fb15ac30c4ec580260ebc45281631d894d768e38618a6b70b6408d51c78026471a9a6c2bb25f949a6b98972c9dc3095c77046938d26149a6e9c0131ba649b412f9748a33f567c0d050818cce42027f4c1b9031207ba732c0132e76098c76485c70c2a594c39a4e5b81ca3992702c23f2a41201e074919e802300440994193821a1fba05dc70125b102e68108fe90b0240c2031c5d1116901861fe84c080bf08cc0c9405d8cce45b200ad27d1461004e030801522ea4d74aab80132746018c02f805d01720aec702937d1ce102e6aab805d272a4e8a055d0cd096a396a00ac05d2aae02ec05582c3100e01849d1805f05760c7405c8e3f002a4ad205cc0b9015607d494381ee9be70cf46f9490f868257a2481c0f11205242625c83f8920712e40a848f1867e09f2467c78b0e0257f443548b58cce5712450c2c72e2521e62a3934c90af0cfc93447e38a5a4d82097c12f1eed018643c88570fc6242440388cf021a004c030805f00ba42cc72b935b093a23c431380bd25c622d416388a1060e504c1a08903121e16043d748578fc6242400993a3039a201c9d388a110f259e483587c10e5e4f841bb821b0562215a9d3c05f00c20c1c1a080132a1e23c2467c05f00ba4ddc40347e380c2017c9d387e32bae50bc46753a7a80202ec05c836b27464e9c1a69762aecb151c1dc88171092387242bc06100ba215a00ac4b500295d8e02e8e7aaec31374960575fa766184c939575d8c2e5d24badc2690671535602894d4aeb3098c94083370c2a0b440e590ff2491490630e9240aeaf11c4837563dac7a3aaabaac2cd05922dda719c3a71c655d4e8529278a5e7173c9795751a9c211fc88154298aa2081c2ba5049a96250a45e850419e3605ec7dc4f279f9e147482a46ad87061ab2200cf27209210048204ef580e601e477a513b80ea44eaba7cadb159213c455f574d829a542a61bc33b06651a866638ce709e23342213c627186d022621383ff08b21a84044513fa0d212221bcc3790867016c219913e821705a40854de9805e37a2ba5c6192e9311e423b8032ae8f40c42f28ffcae8b01141175743a40e030cb9957418a8606fc29e573f8a9a5cf6b7a969ead633b242219248ac9b012c117555b856259327c6c4a925c93e1e332866919413db60ff829104b13dae05896b09ecf39dc2f28eb69ec7556c75f4f619ec206940d68f6a9ec33e1c7b141b38ab609842e241af835e06b40d381b31f1906be7b081a5035e3db27b0cf671ec15cee19d82630501364e03f8d92ae73070c1979644a34f02b40608466a027469c8098a88ae6f151c1118564a8532f842788bc6a5a750a46ba507389d2139c6805033a5a61902456d06b20e64d5228bc6651159145628b8fc90a2a3f3228bc5171f991cde81987371fd9172e2ac83f70b955cd61b294a91e655cce0748466ae633efc68884a314013c3e03b80731e1d5cbe13183be87130e24757572d9f7e285c67f84ad1a9d5c86265840d09095c0e30886150b45231611188c526f5438e19f90e3156a0cec5438a992e06173c55484530bde1ea43979720ae57173c3e357298a8e4c6ab91c2610431438e19f90e32e462b52b93c3f124515c961c785aaae470cfc531833b150e2a64525937b0e021c9cb819721a306)) (q (ReplayFast.packedGroup 6 0xa12bbbc35f06c203128d8cc5d23615dae25284b113395da628581c509ad5d2e53d81dd18d15cd6309954f09095a9613e964d0501317662e8484a18f188c26c84e9218d5a3627893acab9b5a941b8556b88da543626e950caa33137435754f789ba5d324b7d15b12de460a9eac5cf116910ce1be84329e83378c1884f33847e169a76fc553297934562e78f40954312845a448ff8cca447247bc33b2b9920d62708bac8fc75dacbb48aa08cdb0c64817401382f219b400988f70fc645943db87010b9a20d45458b9525b2278a41ad1650f821cbc3da870b20e21edc3808177069a4d546ef8deb2d1a45bc1b785d3086a23fc0d592bd07c24ae40be8835287d1f8e3f18caa91ef2ed416393d48fc70d343e585d30baa13d60538d14802713d43f1816f0cda05e48b280130f6e1d9c47b8ca71e660d0419e826306520cdc1ee81490992329247bd1650f6a41c46ef9355086a174c1a6870b0c5217346f588ff257a53dc92e868f257253c410f88f7036a3b7a009c15d067a45940098f33068249b613183369e6745943da90710f963abc2e980a71959004e3da907102ba007c19e8ddf09ca49b430b95191e6606f4b378012a9ef17348b287b520e20d34adb870b0f6e1c0431485550d1e0f8492e916f044a0afc359c13b0d6523fe0538bb089eb1f8c336817919560d345d782c709ea341492a84e50faa1c7c7c5813f13f913d633687e319562ebc1a688ff0c525cd48b287cb27ae1a3c8b787b50bae175427a943f0e164ae28f4c21b2cbd1f8e336817902ee346465885cd2f061edc3e087010e5e2ed4b4692bd07c2086c086940919ea137c26d8d131a161f8c92a466d82f2307c60c88a30b9a47a4535927d2eb25d2c2718c1129ee006404c866ca9ef228cbbb924d0f9655ac1a094f6a3d3306460f817923d2495427297771e0547a62e68c1516de459493e85550f7a136c10d86911822215c8f497778ba617540538c1aad77560c5d454cb87ee170a67cccf709d213c467c539b867e45e604d819c9db70494166835322f24b420bcc1791a2e307468f8bb318de3b6c68491730dfe5dda8b9c35320e245348b987a480ab049402a51798e1a1c7c38a917389ca5aea76dcc6f059a0d4c500832119fd1f36274939a86430494278871e82f30c848b987cd22f20b349ea835327ae1394bc187b70e2a3dc40a492530e020b3430d81770b9a3b6c93e882102f20b7c5d553d58c522aac5da87ef0226280a8bcd173183e2dbc53593430226271a3e6cd1918322ebc1a987cd27ae0524b4993d4a2e72fbc5c18629058e5c243f74edb86a60b34314978325ae4f5c3db87b50bb21c5438585490f620bbc17681b101e207fc76d50f398d2137c631432182de4a4c8bc97830f6e1ed438a870b299645cc31482cd1ee20c8417782ed02920a440d680f103fe43cc76dd3d71ee2173493e84bb1db543ce3148bb519621fbcaf1810d21e545cebc187b70e2a307c5b79781268645ccaf054cbaf061ed43859071252622dc5f78b8318e231442e687cb0c52155495c93d71d5e578c34785d729955e160a684dd2f09599615d951ea13b599404d8e28a0d7095c7a249598b9a49f22bfc353059a188c456906b213a1edc3da87c112b206ac38a870b0e5e10d42a482ed2306033c2bf57858f8e45343d853d5a7aa3412bc1c64322ca18a460f5781983e30748b78c00aeff176c2ee80c4a5273c146008f052526314299dc5db267610fc9144f059e0a0d0cab18c1ea59b4b34914577d8502429cb265321a6420c42bbdc61d258d5de6715913eaeef4dec599577589c245b2113c5470c4a186c11347658eca131a0a1c1d70946050aa4ac397021a5252bb9c2b1032d5dc626c8aa0aedf0754a3d576da6ce4a2abb5c4dd09c633aabb4c4db15395d9e2a28816aec70aecaa1575d95161384654575994d6138460b575194f61384634574b94d6137460a574994f613746335737ae6e138c2708cecae6f2a8c26f8a9ca43702bc90d57359a2e2ebc95e8c18ae6302c406081eeae5b173c2e68cee9c5344142428475233d38067008e28ae4b1794744519fa33e067ab32d105090a122c23a8473075e5994026919eae2712dc24556cf89ce148ab64c4d919d5416e82d93aeacf30434a04534b868607849a596a8accb53541d7563f89b25a0aa04c9352812215ab12cbad09be2e9ab10cd0f09b2341ab05c2b110ad3b1e19f8ec6a2f331ac68b8cab183245e45d751b7a36e09f2afec6130c2e5c92aebd1c90dce0682a56c1c3295957166ed836eab3f4b6cb9b401380265d72abcc0132ea144fe009913e9b27004c6c9556580265d2aaabc0132e91440e0099102aaa7004cb9a554f80265b2274cc0131d31125e0098496a26f004c89b46a780261a9a3a2c0130e892036009880c8e6b004c39a485980262162a90c0132c4953de0099620a97b004caa9525980264962427c013109d52a600994bca8f3004cab240d980260362a26c0132af15006009954e88b7004c22d505980264162992c01326494fc600994f6a7a3004ca5453a7802651e2935c01324d546c600991b0a74b004c9e8452f802614ba98ac0132629383e0098e0e9d2f004c74b524f8026493a8f8c01323e146ce00991b2a353004c8d440c580260312019c013006541a60099068a74707749c652958d5e4354a0183e10436043442b89350562) (q (ReplayFast.packedGroup 6 0x60b62e285c70ab20fe2c08d281031e597ac04d6190092597a503ca0730113d267a491af302260b27a4c6df01823d22c1fd3832b56134aa65d07300fe471ca658032b07b46bcc1658398c4e18946a956818bf642aab25c4492d3d42beb74968120c9388622a8e20980f42bcb258c06aa135424665568184ae0524b404cd9a8965e42568ccd93072078456855f18c3a57c2c1dc3392c9259a2c1cc9f119b22a62c1bc4e5306b174cbaf4e319c6204fc7045833a49e06821b5c3332c920daac18c099006560966ae8a35024a313aaecd825131937eeaec8dfab05f3b4409b80c1266d60b6ba081ef0a85300e2ad8c029d173a2cc168e909da325cc7689252b05b0f3c74652e7a5ce12229eed3dd084504c691381310392134a601d1c7180601fc839582ba5de555c26957fb82ba11dc1fb84d6a787030c9e151bfa67a46fab21c6172ff542be64a8cdb0686310a601d1c70b7a02d48574bf3ac86300c1a98bf318a9532633294c8b01719943338c40ac2f585c13e505da0ba602a66cc1d703aa3362c14c0852025609e2e785cd1a7d4b9e30992e720d1609651481dd13e1608e340865eadb3173cb6c582189c234b2c0fc637096d42ae30e90aab03b127c4e5581b805e606a4f7ca2713dd461e8c38d6ab0370fdcb1356b58c565ad2857c55920e642bc2ef581987de1722a68d4d109a5605e3348c9a8a4b115c29252ed8c3a4bb2c0ac3ef23c5604e82991c6b02310ec2315335853e4cd2758c4bf1d614e2e9c58eba9bdf0f2c6f7580f9d763a8c1e98eb6b01b004c59957ffaffe2cb2c05ccf308aa3442aecd5d91c2d60264fa845513f5281e22b8453140d601e852929f24f1601650b902eafff13b459a5673854a59cc1df52699a5235142788d32942f285c934576b890658d48344fbfaed65ffa50bcfbf142d348ea9484571a451fc63f88e82b00740ac80d84071e3560061e085c49d4342942c9927887e70fcc2e141e59d4207947545389a0e6423c1e08559215d41ce2e285c70102471a730ce612712393a67cc597071d33de67c8cf720e6344abffc9a7094e2d32bfec43b0a813d9e7b38ec09a9f35546b484f11afd285e6a784ad093e285a6a7ca29094e353abfdc6150729489671f92251c755fe61d68119247d507ea0f8642afef137c26d84e315855fd64d984db136d5f7e25884a514255f4ebef84e32fa55fce63a84e315055fc653284dd17b15fbe26e84db155d5fb625b9104acaf565cb2b9100afcb5f94ae7547fa94651fabf5c4270c855fa632187b70f7237363c58dcca58b01fc03d92c486c704341b157e78fa20e9cb0997e5845a44faaa9c21b257951e6a3c955300655f8e31f85b6afc31b9c9118284afbf295c26d8a5a86971a0c84141278696049c17757dd86865ba40b895e2906b20d452a57db936212944da57d9930612944c057d78576460abeac2570a915f0e1119402af53086c08687d0af4724d4b35c8571cb63b1a7bcc5b91ef153be03686e7263e53baaf4c51b271955c6036931f01be3a7aaaed7991d0d496608c811724b1554e0ac94ad2aa554869d7944d2a95416e82d8856a7e34fc4af45407af462f8272fd4071cbd4d26834825f26914f6609a8137020655c2556d7c31559398e1dc9024931326249ec8e6319a90e361c684829ba74bbc6e944998c5a1262904c62b241119ae2fc866a80530344014526b9dea49aa702c5571c09545e2e693ba86530cec1944ef58a9e5ea2180c0751de904e618081388d1b11cca8b448f8c3e1a3208fc057023d11be316848e81eb03d42375339a67217126e6c61d2cd502460488dcc8f2f19943cb437389c20dca290c4d90a41506603d9520a7d7173483e460b8c3a182a335c66b2ab93fce3148ff28d7306ac35c41cb83964faa81cc61f283100a60d580288fcb40e43f250a98cd242a2a54d0392951262654a898903c22b3272fce5f14b95f4e26e8bb8af9b406c81283cd205557f625897cca8d3183cafe450d8a1a3d22a2bd46928ad5f46927819aaf9f11fc30c57cd894a279abe5c4dd22d95aa61a996a8af93109c8b657c789be48cabe2cd4109c62b5abe0c67304f95ede09a916708ea1212a8dc46d09e2546abdad7b709c65ed2bdfd7bf2f8228fabe1c4d9155d5f0626d8a42af7f138c26e8b38af7b291c2718b3caa0303ec94553bd9312138c50452d3838643fa605d3bd25a505860b08c0b09aa185c9b14c0b82c2135a5fdcbfb181529c6a8096f094db29b49f0943894db29b427084e3184929b653684df14e12cfe52484e3167d4c5619f815928f2067c85c819b011e14e499e9314af3b5e7413e40138c7e004abc8d79122095eee5d384db17555ee655584e319e9576eaed87d8af6f2b1426d8ab0af6b137469757b38c4619eabd8c34d16695ebe8cc867aaf5b0e94a0057a18ade5e82bd5d7310a7d5ea61d18572848b4ac412257a78096013c0d053578a964d5c1c19484af4b0e94bd24245848a0a7c13e57a58a960eb4bc357a397160d245ce5215a5624852513c96703aa077451357a188f61862bcfc1c322815e769ff8280af370eb492c5799a2a64d042bd48e3874e238c9f6579786924f3291ac5d124695e561319300af2749c410852d3a5a6357abc8c47124ed5e3e30984d0af1b13b45a445a78b4e08fcbc3578b88e21862bc4cc5d00655e1e83494bcaf070ac4b5257818092) (ReplayFast.packedGroup 6 0x39141cb849d15c21fac3f758098baa1b8abf4c2572a89578e1a088f6a87f4af4163953724ba547c1a68ddf218a175c0da943f2bc54b1e30d97e90bf617e496357fd8a8e0484a4483cd1c395fbe0ea89b2afb3199435757af8a8a4ce2bd6c5cd2f5951d62e99854a83b151ca3a4ff38baa50726c1cbbf09c62982254c4a91fe51fbe6c185f90c061fbabd6c5cf17793fd62428c5d1fea120abb6c47130352ab6bfb8aacaed70e9cbb5468b867e1a2a5f8c55717e158b626c97eea93f1564c0c52ef8b9e527a89dc62d2c5903d602b80f4a13b0cfc84e476589ba1d926d9c669248120e697788388b9736cc2e541ad835a44eab9fc0c32e7d5c462e696f2ad8b18b4b62451589ca1452a0cc0db28315c1ebb69104aad7044cab556ab872e123a721ce4322d95a5ea788b42ad03098cb0c986b3012006400e923f2ce61854c299280ace73b24b5883f8ac67098c76b56278c46199461a5121a24245b29b1d3630a15585e8529228ac2b0d042e988f68cd719acb40916cabcb175497955c3858646bc36b412f8a963e441d294e3025e5e92aacd2cf08e22594a3297a4a9c74b3c23894bca8ff46348c885409e830b447a08334848b61841224089819a0222a3cc4ff07ea495a9acd7fd0a854ce697994e325c7174caf24c6198c22e944f995c31535496653095971509445e0619116a0db08fc188500d8c2649642444c438c264032612c48518ba4eda610c0190232467a5f8c2d32d552bde9ac9191060d2bd630d963281cb513c1d2961b01ca0eb42a68af52fc604bcbc34af5a89e0e94b0d80e5075a416423891332fc508ee11d980095bb5f6425884a9153d1e6e93e8af281cb039499c944f15ba00941cb861b15ea2fc457b87b70f3619a49a1810d18423094a3f874a984b18fcbf64c218c4619bc2e78c2518221c442768c20985b137c79b4af797ee2fbc57b906c8f37310c3cd8c2c97e345943238c430956307a57ace3715ea190a57bcbf10f362fda57acb710f362dda56ec0e50c7e4b8c99c947904ee095c57b8af515ba436c5815315a7a25004019848126294ce631480e50c86513c1cb80252ab24ce43db87152c2e58545af879b1685585e587879b16115566072833f267218a431f80250c86585caac55779f225eb2aacc7b520e20d942a6944f062a55dcaac97af0ba6170c99b80b100de39eab0bc0e504ee0974c2f80250a9a513cb0d93390c52190c3da9071067e55dcaac97af27ae174c27285c32a8e20e41fa86a700a260caa3cd44f075a0e94b0d833d2c2e51e42409400ac2f1534b4b5615a5ae3b867708548971f2e4c5c78deb1701573e2bc92592b9d56ee31f834aa18f115c863533981ca18fc1a592e39022513c1d683a50a9a59ccb0d92e3053a0b0c19f985f03da023c98380328f371ef434887b70e821e6a971c31930c94b7e2e79710a59b038414251e38ba65cba8bdc45329722eb27fbcbb508a62f0a768c6691629301e2e78bf08c7b115c18bcd1308a634ea072d44f074e0392135c3f127663b24b4f844901824872098c33b04c64ce2072c0e5289e61ac31f8315289e4b7c1b293411cf504be13081b323c6176c1fc410b97e64a4c1dc8bfa81cb109c31f86410f7a1cf44088315021611c4a27986b0b6e0394097845f06ca0e5c911806f015a5344b228f3f1fee4a4c603845707b504be25b8e8281cb18fc18a944f26823a0ca27863f0a9a04bc9a088110b6e109c32087b520e259cc18a810b08e261ac1b284811da2039409886750a724ddc0b5c7f31cf503962388611020e4b3426b85d30bba0392098c8112ce618fc18a944f30d60d9479f95dd04d6257cadd91991cf504be31f88110b6e3a8421386410f6a41c4b398315021611c4a2783a50a9a3e44c3583652c3600ccb13826103660994b9183f52c2e174c2c882c50ce6039488286df021a04c427292e3025e45ec5bf40e5884e0d94240982f2682619c4af8e7b058603949bb87f28217513c1d29707289e0e942a68f9130d62044130810b2c3600cc83483650a9a18fc242916729c203f418b863d1e7e403c93c87f3263e0fe4b9890b28217109c32087b520e218fc130854d1f22513c1d2961b062e12040199069084e61ac1b288112ce616dc9a0810b0c2205ac96685d330ce257c73d96151cb660a2085c481074a3cfc93c83f9305e0304085586bac320134b2f5869838a0312c33d7af2b7561969a0895ead2f0b5cb4b58638bf249eabf1d7e310211e6e3cd8ecd2cb95c8eb399722b0c34ac411d91b6b0bf098413b585d811e0254bbf94caa6434c849a255778f821cbc3db871516062c54abb8b24ad2f2044b399696a9a74ac4a69585b89c628ea88ac4a32229425e74390971fb156ee4d48a4d164a2c0cadd8b14a5bf2fcc25292928153471c05492dea78b01fc03d80a9016a4f12c2cc6e7235a0a02257c4af134e2d342518b5cb0af11544cd58558aa64b32c29d65302cd61262e78d36aa0f6124a8358518b9e173465c56e58b9e5b92c27d84f1592136c55a584f89c61374699584d9d4216e2b45c2bb2d15601618d9804b097091cb399428895f612c25784a11339612e5a384a91341612626c84df1671462e15d918ab08f199c33489d6b08b116c210583b84c660eaacad5951a3d540ea8186aeb00b12dcc02584395b2138c6a1583db07a14f2c20cc4d1afd2abe22b8453155d)))) (q (q (ReplayFast.packedGroup 6 0x3d142b1417587e25e4207ac7af306e1f52077d0af27661c742e98826817b1a34238923f2b3a3b1202ec0bd00ba03bc07a80bd257a086c0a5c33b04c6065cb2f949f00f602649e894a92786506207ac6290c861ed483887b90c3a03d40a585cd0b962f64bf8940a829718a432187c10e5e1ed483882630b9a49f426e814b2a3e0d341588f452976065a0a5cb9b07e211c492b866b09ca154c9108ba081eb294c53293551bd6174c0538a6081df017405e80ef01ea052c2e685cb3016310426e97c8829702f402e80ef01ea052c30e866522ca1edc3e087b90e021cbc0ba85cd0d5e15540be821b2ee60dda0bac2df05c60b1410d82ce8297303c2e586650c461734be58c0481eb02f45348a77105e173413191650aaa527c3e0821b0e5e3a6a077c0bd0c3a38dc5bf8a4f0c8619942e687b50f721abc83884dd14ae154c254405d82ea1b2c31488a10c861edc3e087010e2a1cbc02e92d901de5f744f092ff02fa2562077c6290c861edc38092d90f6a1c2c45092bd043e089430e89cf18c21c546cb86690e024b64163862906a615842a487b125720bbc2a28f6d02961eb407a86f680bb18a432187c10e5e1ed438590710f6e1c5495e822311420b1c05e901325721b1c4158669215e4194b7487bb0a8e3abc81c80ef097a0172415ca8910623b62363c6290c861ed48388a9b14f21b1c54b46cb82ea1b2c3db97ea8d9727144e686cb1056299c62084dd2e31299e57091649057563c5ff8bf50b9a188cbe546cb939a1c548098a6714ee29bc41593d72bc2173425d86ca939b5fac38089c50f821cbc4158a7115c2440408989cc94e31e2c05e8bff08e259dc33583972ecd20ae38a8701138a404c5338a7710560dc41b793d70f96476c8ad80cf056e06ac2eb821f0de927166078bed14d24d0c08989c482eb02f471b86430f6e1ed43e087b90e2a41c4385872f16d629c45b6958f171e4194b7483432ba20b3487d837106de01640ff8291019e1bd45c981752e312e4e53285d726a92e3e30e8b8914a21734a8c4b6d87e242bc5c99537160a2e3a538cba517025bc45388561029259fa5b5ce370c861ed483887b7017a2db45bf8b6b06924eb43e5971909ca174cbaf8d2e9db337aca1f46c78aa61582077ca7f156e4194b7495d1024e3db407786c69d37597c167809927a139369aa98371bbd29c65388ba49c87098c1b54d2f949e13745ba453388e214cc865405d94ee2b2c31485cd00b92dc612d80c4960b174c9144abb8ba6029a558cf0125c64c122e5c3f11d920ca430985ca94bf154c40d4a5796ea206e238866ba76649cc2e9954c8ac345943db871525ae15242e982570b8912a65ba8b7b244211c4b0340bd8aba02f2237c263014e17741b542b98cca199c5ab40bd817a005410d95f8817b02f45cb8b710c52295c00a821b0c861edc3c597ad0cd615a4be9839712ca12745e197ef274102f600a821b0ba215542e88015043619ac2718a65002a086c2e891650f6e1e2c2b4839d0aaa295200ac0e5002a02f45de8d410952039405e801519722ac42378d3703ba5c3c63a82d1057112a607280bd002a32e4558846f1a6e309c6a081dd284a5ab49d0810d09d212748828d2e88df005407280bd177a350407280bd002a32e4558846f184e4594570856118e911be9518a08802b02f407280152f8a206c07280bd002a11bc2718abb0c4e190c3e0872f0f362c1200ac0e5017a173c93e84a917ce1fbc0898014895349f456b446f88de390c07280bd14be393474d84a914613a6e05e80e51891393607280bd1aad390e52f80e5017a2f9a52fc46f09c6589a237c0e5017a206c52f8a73157611bcbe280e5017a0b1c1a68ed9277911be05e80e514e60b1c55d85cf15ae186c3328e4d069a11bc3e3481b81ca02f454a85cf10363382629c4a913d92c163da90710f6e1c5452f8abb1506565cb4693ad02925a4c562446fa0e21c2c2374ae18f6e1f0438087150e5e595a546c25715c1209e3f093548fd71994c0b479b85a20b3a365c61b0e4e1ca4c31874a8573077419d862322ca45bc8e087b706820ac43659345050a052474d418183aa060205ec0bd05721734b4b8bc285735a0405e85cd0f3649f43f591650f821cbc3db87150e020ae4b11965716111fae5cb8c532686044c4f2479ba2ca1ed483887b70f16188c5468a572d0229f441396ab102d1586168965f2c324a0491e8197283200640e181672d6213fc1fa978e859f48f4884819685732e144d981d52e1d02f6b4080bc844f044c7c640bd857217443f5855529e20b3c27184db0f36089c05e856115962b1c86d834904ae1f2c570c5d32bb915862e894f10f36138c0728cd9093a191c3db87b50f1641c42b09601104f436c1a4906a817b138c1cb839d0fc6259491f849d021a02f454f479b89c628e2167c5d129e249f496387ef072e043491f958f1c850ae63f5879b0ba22b8458284e32fa620a44138a6508e245941a4970f0f6e1f049eb87cb0e2a1cbc27284350356460c26982b9056605243529581248e450c1678258960b19a493e91208f371fac2e88ae10f36138cbe98a6508e245941a487b70f7a1f049eb87cb0e2a1a4439784e50ba6460c26985e50292522492c96fd248d1e6e2e8879a95c3294440d8b928fd71fac2e894f114a62e04271866922da189c5cc47eb960a19a4c2d85d1258e) (q (ReplayFast.packedGroup 6 0x3c0c2d68cff04521edc380906d0436500c5d4506d9e0616b48ab8cfe9e07304c2a5835b0aea15ccad1821b17524af467f8637298e4d5a1adcf0319fe5774053825718ca0d6c60982290f6e340438a854886b73c0c67f835b014e31940d98ba920da086c6e78d00a0db23d4bd2944e86b70d6c781cba908b6340467d8b290446029c632967f19491c86aee82a530a91aae15d942c88b75d4c946435b9a0233fc5948cfb002616e417291650f7a1a441ad85d30baa33f42a9863b2c2e16821adc5cd11e623bc3e58f030bd217ac0db842b01a60a3415d86ab0e425aec1ad42918c3a187c5d74219adfa11c4307821903e647e4b988681096a197c24582910eee422c22d83a92dee06f48348e5b862630de30b860f20d90a4625a868108e260f210cc2912a6211c410c848b096a1964173933d2ae642846f88cf71d090866b9796fd0c2e11ec10c919d1cb6383c61b909c84335cbcb7e847325c241a41d7910f04321054ab981eb2dea116a10cc29108e6185c3099287267a0862887c2092601086610c8595041e171210cd10f2c760862a98c4730c2e183c84390b5088a5b2c99e52e1ae5e11ec1d4847308e2184cb39909c8523183c86681f30522196c3398e29033e0554b4d973a8523183c866847108f64cf40f992e1067e109433a86572a620a42b97d6fd0b5a5c6423d91fcae3311cc30786130b5a521423a861709160eec47d56fd810201fc30985c8ade31cbc384871d2cad5b3e5da915b18e15b3668f8caf069231bab5cc33b04c647d2ad7d5af17295aae116822b006557de1898639063939ce27696a699af269c4ca90331321289e30c90a7020e2032145cb2316260d245b441f985160934739400583f2001412695f692cf259c51381d719ad5546aa88aa29bcb19cc8bb830f0505302e6f28c0b1aad4e2e09f8e3e95eb199457a520bb01e482c9c555038b9a540a76cced924415a5e94086151d9159fe15d896e9e8b181cbf48f44ac971f84b3d562794c208ba97dc39d25e64bec2b45473a0e251caacfd59f26f5587e19d854d2e5e098c7f8949f29524f441578e42ac33086c8544d8f8c3e363a558c7b70f6a1d9c8388ab0a42b164c94f423ba56208ec90a55758436461e8b480e4a2af5a840724dff865e4a226f2cc0b230d378699e913522ae177a09ed5751bc204f40a08dfe9bc337846f24e319c623a42ab0c8bb142146668cc9560ac0f3a341e88e8ea6a301b403580af26a14676061919cabb7129c5f955c3a3ca0f2498197aaab6701b44c580df1271543e0d0950f033d5666b4d80bf21215656152886704fd4cbe99783f88bcf01b407185e6aae74cf4970555183ae07546544f4787920f1c0588f46aa9b18e4c11553586f60f1a31ed1cf20410a4622f85031d023a1467b82910c7954c6339958511cb067c0dc88e4a7bf10f42ef50fb8c1e43ea354c4490d513f4631393de9f9316b432e4faf9f923f442f28fae9a4735fcc20974d19312fc612f8bf08523114c69141ff83fe0a4437a55198506396c1425481a56255cc199526bab4600cc116926a955f2abc5514e23845a0eb49cf4a718aa208ac2bc44a18c263e4483444698cca388ca4084a10bc211a2155c2ab14e1543e0dc969aaa0b199cb6754d58fda4c0c88f841ca9a318e492c54bbabb619eaa1fc66709ce4bbaa0cc54d3001502e1ee946aa7870e9c9cf507ba0f6554401053bd8a9a4eca9d0c4ed1033147c40c9220a71319943338d6aa60b5e6c80652ff83aa2ae297ac4710a9a5e2cbb68dc120b1366e1688d9b06694b8e0cc8488a5b30e8c1d59058a5af0a749c452358c3a48d295cc263247a0dcc1a087e10cf949c65ae84e11495496634092f49da31994768521da7ba117a90cc5d32e4d1cfe4d0899d134a266439f899aa42f18e4bc9830686f74aec1bd51c1829a57828b5d2bb0d19451637e90f0a243256492b51058232535424444ff89fe0fa490e50fb8c26185ca7c50af87de572a851c61d0b9a38da39fc39d0e7e5ca2846d52d28020ea408c848aa0d71994acc503985a248f2809c6652d7138de31885d51c6d3e361ee949a9e034294b6684229db34514a8b4e3789da53226eac33b307534be93993b31d8622947b581c51b253186aca8d80984334a41dc8d42955b5fdc5564bff88e253425f6c97909ba267a556caad2c5a60825c9d77f0b89216683985c9088621625c7c2610f612dfe373913901c610925b6c25f00452dae846841e953702546104a97847e485a53cd5dd0b92176c1c84a77816e42d2538c36924e1299ead9961f01892736380871509791b2e02e855d1056273424e833f01364b144178a670a7624d40ce97a701f6471cb8a86ca94cf20bc19f92c52a9629841f88861045e471c1309301053a570a530c0972145273631f89cd063629824e6c05d067e20ac90c809b067e0bac4e64a618c7e1574a9a4a5784c23b1a527d77f0779273621284810341271630991c702b622924acd64b0b85220e1f78032905f026c19f966b1d8e215c49a819d04ba098490380fb058610849958424905718fc2ae85b93009209e0ac90728d8f0cf40b0c6c70c2605823d8d54710711ebe21b92e08f5b0464a824791a0d24d72365d30110ae082473646c787e254c20b0c3f1276637540b0950e8d4f00c48b545618436220a25ed1010f225782254d1cb1c561a9a0bec21b0682) (ReplayFast.packedGroup 6 0x388490a8fd39fde37e47f38e5701c217947ee4e219bf23f9c72b8fe3079a4d047f041fb870a16fc1d78fdb0ae207ec7e94df981c6395a358c16f02e63e5407d86b09ba716fc7ed4d81a852531a4a5c61d129535ee2e9845a875716b41d54a338c660d342ea948e8e8b026c9878ad907e24ecc0d985c70c261854306825d114a28cc3a282849adb067c12b937e9ab30d249744d43867e4594b8783490f6e1f040e687150e5e45e41b782b102925c5c9804d1b8592191c97292a7228a1f02671d1010dfe4534164833f1d8e215c12b82b1064e47140a481cd22f132761a18e089897555c8be8032971f1f640e689cc96cb19648004ad982b611e44524a57867e0a1413e8095171d0eae31c92310a960eac96c86192aca50a491649ef8c6e196a4b3c96713dd28ceaa591b309a10e8e4b88117074615347f8961b2d56295c01943a3874642ba4b8d61b2fcd07960128a9e83372d940cd8c9d067619d43418c4b12e2584c25093ed074e066c64e833b0cea079456c8ce326120bac29c8d1b0dce28cca9a81d51bf12d9662581e515b2066c64e85cb1ada13745b24c4b83ca610c0cd8c9d0676098c5b2908b0a9a02bc5f4c29d2f392d966c086651af641b45f447c38b9e38820f2c1e5069514263e185090b8d07965f4819b193a0cf4671897116ca0d046e98d6d1b020d3462582d1066a0ccc0ac907709b6350c0f28269211a3564278819b193a4ccc671852b0a7216bc75f814f201507960cd8c9d067a25c49999305074e45a46ac820909e24234175852b22a6346ca6a81e4a0ef066c64e916d033632745b28341067a338c6c0834d18960b4419a81491ba635b4333861f0f8e437ca3190a10985374e1a0819b193a338c6f98c4b069a36025b2cce30c3e066c64e833d22ba2d946b6815d20ee475c6a185cf224607349b0966f021a374c87585ff0c3e13943e78d8096cb199c671915d23ae350c9008d7b0ba2596c15d8b64a403066c0128c9ca3af45740cd8c9d19c63ab48b6c5cd004a35ea756c61f2246596c33881cd05621c2449a8ead10ad45768ae8d43013619bc671819b193a36040128d7b2e76597c1588605043650b41b78c4b0e52159c18e90faa2bb066c64e84db1ada455e0ae8dab24a9066e0cd8d80a28b086c3979678a21f0cfc04795ef1d3d3826704810d22021bfc380914d0e4e490c8ed4e0981360cfc49a819f039a5c723d9d1012f52456a0cdcbe919c60d248a282b10336456c8eb87b30dfe435412b814920e2455c6a19301221d066e8878ce3069248048ed871d0e2a1c9c8b691452ada033c0e6871721aa440401e810d229a086c158861f0cd20c7c0b7833f10ae066c6a1972b09b61acc6b6915d02ae056c91f92630266575c70452018436095c8878ec722b94516671834906de1cbc8a2515d99c60d24887833f22ba4804397871d2ada4a360e684bca403443c19f93f9228b1f8430f8ce3069219a41b7896f0e4e086c38a91db2bc2095c0a491450ce248046a185d11af609dc88752019d8e443a8a2c2570436338c1a4910f1d8e350c26d9144a2db338c3f0967b1ab145766a18ce306922fa437f90d520e24534af0814922af2fa430f85cf116a45166b696932289443e671834917d22b6494b8a32a1db0d2404d90ed0e4e1c0438a910126a65782876d56d23060734158917910ae0524b6850a189e23562845c26328311f3631783530f9941de3328d80a0db5be45b24fc98cca50c2715c61f25810ede20a8507076e117c8e58e2b2656247a7bfd5390d9655ba7bed1ed2efd3c0ebd88af89dbb581c7484d01915a178ca8f4cff89da4f2ca104a0d941a1154515485d899a217267ec2e5024a33fc32c8d0119fa23547534d019e8e0f1c01781351c2533fe67f8f47078e00bc09a8e1699ff33f446a8eaa99fb3dfc32c8f7c99f7006c90045a58b4a4eaa674c4b90a05329608c90689753186c5d44c658c6e5262609c2a5077d2ea6338942722d92ca68769100953f15347f8833b0b96098c9248ec9302a52a49e896092502594c237906f1dbd244e278800e90cb05dc891471f824a4b4438f870f09ca1ca443248f589da003a479c6371f9123be2a6802504c6513c0988ec330d50bb631782ed2a4e1e92343c2c7069a53b21f0d0fd26ca19f213dc54b0b5a18dca42891301860ab485a928c846b08d4b3d400f97523294680800f19fa17540078cfd04f60d044658b2884f70f8413d868718251ad616894d31e810f861f08c65001e533c10d86b52ee6523a35ac34d18260d04343c3e1207231921f0c00f299e0b241a483e1264e19ec10d87d90fc21c5439796f12a8a460c54f8257056223c21f0c00f0baa33f21adc34120710bfe3539672801f329417f8d0119f6003c6328ba9165203b6111967e801f23d460982ff1a0233ec1ad85d30afa23cc4778ba926aa1f8439787db0e1e1f64380834d04f60b1c1f097c324ba0dbc1b8821f044a43148ae81a72b9203b415b86b5001e1a1a47ad03906822ca417f8cfb0b9a0d6c2e9934c861317ac76e87a885ff3c0c31d854b06b623d45d4906d0b2a16b490a8cff2116173c6748ff11a02459483b87b706821c0481c8c6522b6086c2bc92d907460c44184971b05fe00ca845d06d0b5a33fc85087a10f72422a850c35b0ba62ca42f582bb1949422e8b28d00a0db152cad185731e0623d4bd24f039826))) (q (ReplayFast.packedGroup 6 0xff64d789bb138226cc4c886a3057626b41a4856307f91b6e31b85ad219a26c4a3e89b313721144a5984df136a270436acd7b19fd1a9634084b50d4a26f4362c5ad13dd1a9640086a52a5a4fb4b8f84752d551a964da862d1366173ca4b84e52a921b7c23888908ac711c44e085cd07c626fc2ae84b5123e26d4316856325d2112c49c921f09ae2294a25456387c626fc25a855d0ba617544de9727289648a21fec9af136a5524b53437d87c626fc25a89af0ac60df41fe45638cca27021fec3e3137e173430e83e58ce23cdc397844b06ee073449c43e393820f8c2e691650f6e188c332861d100248d43a59775136613644bd842d136d0f8e4e083e3136e18fc2e6861d0ffe1ff433291650f6e1f0439789af0d4a0ff41f289ad0bae17649eb916f06de1d2c0d580cf0ac605bc37443e389721b5436287b707c51b562e697f524fa2702362c63f0b9a18744d789c10d4a26b46a1976112f51b0e2e6861d0d5d1ae69878471247e103445243e387c6190a358c19111491a964df89af07ca1f2c8b285d30f6a029c8388eaf13790ff64df83fd135d1a8e4d88991137626bc15d85d1073a114c9da821b2cbe065c2a9869f853a46d234dc6e310924eea34cc9b10d361ef434886988d373f444da46999366114c2e785ef06fa26ba335c3b919f9184668489131a3d15d6abe85748b4b0b44990427584ea19d22c4c62b0c6235722a7c54f0af1158e33791650f6e1c543c58349270e174c9eb84e5306a005410d925302925604923860704ae158c1df94368adf54b4bc4453199ce35e40ee8ada8a2b459ca6e848889fb459ca6e93d889f75dfc05344cda8de0e9cb1a900c890f133c83744619bd22172227c54d1d9208ac116961d07ee00ca217c4e50f6110b62388ad91036496c8e3440d809203ec0c7811a880f08cc00143ff89ba4ccc4bd43e586820d341f243fd8f9654dc1a083e5869226ac81c89ac87c7189c4da432d86820ff419689ab069a26ba196c9b50c5a0cb44df847107c90cb64da862d05a20fc431c832d0c26154c93988a509ca378c1f1432d8c5a0fc476193b30ba6508433c89b909ca4db419684d487fb26b41a489ae87cb0fc493988a50cd613946f186150c1a154c1f1c6790622174c95885c686fb0aec4c8436d80a60eba149c6130ade1222146c33f013635b476342378c4a507c2c341fb812a0a020fbd5d31d11079e3d18d8683c71994b7c41a98ba6523a0d3c21b11f505ee3e591650f821cbc0914139869a523a082c7d70266041424340db8a2a3c9c7e6408b8a621182043d7690a05011e16c9280808712e4283403b8c2e0e3a01bc05100fa062407d93a70819001e08d80ff0905000e72b806d215e00ec7f587311f5637e47f3851908563884063800708b21d5434d808b006e3d343988fab000602b40b78173008d001e6fc8fe7080e001c7f040379bf23f9c01d8feb0e623eac28c842b1c42031c01b817b00523f840039511010d001e0018df91fce02c41fd83ff266e3f92001c03b0972494c8578003000e05bc08380ad02ca395c06f8fab02f6010c7a64007a11642847838df91fce00ec7f5842b0006388406385190356001c7ef81391ede00a47f080db09f61dcc35b95c91e9a4c7c72b40db80763fac058849520ed00a620395111c21001e01d8feb1bf23f9c8508f07000e00a41b683e4800f00ec7f581ab1bf23f9c28c80730856388406386d50dba07dc3ac84fd08b219dc1ff8fef1fca16fc14980070d46016c7f1403b9cae00ec3988fab000602b406b8f0701b605cc0bd8f951e9a5914021c04326b5036e0fd8fe11bf23f9c06b8f070076000c3988fab01b6384434c86c3034e04e4b9c91af1ede240c7ca41a79bf23f9c06b8f0703f63f84708869f0db603847ee803b00061cc47d580db0c2a184406380ad1fbe0db454781e300222bdc7b7812514d100ee72b816f03f63f8400187311f56036c30a86111bf23f9c06380ad01c2035c7ee8f070076101c708869f0db617947f785a51fbe0db414681e7089e004483687d281b706a40d38fdf02723dba023d6691f29000e02380db1fc642847838e5703f63f846fc8fe7080e000a0fdd3411cad000e06f8fab1bf23f9c2148e21018e02b47b591af0a1e12e422c87550d8a1d0c34d81fb085a379c0018fe51e9a133435891951f2a3d840a841fb818e02b46f38087085a402a06dc04701623fb467c91e4808f011c7f58df91fce146484540479fd6036c7f190a11e0e422c7e9807300b637e47f3842b1c42031c0d582370d721a943a9914308b2395c1fd83ff080e03847f28fe11fba011c0fd8fec846f3f4c6fc8fe70856388472b80e11fba0a341448fdf1fb608dc3ab87550e661d0c2df8fe506fa0ffc2c4842f07c612547ca84b91ede0cc40b642379c4237e47f380c708b20ffc2df8fe481b73fac8a280db1fca395c0708fdd051e0a246e98fee81b737e47f3842b01b61d543a1823707cb3f740708e56846f0a3c7f68fef1bf23f9ca1182371fc1036e7108df91fce031c22c83ff07fa3c1c7f080db1fba0a3c1f25145800e42be78390a181ae395a003c00721173eac398c0df1cad0f967f794231fd9001e0398df91fce3fac215908b0e621ae400390a51fca0ffc1f2508b9c4237e47f380c70ea611641ff90a51fc941de8e78fe2a0db015c7b7500b9e9a1ac47f24e219fda) (q (ReplayFast.packedGroup 6 0x2f7c3328ec9067622345bb846f02560b64838894b17b65a042d683932d5505ee5f08b9d069a26d45bb412981de2eec2e78b9d02522f6c0128bad15d60aec9fb87a90e5e501c8af412981de2eec2e78b9d175a45ec1ce82ef17c205ec2f793b50f3e1e7410d878b0e2a41c4b2f8129065a501c7a242efa1061a0c04180ef17762eb41ce917b0c3a15741748bdd0b9e223431b8be10cca0bbc184945d26150c2604a855308e25e2ca71946505aa0fdca99985c85df2f84077845f177645ec2e782e917ba2e745bb862f069a4ba42e980a724520d94254903482572aec9aa40ef85d22f745ce888d17c204ac5bb862f01de2f6c2a58aeb0576599409c87270ba61c540f285c52faa0cb2077c5cd0c3a2e745f0812b16ee0d34317866505d22f741778a5d01de0cb405385cb0ba6516488e40ef85d22f742a985cd0c3a19945ce978501de2f42177c2e917ba154c2e6812b16ee2f845ce82ef04ae098c196854901de1c743f090492c510bbeaee93010ba60ac4892935482f755045ce412b97c20ba45ee8b9d111a26d40958bdf02f6174c1778bd107562f6c2e6954125f90bbe5f089b502562f7c0bd85d305d22f742a98b9d111a0bbc196826305a250bc0f292811d92594c5ed84870b9a4c0457582b106110bbe0bd85d303fe2e7457582bb22be523c39585ff0d2256042f5814d0b9a29741d18bda83ff07fc5ce417b85d22f742a98b9d014e06cc2e293b3065a095c5e8817b03ff1c54393915f15d505ee1748bdd0c762e7444683252a8a05240a682c514ba186419f809b02a332940cf412b85d22f742a98b9d02f64f5c3e5916509ca174c3db975f014e171438a8bd1065a095c19284bb24f903c69aa87d90e2a5ba40d890650fb61c3c1a681392ba24e1417780cf1eda03c40ff86f70df213dc27986b7225a05440ea812a85d32f845ce89b916ee37ac5d687db0f1a17545e382e915d526e65f08b9d15d626d446549b78a8e17342ea87d90fb61f743c5878d0d22545c70e83cd0bd126d61a09039280d26ce19d8e428aef18dc2d693570aed26c61189474935f50d411749ad88e248fc9879677031e22924d5cd8126ad26462e69848840b199c338871d2dde560492384f3040a1bd24a8c61f2529244e10d88ee9183113c47742f79bf60bdc74a4891a41607ccb9885371bdd212677a926a861f46748bb80e9240e0c3ca2147ffa33a47da3fec5cf27ed0f667a986591eb90cb6448832d19260f6410d87a381ca12dcb8f43d9865a324c42483d91922189432087b70e021ff43d189d88ffb22441d18c73065a324c634884907b2324431286410f7a1a44af28c948f472e2ca3b8a8087b30cb464988490c8e1edc3808b8b065a324c4248647065a324c448854b230e086c1ec863b0c3623043dc82dd05c60b14086978b190e4f54bf38c7287b30cb4649884911222fdc31486410f6e1c041ec87a319210f663ff832d98b20cb4587884911221ff41ec895112250f665878bf711221ff46488233057631a463984530b9e17bc3d086ef04a50cb658782bb18d221244488639065a31f44a88c7308a6173c2f787a10dde1cec12983d904620ec41dc933f192125466348b0f13b231f415d8891074e48c464883b912a225ec37396e092f739ac32c8e7692a35d0cacc919d029e4ebc1e496db1c690cb64608891161e0aec42489130b5a0cb475d9009212a5c62489cc69161e31f415d8c910772244c8008f471ce9244e8ce814f07923a9a481c2bb27ed2126634884913b11ffe5c587ff161d22465c58c8f18b22c3c42ec2230576095446786ec9093129c63e47a38a961e8c8c34801aaa6461a3ffcc9317ee08cc2be8315257a000c111984b191d1ff65fb8c590b5a0aec64a8811043650b45c547a38436500c5c547798e025f0a3b9c5d52915033648f84b52a0100a606680288113413c79c808920a91d5e64189df024a2ff23aac7010e4e4e345aa4743a8e2434236dc61f006d1a9695e89c88d33173cbe34563a2b600da1ffc4df21510f8e2459329000d0df62a681158cea5b54bf34037806e26fc34c8037138226fc31186430f6a41c41f189bb074e4e7c1d1897b022a0ff44db89b506fa3b34a4643fd88e2134c91f9435276d0df64da8037138226fc31186430f6e1d9c4db954909ba51aa08ac037137e0f8c4dd97db074625ec1d389c10c46190c3db876709ca04542e992790d720f744db84dd28d626d2196cc650a96120c1d683a5297a0c4a01bc32d006e26e422b89b0806f26441be89bb065a112c4e084b50d025b2cba0893909ca48244de8637136256cc22989b32a5a0ff41ff91c3123e11c401b88a487ff27044dd899109ca48244de88010162293a1fecc9f12ca44621bec32d08961b6c4d8845708a626e44d984b52d9624e41d3971f2a5a479c8d58c9e865b27044da862d065a26ec35286db137225443a189bc865b26444e0832d137a4824b4e954912a20e5cb4a432d87fa17344e089b50c5a0cb44dc8951296643242e9972724523e344db432d87fa26442e689c10d0226bc1be82bb0bde1e743d490710e5e460c8af89ad065a0ffc4db43fd936215744e083fd0ac51d0ea598733a74219bca4b47318b9a1754a0e94cd0bd11b7615d955e8d4712849f64563937226cc26f85d10c3a11444da94b320d50ff61fe89bd137627044da89b313625ca43c487792839) (ReplayFast.packedGroup 6 0x265466b8d85043604343e880e487bf256c1d39712873f1534a3740f7933a0fec2be80f703fb12d439f40f78a8e03dc34089a90baa01844cf8965072e205c8938789089641c4b43853c80c3136c23684f119ca48843ec878b0ece0184a8b40f787f6151c31885d10c3a1fdc4d084df30ae23d44cf866708da139c920950506721adc96490ab25e242041cf80cf051e1db40fe918901ee06941ef48f592ca0e5cb4e89a8828729245808aef02862692460d5192b09228e0f08234911b586c46041fb867e07ea445c8412b29216e19f8a9a8f771834621408b81ce022a2abc5571e65162631285888f37070c6ff43bd8bb60ef22a8c5512e4504be1d3812e8ec303e4a3f46f9b09a16da37bc6672a351ade26f92be8c6b154c60141278c6a049a322ca712fc917c608984e128d9152630487608a2f55b487c96c287c32c5c4cc8517165a0f84583800f03c208d459a45178a2e4a1c17443e193322cd417485490d022b8c1f08af9058e003c25a8b171e061c7a2a4cae307c22be4163800f165a2cd402a8f03162d0f860078b170a920d0459a85f107c22cb22f8c2e90396145a2a4c2e9162e0b4431c8517067a366c35a8df31e82579c595823f02922cd4007854929fa2cb22a4c00f09e211b457185170c3e0ba442d8177096a423459384db29b65caa299c4fd1ee5145e2998af90a2e2cb458b8a3d03ba2cd40078235160e0b4495c4533801e28f428b8b2d166a2c5cbff96ac8a2f266459a8b17147a0ba43408ae302260754a75924d160d033623880cd114913d62e6816885d30ba45938b3309ea086c07281690ba22cd400a8b170c3645943da87c10f7241c43978517160e4eb48c188b509ca0ac452b8b2a8a2f2ccc27a821b166a145c8b287c10e5e1e6c58b451796660ba427a821b01ca004a27acae316660ba4593817709ea173c5d4444f85a2113c9f244f585d22ccc593960302d2039442d84db16562cd46e7844f160d0ba627a851705d113d627a851796662b8c42d83a32fce043459a8a9f26862c1a174c2e902d113d627a816885d32c5c2ae8b33166a173493e85b9301a145c51e84dd1656003c1748b070c8a2662174c55d10b60ba228bcb3522ca1ed4838885b001e10b4595948d0ba617541008b310c76154c99d8e5889eb17345968b351666188c0bb868321065dd451e427b8b5a56c413d44f38e2a5fa225dc5cf074633ca254cd111a3e31bc5548caf0727077411a433988aa30b2177cc1f02d20bbc1c98c11095229ac25d8c1d01ca45943db87b90e020ce225dc5cf0c3e16b460d84bb182e115426f9012897712a49438a6a8953173c30f817709c649f43a58c1d0f3e1f642d68c1b0baa404c910965d08961394b658c1687272be44518169072616b460d8c011196587cab14393983a16dc8b2854b0f6e1c04aba88a305c60434bf342ef983e271c1778c1d0c46190c3db87b90e020e4c0728c1104360ce4a3b8a6a8673086c8ad8bef0c3e0cf49ea82e305ba305408682c502ba4a3c1388338872713344e38a6b02260b8c10d949d2fc50bbe57c82ef1802307c451881103ca086cb3f8bee85df271c57c861f02ee30442e782ef0d02300460b81e109be51ea177cc110b9e271c30f8177210629ac08984e30d5e435476982e2859b21840b341ff938a34ba0bccedb001d05a66558b2f02f234340b48c191a3223d49cb417982d2004c0bc8d1683970cf49b64169839605a40bcc681249a05e20e5c17905de345a0bcc17918d607fc0e58aa483ff27f468c8c6b06924a5c5d7417998d605e4686800f1a32376c739417998d605e460c82cd1a320d24340800f096a1c7c4fe41cb9a320d240e58d170c46190c3e0872f2b89072e9438169975e34640e5866f2e5a07fc0b48c6a83ff346416885cb20724a0468283410292542c00741cb9a1a0a440bb81ff05a2072c3e483930eda12a40ee8aa51be6579c68281492312003a254c29102ee1d2c393938d165d072e1688d0d1202136427084df1a0a2a946778df302ba495423894e7067a4ccc0e5925b07da0ce410a80d883ff34345d782911a3205dc635834927fa2a940ff84df1c1233ba237ce73001d07fe68c829103fd05a61a48e0902d22a921c9c34102ee2ebc6ed965a864b0b1c9aa8ddf0a2e431421a81ab04710c2615d83e485df0b4491e8d190c46190c3da907106821f2c75785d309e90ba623880bd0a66229493980fb0a524a2a0ffc6dd165d05a694b89fc82571534b0d8ec9101a587cb0e41299f2201aa078c5cf0d221d3c3c7931b073a5eba077cbe101de2ddc317812b065a5d54a038b9d05d22f7444581ff20ca095caee85d301e24e5c3dd82ec81df04aca0381ff17c20cb433480ef025250e45ce8bbb0b9e0ba45ee82ef2a8a17dc16285ff02d22c1488e42ef8256501c5f0832d01de04a4a1c8b9d1776173c1748bdd04ae2bacaee82bb0dba174c2f8948e82d30f741748bdd0c7604ac5f0832d01de04a4a1c8a5d0aa62e7430c846b02d2174c2e2825702f611c45e8417b829a58c492341698256501c196812914ba0ba45ee817b018603041fa85db06d205a45e8814d1f4105ee0778471072104ae077812928720ba45ee85531776173c19d92491d92098cb588be10ba605ec57a8bdf0c6e04ac168942f07360e42095c2e917ba154c92485d3173a03bc5dd85cf025250e45f0817b15ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x532c2e787b126ce25f491f84e3072e4ce24c0c9df12f21ed483889e11302275c23892749303277c4ea89790f6a41c43db876713c213c4a4685d324f20f74a3584dd074625f24bcc9e122ca277a3fdc7fb006d256e314927a92a30aec96f49018c360fec9ea80e521aa4fca47ac5472f86088c96e48ad800e122a40dc681096a33647a44809819a1a0492685cd0c3e420c42e89e7139e27cc4bf97110dee0e5cb4a89e88e9b26dc75746b78d6e00da16dc03706722804404874d0b9a173c0b489f503ca2744164854d1fe20e8c8c38971074e086c16d80068e9b0ce4500874d02d21feea7880cc8fef15348c3474d8a9a0ce450095750e9a03323f7d5b128011d3619c8a01257a271c3a687291406373c4e889e305760d6c1b7474da1aa1ee498c82dc8673278c19c8a03019a0aec1a6862f146604e41b789ff0ba61c9c2a980a70b8a1c54bea89d08673271c19c80cc8e7f187cb2d90a90ce20ac410d871d2b1209f219cca03006e278c39f816901da0ce419d89d08e7f280c404873f043659fc4e881e5089d1cfe47d88ef13fe5b8c4e8433993c60aec01b861f02ee1734b7c80ed13a24db44fd833909b213844fa89f90d8e260213dc27b11f515de2a585768d6f088c066457fae3e03922b0c39721aa4dc22aac5d109be5a2229ec3f1010e49ca247c353297d11463c58223272110de859895f0199102e02892bb0236511c2b594e087bf112c27296ca81ef025483440bb81764a1cbdf40bb896a11c405d855d250e3fd205dc0f7123e11c433784b5019a4a1cb83928b2f7a139407e854d0c320f8431086370c722cfca4b922108a61f6457d8ae5017628fa07bc6811686138c8418a4c819b048407b87fb019a1a044d084e109be13644bc899b133e11c435c8ad907e2496c1d098132242172462586370429033609080f7019a266c27184df12f24a1c4d040cd824203dc1ef89a1210603345f643df81ee1384841897883fb11c4697412187be268c07b866f134e04841f0849d135249943de86910f2607f4bfe89a48243269c07b866f07be268c20589a50a8e1894a0d94050242086c3db87b5072e03dc01b848f12ca120c245899517da185cc08440b935207f64d380f70cde00dc1ef89a322ca15543de821b0d2207f44cd801509b60cfc4cb899f1dae455c12b90db132907f61ef8037134603dc33789a70aaa086c2a9881b105e2fb207bc3df134610dc4cd85d10c3a03dc4d486650ce2102c10d8979006e5a044cb96f1132903de0fe849d07be268c21b899b0ba200dc07b89a70fde545496340f787be102c10d89a3086e266c2e8861d01ee26944cb89a90cca5cac3a5914d0f3e199419f83df1346174401b861d250e268419c82b11dae065c12b90b71329102e1ef89a3086e266c2e880372d0619944d441fd933a1fe41ef89a30c3a00dc21b899b0ba226a420586650e961f644cb80f7064a264c0fe810d08a20d041a4857e88a30f7c4d185d10c3a32f433e899f123e2682192c6650e961f6439386af0e1e0d347e48371057e0c92205c3df1346269c18e93750b7236e20fec99d03fa0c740fe853d07be268c21b899b0ba200dc30e84510cb2369435795130815114629e80ab134226a41ef89a3086e266c2e8861d30ae41aa0fec53d07be268c21b899b0ba218744ce81fd0ac202ac4d489a120d611441f0456187be268c21b899b0ba21adc01b41fd8a7a0f7c4d184371336174401b81fd0ac21ade77b89a68ac318dc92c83e1086e266c22983df13460e7429e85d10c3a268422f8da3287e41ec4cf41fd87be268c2da81fd1ea914f61ef89a3086e266c2e880370ff614f44d3856101ee2694aa783e1073a102c3a687a12671158629e89a7086e266c1ef89a30ac212d424083e1140e117c1ce90448ac30f7c4d1843713364aec01b85d10c3a0f84a23839d1b7a4efa29ec3df134610dc4cd85d11dee00da21bc037132e14f44d3843701361adc68d89950ac204348f491d48ac3265c29e89a707be268c35b86470f821cbc21b8561281110de35b853d134e0f7c4d18437063a5b7c39f878983e6591c717473fa17636e49ba46b78a7a3efc1f04437886e49344ca44378a7a269c1ef89a3006e19a41648437258e3914a4a90ea8a7b265c01b83df1346187429e89a10d0226a4332924d132a0d2470489792de239a234cc639219914f6287853d2c8e25e44d48665132e0f7c4d1861d0b9a4ff49fd83410692264c2bfd039132914f61ef89a30b9a26a43328997006e14f44ca89511d5a0d6c4c9453d8cca00dc1a48eac886f0f7c2e689a287bf26a41ef83e1133a0c7421b89a50b6e601c731443787be269c1f08fbf0a7a10dc4c9453d8afa265c456857f0ba6029c4ca443787be269c21b90390682478c3e5443787be269c1f08fbf133a189c35b43df93520f7c340899d0c5a10dc4cd83e12dbe12d41d393ed2a5a259491894ab0c1e267c4d28c9f0d3213c42259496886f26741ef85cf07f618b434084b507c2114c21b9497134a18dc257c5ad219910de1ef84e509e214f436f899f086e495a1efc99d134226a42768665095e0f7c1f080370c3e1ccc4d2854b0b5a51bc39f473388ae18b427687328e7f4bbc4cd46998ff6173c1be899a895f0f844d0849f13390f7e25789a7006e26843d1821b07be1a644cd43df934e00dc32387b70e020f7a35bc037134e) (ReplayFast.packedGroup 6 0x108400a81cd2762609c1d7824d24720b14964825908a65b344328cae84b3282c9658bc0849b47e49a3831b061506eebc8983c82e319cc84191f906764d1c1ab973103e614dc98b87770a1a45ac05981bb02e2061c1d480670b72096418d824c84b30964b6e969e84b3154c2d34187915a02642114171a6225c7a044c3570ce6420c8fc97310afa177c2e3827304de01fcb4f854d229e15142c4833b268e07cc04490e30c86005456e87b708466114210878b072e06fc29b8817207a2b5a044c3570ce6420c8fc97310afa177c2e3827300fe5a7c2a685590c1a184c19d934703e60224211984506f20ea40dd831d04b102261ab8673210647e4b98857d0bbe171c139826f2d3e15349d88559229e184c0f9850f067607343bb8ff5002a14b4c138f8724ae613c3d587c90f1e1b440b88489021a45240c388911c9218440444171a3f24d1c1cb91c9277605c21abc67321060d5c04091f92e620cec173831d07ce16dc200944f2d42039499b812f08e260fc0e744018ce6420c137822b0ae20efc250864521863cfa1f3c2e71d0d0de68a480df2b3a424a1abc5b905ce0ce618e8e86861700540e742ed9cf64a4c5f98bfb2b7e1fccaed929284b3093482c830a849b3dfc73d41fdabee43320edc4b53079073ea9c8e7a838b11d423996ab0afd06b6bef816882e744041964171b0823a520a1c2bb13d903ce15d8a9481d737ec0664057858e53ec1a69369049a0bb2020d15b0659003627084ed0c5a1994287814307f6173c22a81fd0baa175c2ec81cf25de1f3c3e387c92276148c251849f06ae45343a881db1c16015c22f816f063e01040b98fa7244e3e0c8d0912f0df600340798259064d01061fd8f3500823ad202bc3fb02de0c7c2328f6b00ae142c220844501d605cc209839706f210040208ea481d703ac0b892271f4a10cc7d141719f0210cc7bd40eb892244bc7d180eb02c9015e1fd81c5039205c47b48057225e003407996c682e305bc0b88173035a3cf4b338ee8839f050c1fd85cf08aa07f42ec85d70a1e0ce42818465097212a40eb81db039e0f9c765850b1b7607140e483531b5a06b46d443e7888211146e18dbf00f2016c1f344a98a1e0ce40a183fb08ca11540b796af1b610ce60a183fb08aa143c276845f1b9107f6276862d2191050e27084ed0c5a19940a181fd0c3a173436d86f70f9e1df41a483390a3e115c5d58393adf20f8219cc49f194d07f60a1839309c213b40b48457093e5b1428f83490efa1d9c3f38ccc828719f419c84a9072613840b7831f09da18b4332850f07e207f4135861324e6229429e8f6b2132052491381c5089210842e3827302ea095c93186750cae441c5d095ad02865be466e41fd8aa607f233ec33909520e4c234850f0336154c0fe846909c213b433e877d222a28bc30e85cd0dee25f4684467d88d2138433287670db61f9c6b444a987261384851873302d10e4e19c8393069211a427084ed0952115c399849f19fe147c3be87670fce19f23d9c10d12e119f62e9867d277a334233ec5d3277a116c66744a987260d24234816f063e13b4316850f0cfa1f64a6b86790ba612a422d8cac8cfb0ce438087b30ece1f9c19c84ed0c5a0b6c88a877b20e219e42e993bd17550e4e270867d0fbe1e0c88a83932d8a115c16d4711abc205c488043938cfa1f7c3c1911510110ce6388839306711c4627083931972328cc28861d08ae1b5624f906a86731c44270816f0672328c22b849f0da91c463888469124e13840b7831f09da143c19c8cf320ba127cb62851f06a61df461587670c761f9c97a8d328e2311a427086651a7e1b6c3be9115141511a627084ed08d10ce627689930e2233c4a6b93310fbe33cc3c1911506711c464c984e110320c7c276862d0cca1c4422b8733093e5b14490819b0a3e0d4c3be8c290db618e497a8d3c9033264c2878aad130220624c9cab30e662a724c0c4ed029a1f9c34b87670baa1df4678897d88ae127c28f48199a6233ac399c49f0e65200e2a685c5283244d45f441ff806e033440c89db13c21994b7c8275065a200c26c84df09c2275c4e9897d08e2496c0ff481984ea0cb440c89d309be11542e780370c3e25e424e89e120d6275240cc81928fa1d0240cc9dd04ea0cb44f0898113c225e424e8275065a0b6c3158457292e19bc40c497992f2273a4c0c4ed13a925e64ea80370c3e09d419689e10cca13b406682bb05b6115c24f92ef1b2a25e4ba1905113a625f4b1c954a92f34014b5990069013127c16d47fb89be5caa36dc61d228d09d63fd89db0db60e9c3fd89db0e821a0433a82db2462513c4ee9153262203343f68275139e275415d83b91ce11fee01b88090e811ac625a86810cea247c23886b102e91b6e3a0868113a61b6c271908312f91b6e4e982db0ff6276c2e886db13c2199407887aa8ff70b6c4e986db13c219943a0854d0b9e114c3fd87ab20261d3c34889dd26720e5c91847fb93a60b6c22985cf0e821a044f084db13ae12d4a3c86df13aa139431690c9292e174c22d89dc8e83277c3a089db0b9a1fea3a0c2db12f21ef434887b70ece27544f0898113a64bcc2e9927907ba1d044eb84f109b651aa3a0c9df01ca25e43de869113a64bcc2e983bf04121edc4f095e513ba15343da90710e82200cab494352f0e264c27287f32219264e4e992f30ba6)) (q (ReplayFast.packedGroup 6 0x1dc94082630c2a0b4416c9073066e5ac4455885901de0abc9018f89298a1acc7b2402b80e201d403b92812d2e098c30a82d9005641cc7cc833710b247c47c485191f35062e030809b03160e2c04d807500ee455c0c78559122a3e647cf827104da0a9cad58a56922b01d403b8455125222e4923871d0fc259ec48a45598136156422a8929069222e22acc33f00ea19d47ce86551f510e2e01594df2afd063e03a807711a622cc26f85cf1ca621d20c5c061012a455c4b0920f11be01c403a8077065a491c1a4871d0fc243a40bf83f70aa6062cc15955709ca52f4b1488aa831701d403b826104ca3e5cad5925280c301840c5815702b6023c04a86350b8617241308d930f61062e030818b031e026c0b7807500f201cc03b838b02da15646eb89210e9249844698929124f22e448b90e1248d248603a8077229a248446d8953248e22fa490d14d21be01d403c8077098a131c93388cc8ab3027c00080a10146029403a807911be24644b08943065a173c26d82051b5e369c3598d9e8717018404a815906db18d476440db80ea01e40398953127e498491d918880c30e2c84182790056062c04a806106da133c3d890a70c92192c06d436d871609c413b818f012a026c018827100e20db40bf86370aa629e4513913e86db15f4973838506d901861c5827104ee09e404780950136027c05080a3014a01c403a88df123225844c889570c3a15644a184db040a0cb40aa84fb02fe0184498455991be01d403b954702ba133c3d89073065a429c2e986211ca90e2e8418279031e025404d807100ea01dc490850d0716237c48c89611322255c19686650c3a491c38e867109b620244a1848923961ec2286c08f012a026c8ab815502b2098c0cb84fb006218d496b438b80e2420c49082790056062c286802f0ab20fdc1c5911b02da249c2df892b0dce16ccb2c492ba3b2195432986e70bad249e8bb97c08a1b01c484182790056025404d89272f8214343d8919d07f11436047809b0a1a06cc0ab83f51efa423a493c18b012a0cfc130826d04ba1704019938320f2041c30c86490c7218dc326864b20c63f648cc892a9243025413b944f102209841c28653280116067848f3b0b023ca2452d247113522460e6951d0a85219e43384c69107365c44a486788da24ea432d2851b2d216e27084df106d206e2e589250ba222344b448198b2a555240bc3291d3a2034b2f432984c60ca4b4b92d30b8d2026309847508e211cc018967310b600ca3f3d22b20c205241ee96968ee306cc37dc33f14ae5e9c3d846f789da188caf946a1872e26b2013c33d08e25fec0ae8ecf220a4f4200bc017004d05ce0b980ee8cfb0144a238ec507e249da05ac07f010202d405b92d48baf42cc2eb4611806208ba1c1c383288d175e9e482da8b7b026c90e93ae8b4f03a490e40d7a392424c06b81a08a7b4dcc71c44138232045c2068523082514debbe827c8a47463c1424031806214362ad850c895301fc254450d84c212a2283d433045d13ae040888289531714b8285c889231b9c9669092886737c49bb82da882700cc81b811a83af03bc01b8e5f03ae294a200cad12bb10f9e75d938b1c2d0f8e103964c872b3bac2488f2886f753848cb4357893e128c16d430b9bb23092176c4a71bed0b86152886704f90a6e057919285230a44253981c85230b6c2518c1684b31b9c85e81a0849b4fb41d3861307c5076e01b8b2903fd016602c8fbc839f0d4c02f41bda6824c7c24541a38d0a447cc0741878dce44e414241439c263ae424a8ea68197128cb6240898ce6420c0f997310376022425a833b01965e440e791f92386050c0c383a70dbd061e33990830286014408d84b506765e44c1e92d5030e170c91485b3219d061e9ef85bd0c6e53820a1c4b50ce6420c19d8483115a061c3098f911035032e0e791490ce6420c95d918d021a07ccb9881bb011212d48fc833b039a076c0d181bd037e5d04b83844b09d60fe42838483115a183c30980351fe2013c32f920704fe16fc70683130e4608c412680cb001e0a440b485cd237605a42e68cb11516314437b8ca681973a2c0658143094e096414d8bcf17320d245c3429b8446505c30382e084b3355c63f83491985050e01b827505924404170870504461bc40a1825281970fec14d8ddd1d723af473a80cb1cb909361f080cd049a129c9028a4d15e62c54ade8b56849b2d3c5738b1b29d62c2a0edc1cf229219cc84181f32e6206ec04484b523f20cec0f780e7049a076ca68865f08e260fc31b82ec849b020425a833b0ce6420cc1e86b108e233649458c5d0a9a00b407e95f72ac9073e33990832e6206ec0448673210607ccb518613096a122c48f91f9307a141cacd85c304324f7a0ddc37b216905c66aa8d231ad102261ab8673210647e4b9881f3067607340448171037614b492b958f25aa09bc1398421002a438c0cd984f0aa648a42e981cf1f224ec4c1387ab0d22093412c92f32d9909665058bc11a5249a4699956b18f109368918ce70d424f9c66341cf811219cc841973123f20d5c96a826f02e209cc21080150336154c130807f06761dc483481cf072a5e1c12641cf8ce6420cb9891f906ae4b54130807f20d20cec0f9817103761dc4044826f04e6108400a819b2452174c2969257309e438cac7934704b204bc18e81ce84b3) (q (ReplayFast.packedGroup 6 0x1cc930818b031e172c72688c3113a15341d5826a831f22e4446891a83171874734416d818a1994000807900e605b42e5888d10b620dc423861d0ba2417c930416d80020314418815310761c74b25415b8be22012062c0a3000201d403980c51066237c340924d116621d46cb871b0da2247c358810d11a6138c0c240c58cca028c00080c50676172c446936d1232255c2e8884309c6187403a807900e61eac338874f0da610441b18184818b028c00080c510620cb4439861f0cca01d403986b11172173c27187c90da20614086891e818b031403a8077248e1c743f090e902fe028c000815b107618b472a85d308b6211c076882482b701d403b92470e2a1c9c1a4929722be1fe2062c07500ee491c38e87e121d205fc38c874f0002221443d88290c5a031472a921910fd054e000807500ee20c49238832818b01e403984e3081d029692f88748147028c000884d014a25d42718925127618b423888e700ea01dc2e59273118e139488340a58146239c06280a51036231c441871512ea5a6443440a5814a1b4c338866512e902964738001109a01d403980a4818b187c44a40a380022134473807500e6253426e80a3014b060c0ea881c8147000442684dd00ea01e436490df10cd000606291570002028c49280c500f201cc4a680a509b61dac3a7802512d21744208839d1215028e062800102de438c05188e701360e8c4b48153129a02943b4876b0f0a1a44b2f821b10d2173494e94ff02af2aec0bf4153813601c40ae90d327360c040e081eb07d22dc2062c001118e000449d800111061c6c3b680a5129a25d403a807711ce18b488384e50e2a1c9c38e87e108e22074ab691831db643a40e682b1115e05fca3286fa814b000403a8079127613244ba40a38002257444a80a5129a03143b7871d0146365c46340a3800222544ae80a5129a1364333861f018a1db43e4816f21c6028c457807300ee0b444ba84e9004a098c81c89690a12174478a809b1249031603a91891275029600080a522ae231a052c00111ce225430f895d00ea01dc3348d9710ca454438a914d021a086c39394090ff62492051c001112a00044ae80010146231c4739157129a01844ba40a38002239c30f80750cd232741a18f71124a45343fd4001a50e0002030c34d00c1027e163832080c301d403c84c522c656da004c6390d690006062800100c20c04039807900ee3c44004809f1e3e474474c409f80f201840398001014a3cc40518009013e056c79640a5800201cc03c806100120c04bcf8f1f018a028c0b68ee7013e3cb405284951e4a054c039807900ee0aa4788415380e601e42c98f2e818b028c004800100c2027c039807901860c040b68ee71e5a4e0c78f80c5088e07d479240c580f201cc796815b1e61018604f800901460004039806101860304221843f06d203140a9816d25120cac2e086190c7218dc0c7817f20c606742c04061813e0024051800100c2031419f81c102ae01cc03b979f1e1a080c98091770315080e03b8073038205b47718f1521123c3c0fac4950149062e88d802f01f6424449a83f882af0a8c14040c580020704004833f018a461414040c580e6000403b8f17013e3c5400480a302b63c32030c09f0012028c00080730b7e018431c863706ca05fc3f6906302a616040b680c480c3002405185bf00c2498c0a9928906565b5a0a9c09f0012028c000807500e63be477e815b1de5018604f80090b7e000419f807500e60184ad281531df23bf40cf8ef30cee04340ab4153867e08040d9800100e206e40a981a10066013c41740c5833a063a030c09f0012028c000807321124cdc1fc932f005e062c0b6957b031e02940ce8d9d1dd63ca479183950926018406288de80c301e46eb89210ef6147c030892912a61014840419d814a01cc0ad8f2b092a3bb20c7c0731e423c747728495126224fc274892c8317027c00480a3000201d40398ef91dfa056c77996d31de1056e33b80a512c2139c4a9409f8146140a004c0a30002056c0c5809f0a0a002204fc07500e601dc0aa90ac8013000403a807300ee42b40ad9333000205bc04f800900e601dc0c7833126023c54785969b0406195c77f8ee31c3e3c4a0c7cb6d02b200040ad833f2666063c9d7952114c20144460418f831610542d3973a831701c4732842082b7062c0ad80a3000206743a3826303821e6c0c7932f2e7618e4a91418f80020cfc0c7419d8002028c0c5965f004a23dc2dd82fe831f4cf40d0418b800201cc03c807704c63c420adc0a30002597c01880251cd9055e46680db90ca226a062c96106920cb2052c8d7127e0d2445e40a380020cfc03884710142055c0ad80a309a20fdc1fa80a508e2028c268833f0142056c05780c50912543c88785231019031623884d107ee0cfc08c88390c6a098414198010c6e440a052c33f03ea03140d08119082618d414e40a3867e02840ad815708e23dac13c8087089207d40d981a10232532a050c19d24a606fc5ff402b9166365c43a40018136027c05080a3014a01d403c8077031600ac000806111be24644a1832d0b9e136c92382050e3617d4922406180ea01e403980771bae24843a49261124e234a015c96101b624a2000c33f00c2062c6c4808f012a026c01589190b9e026c48c894309b6023c04a833f02de027c000807100ea) (ReplayFast.packedGroup 6 0x191c3db87c10e021cbc0a98d6b027e31045ec82230b52456c0868c8d05a2098c940903919a6594c1a082cf2c06419c4308d35039a24d40b3413f82a635ac5ab817b1ae2037c323813f0f6d054e0bd8d71030a5f8c5ab817b1ae2037c32387bd0de2054a0c2cb5702f635c406f86470f7a1bc40c281538436054c12a41858a9605ec8c38d7082f7063c0bd81850b5a55720c7c17b030a16b44aa95a306265e94918417b82f606165ab8d6b19a621745ec4183842608ea0bdcb571ade05ec620984b0626101a0bdc63902f505fe4bd8e7482f7037c5118cd316ae0aec0ab8d6502f607549438aca82f7037c5118cd316ae0aec0ab8d650d022554b31837d1a69055e22b81e12986468c396866f2555054e15d8cd2827f1de45ec40df9446129c6a54029825a01b406f8fb901c23ffc071902b018e1b9c78d902500b610a4035931f268200d47ab901b30065f3482082db07c200a415a81d281b7148cba240c5887661a2010c4550b9e513c1cb80211d9a4b22051c3f115b211c46c598131a5d01d64f88075014600dc30f952b1442199c50585cf0e961e7c09082bb27ee2802051c0a303fe28d401b83491c120d2403a8a210cce00dc4c696f1029a137473791290316086c08687d1145d028e40f80db0aba031499980751442098c9808ec7235a028c26c8a29063a42ec74340a380ea028c51040c5903e031406dc1e5145d031603a8a21131a1374051c667006e5be44d3407580ea28d203cc10d051901d601b866500f228bc051898d0b9a01d43a0861f0b96282c27186af08e2159c10d9680814701d48ab874080f301d43a0881f03ca01d4446874080eb01d44d34077971e4e1203ac349006e01d4505967f119603b410d819b2d4228ba03ac5cf06920aec8af872b0d224fdc16d40719c8204fc70c403f9dbe16da015c535096a11f41d382eb23fa16dc84190c31e7e09bcaee4001800200ac3db8152805700ac0a98000805701c401f87b520e2098c0158001110a226c31380c506820d3481c887080e300fc38a802b00ea01dc4528872807f01c401f871500f2086c05180db074e513a051c03f00e201e438a8d9702ad01e61fd87151b2e00043b387010f1601d403c82e305ba043430386090bfe028c06d856520fa0e5c33789ad098e22fa038c03f0e2a365c000870100e222e40bd82dd2806181c162889d2c0622f406d854d01ca3e441159069226605fc4668ff3116d05ee38a8d97007e000410d80e501b6055e11188548263086c3fb403f80561f04397870100e2098c01f949f1d360cec2e5802b02da098c10d82e305ba04341629281247a59241a08371039a24d4166403f8e0200040b687b520e201c40989157002a086ca1a82dd0c0e0b142ff9281247a058c1a093790ba65ecc4b6803f125104c601587c10e5e1c040ab821b059e185c162861505be04c46c641578e0200040b6876705ba181c30485ff27d601d403c891b02ae251a0b6c8ef04360b8c16e810d058a25c40adc88d27c9055e26d84c682a7190c00086230c4e24fa06dc88f1b2e230a062c67b1d5e174caee817e814b098c0f28802814725c445c402b8146000405287b520e223b4015903906821f2c7578156805702943db87150055029600086430c4e235a051c875113e000403880a311c2256c38b802b2c3e234c446890111b5028e000889f0c5201d403c805d0d96190c46987b70e2a1d9c015915711b6136c263846d11ad01ce9f6952d0cf90186389918280030184000885111da02944a9807500f201cc49f846d0eca0754411406180c2029403a80790146250c06286c921be132449840c580c2028c06288df00ea01cc052894309ba060c0ea881281470314052815301b6236c26e80a511b6028c340807511ae12d434b86c50baa05fa06dc0a302a6031403a807900e601dc0b684dd02b6036c923817b0e3611ac3688185021a5a8a06dc0a30d02036a0b6c0a510be02940518681096a493436288bf2dc605fa0a9c0a500ea01dc0a988db128e05b419d8887117e491c38b90d526f6217a0a9c1530189036e06d867482b701d403c846d09ba01cc03b817b2a161a5c3b283410ba6075447b81fe82a7028c03a807902a64db419d802b11ae1c6c3b684c882a7137403a807300ee054c3b786d30e3a060c92381d502da0cec13a415380ea01e403b84c902da036c4428dcb1265036e19d88bc818b00040308843014a000441e80db0eda031206dc07500f2132441d40c581461a0438d924d02a50186052800100ea01e4062883310a220f426280610ede20b4397871d02a60b4491e834121fa1fd2062c0a500ea01e403980c512a623b40ee876508da24fa062c0a500ea01e4062922f0d92437c262888709c2248436690d50da602946c4861f0ce2000403880db153e062c4a340db80e2245cb4085d10436251ca01844f114d0316052807500f221d446d84c50ede1b4c0ad40a581b6029405188ed018a1a044b0922f03ba1b44396938d10d9031605280c5249a23320b6d36d0145036e052800110a1031600080a510a2029405180c512c2247c08680da818b0294476922f0d9245346cb889b014b0004062816d106602942e588b3001a235a052c16d018a000441984e10cca234c70585cf0e9e02920b6c07500ee03140b6922f0d92453492390710d9e1d3c36984e10cca028c000807100f2)))) (q (q (ReplayFast.packedGroup 6 0xcac0b48013038a1edc36d80f505d221f45da80ef106a589426c842d175503d6228832b002607143e0872f02d205dc3db86db07fa03d422e8bb5172a56bc5c187cb27ae45bc1b785d309ca073415881b31a861becbdd445d88a20cac00981c502d205dc3db82e90db510beb8781cd085103d61fe84510656004c0b480f5155629545458a7b01a6436c9c38a8d154d03d60b48177038a1edc36d87b90c364a4426e842f176a2e9cad78bab02ea127407a442f82d205dc0e287b70db613743e0842f2e92037cb788ca6885f05a4afc821b002a07143db87c10e5e1c0413880d3085e297c656427184e20b6a217c1c501a62b8452f8c6c87fb0cac0b4817708a2004c0e287b70db610bc22880b500260b440e287b70f1605a413192810676510cb29975707fa1f8c6ea916b2b3a122476f83972ece60021fec26328f2172c96a801508c20fdca1a83af07f910be195855885d3588c1744429869212f2195c45d08a2123c0e287b70e02153419595752c360b7421496ce8657123c22e84510a9a0cac0e287b520e21edc38087b90c360d8cbf185b70436456ca37822b2c3605dc2278c6318da4f54948922118ce10bc53d445d976a123c228861b038a1ee422e8b9508a207143e0872f2b5e457c174448f88a2157417782290f6a41c43db87150f7211442a6861b10022ed422e8b831dc2123a22ed61b02ee00940f28a5525222e9a228cbb302ee131c679849102d212ec68484db08a10c0630f845d060112ee25d8aa922ae124468f8169195e31bc07682e8892312ec5548491195e05dc19f85090aca31bcb66873e8acb12ec0128aa88a13131c67984db1a1222342638cf309762aa468f84db1a120b6c00784712ff232bc4868c6f2d9a3b6c60e83e12cfe232c10d819b072a3b7a263c4bb1552131c63785090ab30cf42dc854f863a14d6a778e868a1312ec1d18aa8898f131c68f45058b6e1332263c4bb1552124c65744c58b9e53ca25dc4bb195e0c7cb66929700e9008630f8020897731bc25d84dd09c634242e58cf2897731bc26284bb02d1131647784c506763074168816f121a08ac2509133014913166578d1f254601d225dc17708a100862e796190041124e19f90ec8923173425d816888a35be417444498e02110ebe183e080ff01fc04085c8887f0b5cbad4429858a056e0f2815a8827033c15a44118cce2082207d2bb2b19101e00a821b0e02186c3a597ad22b65bea202c0291d0d0fd62e7805887b718fc33642a3862623ca0dac1b5054507a60f487e48083010407742ef85de2dba19ac3f51aa60cd45e580090336039410d83db257a30ca1edc3f51aa60cd4004819b01ca086c5e58937038a1edc380915b089e3202004ccc517960cd469383f51aa60f6c10d822b1696003c2e782bb27ee1e7c3d487010e5e500c8ad915f186632041a0800883fb07f4b4843db87ea354c49b8405075a0f6c2038abd081e1954841440f867e0e54ad186750cae5002203c40507b60fd46a98811066a349c271800f198a2f2c30f865516960aec2f68669249a3202202c3f5289e354a1edc3f51aa60eb450a8cc51796356c1ed833f06762af4b738c8087b712445a583db07f34ac48c043db801e0cd4693895f0ffe114c740433597962d2c66283db0e121f043808727066a32041fa8d5307462af4bb18a14866b0fd46a989372c2612849f683a712e233141d18abd067649341fc857b1092430c50a80fb03aa492c19a43f9893a194c323819a87b70fd41ed8d5287eb2d2c662885d179508e69aa8ddf086a0d34163872f0e121a541b783712806431406781ab04710fa6244958d26290f6e4b8810d220205b46404193858e18a495e821b01ca064c3e842a78cce47ea004c33b05a218e40049481115108de32a86571d7507e631585d50a8e1e3c3c9929d03f2161a069c5d50a8e173417281c5046e4cc43b9941b0f961ef40fc87930d221b9470e94890852034c15343ab8a96304c2d141d390d64b6c0e94395874a153a1c5c22b17e10dee6f882eb0fe10d8eb0d854b230e08ac10d8363038a1edc38084a10a9618ecbd286190c2e0b1497c848886c7152c8c383632c6a152c7c8822b074625c495d978686c70d8c5e78bb517862e947fb8af3094a173c4054363ac360d8c2a591870c7607143db87150c7e3e44115844f025e128432297870ae6186424196d525760c748a98ea1058a0bac13b8df104ae2e54aa28b8286c703bc1b194af0a96461c0e287bf0f0618fc115837b1b22220425097a5296d0dee077863f296212dcaac43638a96461c31d83a306f625c21a1cb8515be25445c041c5a2ca190c3138bcf038a355c2e694f1169d0716321862522ca189c6ad89410c8e127409781c509050cae1168ff101c90c962a683218b6e51ba02ccba90bf2180c8a5400180020162180c00106490bfe000965085c30004374411f8002047a166c00113850b060008774856b000489542a980020b0211cc00104710a9e0008e1a85470004898428da6ee01d2138ccb11556044c16f9101058a0b3c638426d84460f82102c5cd0c3a5dba101c3a920d107d695a8e2c83a75be411194c083832104170419dabba066a0a7c19d029e063a0cecb652005063e75386591d5506161ed84510e7105ee05780b12649059e2e795a882a75c445aa413f851a1c4ca0440df9a16037c5ab817b1ae2) (ReplayFast.packedGroup 6 0x1c9c3cf95e90bdd04fe009821b11f6051209cc3e10272086c02f80010026088c15d816911f611bc68e413987c2456c380872700be0aeca6182da80bf004c01080ef11fa0004687863902ee017c0b4923111f6152c1d383ad074a086c67694e320b2173c68184db2152363c196810d285e0456bd0971880bf0f84009802101de32a42e680011a1e18e411182bb119e1bb43cf824f136253fa02bc33f04c640e4047828106820ac433f4027821a04fa010c02100ae32a4013805f02d22a2c2708cb1001e13b430e8c010c5e004c31b85cd2992174c390405f802609ec010402780ae23446548021002618dc5ca802702d248c447d85ad0a9615d402f83a5099a086c65184df2152314406c942926ad009e02b8b950c3e30046548cb1004e314408a8ca70b9a1f3208ac17905b5009e0108057180223446548553004e329c764800f07ba1d0c16d405f8b9e0e8c651405780ae2ed460f82c71a2600840bb805f155604540a0813928064bdc38084d90e4e037c16d90fd06824fc4782413980ae00846898bb500be2aac08a8139028b09b40b4414180ae2ed40108d1300be2aac08a813902d205dc67a84df072504e602b8c1f058e344c010801302ee23ec2d6854b04364bdc26f946f19e904562e685cf02d20e8c67a405f983e0b1c488801303ba017c2e685cf02d233d447d81e504364a4c381405f8c3e05dcb07872727460f8202bc05f00ae045455180ef25460b6a08ac05f0026015c07782c7022a05bc47c8021001e049c38081392806069c0b44127869a1c3439387d9218a4b44093836f1bbe4d5414c80cf09ee0b8209cc05f00ae1124077411580ae017c1a6802100260dc439387290e021c3c07782c72806431410d8231088615dc0b4405780be015c01083e10c5e0d34009863702ee4e5c15d915f02721c9c39585d30d2204540b485ad0755045636d85110bdd02869c683e080bf305c16d81e100be015c60b8177001e0bbc276829125d9017e60b975909be136419f8c11182a003c04d80a1046a05745f7405780ae17341774057804213d4317834d002618dc2d683e10576523c2e983aa8043000468e8d0f001e13b460d8cad1762015c1f04001800205dc02f802102d232c408a814105a2051416786db0e4d051601081690c3a00040bb821b2a0505061f0805f176a31c4164802102d205dcacf88c526f60e5c2e8870919ea003c305846d135a037a08ac05f176a0f8402f8c1f0c6632c401081692f861c1437f87930e161b8c9af90e70ba6578c638402180be15f400980a518e200040bb8cb1176a187c08a8cf50b9e00848548e2b0ce2344c10d87270e124a1c1384115814a31c41f083a315565d8c16d405f8afa05042e685cf02d20f84052805f0746328cb718c6280bf05042e6816907c215f4052805f0a9a173c05a814503be19cc08a81e7119504560098639022a328a0f3c0130c720d2408a8c62828b15340a281e71195051662881451515079e287857d06925d2c631938d04d61c94a398c6683bf004c0ef88cb06924db419641df80264db465440a5816a0cec01280a4828b00340074141828a187c0a080011c6e003a0a2c3e10afa05120a0c57d02820f840a2c145059505060a083e1000205dcb7c4141816a15f400981690a9a05043409287039e017c31c8115096a4bd47a4405f87c24a4c02f82ee839f02d40b0c33b014905061f085d5000232a415d88cb01de079c1a0834d065a40e417740018002004c0a080df09ba136455592871a2505065da801302821a049b6924d067e31c4bdc8471096a25949f6839702d2567c1f041419a26137c2708cf501462aaa000c00102822dbc1f08145972a232c1a090392b5d05061f0814102d2000433785d500be6024904869b06b21e343d085eb0bd20af4288842b080611643a98877059905060a0800100262e0c0b083a3250e58920a0c1cf07c1000600082c705ca004c0a2833b26da058400f800f0282077c3ec870128060b7c10d810d004a597c19488091d3a12220efcdeb29ae32a20a0c00102c219bc1d1814082c3004c19d936d2eba0d3402f83e0828b0b941f0929300bd05060b488f507c100060008141210605140b08bef14d6114460041618afa004c31c816103be0ff498e92cf25e9077e358801282c3004c3f184b5263a584cb1a86a282830004009868102820516bac800f028a5d44bae973720a6004c31c85d50c5611449c28aa30a3613b497a8ce502d10516a2897491f261144bb8414180261a0400081410746028c0b48cf719ca4dac76c414180261a0433990f300ee32a426f8ca280ef175431580768003004c000924d06761a0465484df09c213646518a8b02c2329a000c00107c104762a385d50cde4a941c492fd2d6a1f643ed87dd019e07e428d878b0f1a1bac9dd8e1d0eb2100cafa40018baa18ac33780130c7e232c15d85eb06820d443cf87a10f3a1ea43c587010d7e1bbc3c690710e5e4fbc910938d05de144c31c82d102820b7c3038e1d0b0e10c4118831105b604740ef8145000212343b184b28283144c129810d002618e411888a905b6050422e9551123e169222ec013067e19d4a77823688a343a4b7887e080ef0d2403b90e8885b1c7c16d43fd802612d4b9b408f811e025481c82d12eee4a04b588159238d0caea5c80ee85d358d407ad61309423b52009c45102ee)) (q (ReplayFast.packedGroup 6 0x33ec46e80c702ae04440fe81bd163a3a0cafb8177090622b40278e4f04461284666417799f6102c9dc83a71c9e088c666415b8222044c0ab8cbf037a0bb20abc4b5018d044606384b515d22f142538b9b14b607540de922523f2424415d817e81ab15fc88587d0818f037c06a8111018e315c548800d197d044606a80c70222296c0bb8b888223031c06a811114fe037c55b815b1ce5047625681568223044406f81dd09c2187c332811d02f206d4007417982f2322a0dac5cf06922b84a7581b522de1ecc69941b5a2ca35a208ec1dd023a08d4164834908a24a5c381821b1a8e04ae47d8a1e823b2c3400082bb08ae365424e84ad12f104460ee84e10c3e173406f958f001e5be458640d581de031c1968ccb1586037c1a492971435031e08e81f9018e2d440778ccb01aa357ca84942a81ab03bc06a89132805035666587010e4e54248af40c781be19940ef84e103f2079c08e824f018e2c74b7c8ccd039e16b447d92312b4604aa063c2c709c207741a692a3284a5afca1d83012d5a1c0c08887290e561c94277821b0e1e41c492e93550bb2178c2f081b5018e0354041833b05060a1412d82c2849f2e6c5749049272d07e60ef811d16ea301461c8afd27461c9c38081a702da30ea0f3c1df023a079c0fc8b75180a30e461f93a300ba1c9c61d870102d907e60f381df049e02940fc819301dd07e611487c10e5e07e49d18b9a849f079c0ef8cd117ae358c9d187270e02069c0b68d6883cf077c08e81e71736334460281f9832602920f3c0df15fa2d545a8834d03ba45ba0efca91023a29bc52d8a4301be0d34355942b043623bc562411d823a40e20adc2bb1485047608e8ac306c20d7c1a08a5b0c3e2a4441f80df05a24a040ad96b920de2b1400c802f0b9a3b7c563862b0baa0e24974851b11fd047606f866505a2047446e945120720d041af83612502056cb5c906f199a006401786db1dbe1f647578cce823b40e40f381f91abe17344a281df0c3e037c16882e506820d7c1b092812d7241bc00c802f1dbe358431585d50e9a047447f41f983ce2514168815a83cf0b440f3962f02b5079eb17833b03ba138406f866505a240e4940826306820d7c1b0837323ea0e24837818b003200bc76f8d6683bf037c33282d1111203bc5cd945902b6098c5e983730315069e11188ce82f311a463d4177978a003406f4169821a38ca0a2c19314dd04fe02e8c3b17a62b144508113143904e639980de822b54f45a840a585ca029402e8a951986314c5cf40f38ab600b413482d7087e3b0c9f140a5814a0b9402e80f3002a086c95e8be681e718a497580a505ca01745f38ad70c521c0438a94030436052cab78c9b0e224942052c34d05ca0174314861b0c861f2c9eb87b70f821ee4397836f014a03cc52340a589ca174c1a686650bc64a448af8411167a5d7c5a940a18676098c94083370c2a0d0492485d30f9501ce3e593431b9e176401e86e080bf0f4c000402181825f42009c25d053a0a02007c34922450006010801300be01cc0008a8b03963142000c0010142004c0108681096a0f84362800f057605a42e6813880e7000403983e1014a0284007967e80e7017c5458013250e008202fc3e1000201cc050800f22b61c04393870900be004c31b80a50c3e00840bb82db29d2131465181150b5a05a4b7c84dd0d62329a08ac021219a004a039c05f014205bc0008c5107c2003c16d970903aa4e3c171400f8026086c11188fb02d100060008cad014a028400980210d02000425a80730c72003c60d82c7069a10b2039c02100264a1c0098021096a00044838aa7022a13742718d0719e2247c238807312c9045600980210d020294050800102ee04540b4924d18da5bc40c541158026008434084b501420004483861f02ee0f8415d83e50b9e0df467840a580023474052801304f6004c05080a507c200843408169183e32c4a15924d1e090296052802129a2004a052c0011a3a004c1f080a100421a0405281691962088c08a86590b9a0aec09cc8cf0e4e1e7c448938c822b004c34c8020814b004c0108639095d02865da800f00022ec400980210d0212d436281690b9a2e541f082bb05b602840e681d50a82295427293332d4e2e0a050cb950026008415d805f17065a9c1ef91a280bf004c01086812499008602f80a1172a003c16d81e1014a08d40108b82814b02845da402181420084999883500be52cc16d83e1001e2e5427696c08043003c02f80a100422e5400986390ce62ed431684ed05b6078411a8b83014a195c6cd83412b99029601080a100be2ed40078b9505b6078411a8b8305a252cc276867307c20aec0518fad200e4cf48de40a3a33a56649b18fca8143000405180a11959028e05080a502d204fc02f81770b9a04541f080a100be02940b481772df215542708ca301462a2a08ad63f194d029600980210c7223ec2d6854b2462234402995b120b252f4abc8114814302940b485cd014a05a401080010272051463682d100be187c0bb80a10db6583cb108aa708e23b3a050c72700be0b6c0f080a0814b000409c8145014a31b20a2c05f0c3e0084009817707c2051447d85ad0a9648c4029949d2b620aeca71817905b6530c393874b09be5b220bcc0130b5a52749188021123a04ba0a2c13f07c2017c0bb81690283173415d88cf2df2) (q (ReplayFast.packedGroup 6 0x199430f84ed046a3e2c5fa8d150296308a08ac0a902860452051c1430152028c08acd5f10ba2d42051c0df0286140c004833f206e02a4332813f03c2028c08a8c2f1a8e0b1c1a6868721fa1c0c08687270436054e91a8d210136543c42b41158012078419f8665094613b411a8f8b1f962fd461d95a12732528c84682d704be0daa051c143001204fc02b81e101be140c332861f02a6028c10d8223022a2d142e684a329b23f2cb35950682a704fc0f080df0cca051c0a0c2230281053e2568000828f2d1411a8b0c814700240a1833f206e04fc02b81e101be199430f82d1028a051c5a285cd0946536405195070136148c846414781be015c3328140828b19940a0953c8287047404840a98122002494380a8827f0244004833f01be04fc3328a050746026c8768a1d03fe072c50d965f04360504066413f87f6037c004861f01224a1c50d94a5141e173c098c45502571b54000412386921cfa02bc09100ae0476943800880af015c054c00100120e8c0548d2d0b9e0cfc06f8b510576598c9fb81cd0f3e1c0438a8429004a0cb2054c0090746037c0008b730152173c26f86650c3e505436a8a0e81532ce415d811d1409015e004833f1292024431c80df27122d4c02b81232542026c8768c89105e5cec131903910c20c3c8ce917705420b0c8f992d5275e298470780a91d3e11fc51341238576187c84286dd068240e4644405796a60aec06f8009067e19bca2b90ed1912351c605862d00ae359c81c80a7068206a202bc0091292175402b40c7a2ca1f0439787b520e21edc38a959721b65c3c9d69183270e06c414a80cf086a1bd2039c34900e6436a048c0910246031c57e8b1d0c522ba44ad87db01be37ac11c92b2818f024406381230256301411487b70e02024400483a3004a039410d81308257037c15d8091018e048c00491650f821cbc8c1812b004a2fd2095c2bb1c2a0242091c123012207143e0872f025633345a982bb06de0d0481c8c890692037a095c009012207143db870107460094072821b025604c65cd915b18ad04ae04881c50f6e1c0400483a301ca086c09882bb025504c6574915b161904ae04881c500120e8c072821b0f7a1bc412a41238aba031e2dc8009067e153a048c0df0246024469980c71ad217440958c3f0c5e3524000839d08a65d940cd80a70ba6519c974412b82460244063894f0012023c404965f28661842091cc8b17ae024469980c71ad21744000839d2de62d52063c009004a2d545eb8c8b05920024668827701be0aec12b80612a8902460488d6907460022048c0c70f3e173406f80090122572c82d93af089617a42e9809703660974345804f022e13aa048c3970122322c0a98bd6824318ec76f94e10212067a048c0090122026cb2f40978ba617540ce409180120cf43cf85cd01be048400d801914c25e9c04b966d00a6112c0488155084617a489b85d30baa099c0ce41218f3e17344a780090136098cb9d949f05624f442f592810ba6209a063cbd7034e2d52013c02719c502ae2298000801302ac00480c700ea00dc4f48985101e048450e81230b9e28140f280cd04ea0aec06f896f08a2086c0954123801200dc4f480c7015601d4091861f0d02033425a924d308e0c22091c0090242287406380ab00ea261427184b5049a2812090c00913d202ac063807501be1a0401b80cd01da49340ff40d38cca186c3db87b50f821d2c838872f02465eca055c0ab00ba07143db863f0012034c0d3812081a7002401b40ab801200dc0048985018e515400480ab01a658d44b89613094204349f6849d1b0a079413a40d3802a086c069811189c60fd2069c009140902ae50e80098002002405581110226034c66881d5026235a409f8143309e34cc2e88cd1256e598cbb98c8a82870024069813f0156334408881450286322a0a2c1970676098cb2f814b288646d20a1c1d5022653ac06f413f81560444089821b05c61c1c360800901a633440ea8d49094e051a098c0ab0012034c66881d50222044c098821b0eaa0b8a098c00901a602ac08881132786613c69985cf256e23bc64540d38156044408994550962034c09881d50c821efc360814682635154666813127a5034e258945501560444089805d038a36143db87bd0f7e16a434886c10436051c0ea8c570676037c2e680d32c66333a088c00917ae12c40558b9b03aa51545cd918b15d102ae521811100122b24a2a84b10c821edc52d80ab06c6069c562411180122b1ca9a8ab7077216dcac940ab94b6051409f4009801202ac5638a9102ae031c55b84a72b860ee48108a430576053a055c0091522055c08880c70d021b14562885d148500260ab80c70d020024b5180ab091611d40de815b02ee04f40a191f92e62086474b959b2e8105de8c896f682b715c40bf41438012031c2d980aa8013037c0ab80c70d021d8400481bd02b6075408881770f8a05e49128e4f2e62088c0dd91c30286351a0bcc11102b6075408994eb018e1a049268b0c82ef33ec063868102fe3d24027976a8013056c08884a7001230bc95180de8013129c06381fd02ae06f40ad811102262d140bb80092a6a05e4456804f02fe351c1118879079e392a0bfc0c70d025c7c7a4417982260e5c23f88791a8e15acbb1942f18f505de5a286810d8a21746a3415b82b605dc2538cbe82ef) (ReplayFast.packedGroup 6 0x32cc0b681b1836233220b6c21b199232cc2718b990c3e173cbec90a921aa05b462a41b191f60cd4af28000835b2e6405481ad198206c49438a8e836306a430f8cb30b9e58aa0d6c61f1966173c26f81a90e9506761b185048153331c05489e680f3456c880821b00f1064e1118cc918aa560c8ad8cc721aa064c5479711072e06744d68008833b173430e82a7250e33020c9ccc90cca064c00484dd2df1064e62a86a12e2102a60c980a91985064e01581930c7e0d8c2828cb3005607143db87011732064c1b197e30436456c62a83350f72186c664968f27aa0d046f98008815318fc0ce8b99198e064c46c85cd0c8e1edc3da878b20e233249fa802b0152315481981ad173106a63328cc88327064c0d441ad84462c6a0d4ca8f198606a42e680012bfa58dc5cc41a989c61374659800919922e6408993430b9631520c9ca8f033a191c0c987b6833b12c4000419399921c045cc811305c64d0c10d88ef18a9063eb3e90dd0fcd05fe179881482b71f5c09984750911050e2e5800881bf056c1bd402b81be454c31f831b02fe00ac02e854d2c36050c06f8001045a08ac250818f218646e40c985710b6e16442e2826f21620dea0c9d1fd09020f6a0c7c15b0911061611696ab023656320bfc0df000212c4252803704361a92015c05d000205fc02e80df0056050c10d8a6d0c8e1edc380818527c248cc8ad816d180d061631f831908be0cac740417f896212ac01b8193139505f621c81ba8057050c06f805d0c7e001e1d391fd0632153400085b71c4625c400391b9303e165c0158df082f33c0421c94a0828701742a6961b0286037c31f8001067e08ac40494ef0632055c0ad91fd0df20dea0adc5711d0d055e25b9577296d050e1d1805c824b3a84c0340df8fee017631f80a100ba20ac18d9083067e42ec29a40a181423024052863f067e330c27e831b13da04947bc40a18002050c0528a7316f231240508bf915c2037c93240a1814a30c40528c490cca29cc30d84a50fd21edc3dc876706524a4405083dd184e05242e584c90011050e000833f035a050c3db87b50e021c54838875b02ae2de46248c31085e2fe48ab8009207e523455d8c4482af109c19f86430f6e1ed43e090710e5e056c92881cd02ae0dbc158817902fa2f9c4e68c9a82fb1e943e584e509e2174c3b8800882f32f244e68c7e82af190c3da907122ae00240bc8be702ae2f220bcd2bd2ab61a3a0adc3412ade0d3491e8be70c2e0b5c16c88a1102e36320abc4f10f49050e932965481bf129461840a784de6002048c6390cb9015e280815f305501562e5888c8037466473d400980aa00246678143014e332a004c00100aa27a40a18ccb095a024400d80090d8a319447d9153046d002600d80910b5a000402a81431996115c4f48057180a002465f8125099a117c06f86730cae13f47ba40df8036024402b82a28037055c225809100aa037c02b8c0511ba0004004845308ae32d46658681096a5b2c999908d2a5a46bc62b83650036477484983531db9055e02a8ccd02f20e5c5cd805502ae333c00085530b9a2c740ad82232e2232d497d95fb18ad05e602a8cbf000227a42538b9b02fa32d41ce817882fb015c02a8c05197e27a4092851506265b7c7034179830a2c720adc055163a173400482232e224ed462b82b12f29055e06f800100aa1cc465f41399be2000208ec9b72441015e000805513d204e466584ad023a015c00480550002333c0488cbf0772055c32c815b2ae2063a0add29f26063d1c1e4919d1ecd055e0de8ea702a70f1c88f838c8273015400089e900ae333c04884b5037a32fc25383b91d4e479498196ca823b0154048811d29a2332a08ec0550002015c6678cbf0772037c28794930a060456811812d1d09029e0008139197d015e02a809100ae333400085ad0c720024a4e90cd08be54a4ab88eb680af01540488057023a332a02bc0010b9a037c02a850f08ae32fca4985030c5a127c86485d300aa2c742a98b9b012218e40008185073a32d491485c52dbe42949a78e850cb23ae202ac09100ae029c5e9805501de1a040008bc5006e129c08a8b75024a12d4bdb86c51eee19ac5ea405580ae04545ba80370a1e015209fc3a5075a416208ac0a700ae02440048bd31112153408a861705a604fca278573029750cc42781478ca6420a09fc057022a0b445c48001014e2f4c444809125b22ee42e7813f0b5a2ba45ea82bb27ee1e7483890e901bd04fe444854d0aea0e9482c411580ae00040538bd300120454a27821b15d20aec12a86f30f520e8c3fe8bb8822b015c0538bd30a9a024431c8619111200241d38808814f015c57480df0b9a029ca7f879d20e2050c0779421178902a619e82632072023c0be8282814f015c04880df0baa2f542e98ae90576002494380a701de2e247398bc480ab037c1a68057178a412402a84a30a91028e0d382bb2625015e0a18009067e40dc06f813f022a078405480570146086c1118147028b023cb2f40a3800204fc06f811503c202a402b80a3028a12742e685252d0a1df2054c13f022a078405480df0002052c10d8153187630bc31684ed046a2fd42e684570e66432455d8c3c82a70b1c1a68702829700240a18115067e02a406f8665027e052c6178d47069a1a1c87e810d02a61c9a0a5c0a3022a04fc0f0849d01be))))) (q (q (q (ReplayFast.packedGroup 6 0x10431f91ed00620ef423a84730b720e3ca4285570b4208c43c882030132516c21197150b7e09fc10d8250824347b42a9833f013604820a1c6192d623b240a18390806347b42a9863b0c32035431f84752f1611cc14a80310066005402281678b720ce20a1c33b1d92098c1cd40df8aa601fc05780bf04ba2e4a06ac3630055029607280010c7e04a418e80de814318fc2b1874080e7482c0004059921e0022020c059008201cc02a8009031e2d3c039805900aa00240009171008101ce1488b630c4601cc523804100b22c8405281dd15fe0d6c928407385222d8c02082912f1a2c840398009014249943da907100b20a443ea8ddf068237cc57f4073814249943df8783052201cc59e804109d23642050c04105222a82039c041052202845b180730012431c0004073852201cc52380590082143c363407385222d8c05092650f6e199403996b7008101ce1488b630142499405082910f821cbc590866f00b20a44680807315fd02864fb804080b303541488b630082000402c829101aa2c4405087b70e024404086850f0c7e2d24bf686f70011028614881c50141035602c802b038a1edc38080d5162a01640a1802b038a1edc380816704360b8c08682dd0c12010406a8a390f72186c332816925222c220b4c3a7052648fc558800882cf0104287863f0f45050e0ce80e504360164020802b038a1edc380915b1612137c1fa405995e6050c0208059074e000425590c72cea00220a1cae515be19a4020816715cd01661488aec8083050c02c8041005607143db87010c7e08b408681cb04ce0b8c0b4821b2785099e02c8143005607143db8701045a043402081cb06c61ee431f861b15be19a4948832515c908b602c802b06c6050c02081c50f7218fc30d85b71c6608b451b8adf15ca19a4948422d80b200ac0e287b70e02050c1b197e3043618fc2db8e330082456c0b48a388397099c51b4143805601640a1863f074e4e7c5bf83630b6e0ce20a1c14300b20104015801502d2214c22741698082005410d802b038a1edc38082e3022603320a1c059008200ac0e287b70e0228dc0a1801504360b743038a4d06c629040008ff31491050e0208a3700b200ac31f83a700024e7c1b18a41094a086c2db816923a901660208291148e2bb401581c50f822c8402c8b112de22d8a02cc291164201640208a4700562d8c03980d389ba050a039c1c506b6034a02cc04105222bb400a97bd04365b9402c4041805607143db87150e021ee4148861b00822bb4590833f00e62cf49ea800916c610bc8ab8b1080e707143e0872f0f6e1c54380829100f2026c588973b221240e2020c025074600ac0e287b90522186c020800927aa2b945a18b1900e62c22020c33f00824b14015836307460394115822d210618fc2db87b10a561fba0cec02b0c7e0672020c86305222d6401580ef038a1edc38083a301ca086c115822d00820b8c08681ca81ab456c10d80d501c90a6615c80551da10a5623884730c2612a4404427d84fa1a7c14142918c7e0c74202855d1c4909eeb46842f176d09d691c8ede84e348fc004417b815a05ea0f3cc7722b62efa074c857249a0cec763825f211a079c9d782eb01d216f20f3c3a103cd09be12a930f013208ba136d5b5227d09a62dc831d2dbe3a1a0bac6b907e205d492b84d7090212dc294852d244e10843738dfa84cf440451c425ba5864f1212ac2612cc1015e00c83f12aae015cc22809314cd094e2688008848b494c00442398c361d2c93e9590817b45ac23886b90cfa02f211bc39d000108a6b008a64832f04fcbd0417199be2f941148d7f032e2b5411b800902e2609a114c2531afe091411b8009032e2b5426e861f0451065e6bf82391afe355431682371a9e43c43ec87e10e021cbc1b782b104a625ac0cb973b0436023ca018c4684a708dc6bf8c9930820b246aa8d4f0c5a5a9c87882b10fb21f8438087152de2456caa28ad50436095c4784237846e35fa127c10d16510936016977884730914c2042358c3e1f1a0b8c4b902de05c464c833b04c603cc04b82452f0608d4a47423796c208dc9d88239048b0d041a69039188d08e68ab8ad50cca457c39784c50b9634fa11bcc99189a08dc626915e846f1c9c392871520e243a40cd855308e245cc623863b2f160b146aa83230c5a052493f90f0846b18b46aa417180120c7c56a84dd02e108a69e68d5480c30184acb41f98a46589c14241e787524c520efc33b288646da0e9c33b05a208ac12f8245294d072e25083e9266506b615d94f522bd06a664f800083270e1ca23416da39e51a424140a9800202a4660845702da330c5cc81ad1966173458d81a70f3e17bc158819309c2136454780092602215c10489ae832705b466185cd1732088c0d49682815305b46618b99035a32cc58d80a90d0249340c941b18bca47aa0d6c1ad198205b400081b101521a041fd84e309b62a3c00484b5123e11c4a2584d7036b064433a41b182da330c1ce81a90b9a187436d87c92ef61e7c3a897ae835b2e6426f816d198606b430081d3163506b65cc816d19865be458d416d973206b4547816d0002153446c81e51fe231540d88cc10d7a279a0d8c0a9096a584cbb541ad874605b665981ad0f3e2e640b68a8f0362086c05485cf004a4a1c62a83ff198106c665981b1015105b60d6879f0152) (ReplayFast.packedGroup 6 0x31ea7f80da817b508416740a586820d249aa8291207209ea050c0bd0142138c162837308e2034c05280c700ea044c1689133002618ec00a8545282e0512063c0bd0142138c162836f064a0ae41a4839c814b02f405084e3058a0b2c1b7807525460ae2050c0e5018e028405240c7817a0dcc96780d30c76031c192811d25ea004a08ec2a301ca02f414e82372e210286050818e818f02f41b9847101a618ec2a9801481430b1c05e80c705da0dcc1b780a10a1e047438082dd05be086c086923f00ea3b6cc35817a823b0d34393812706e1015eb7a8056817b5b7c05e816681a705d40b0811d01a6055a08ec16102ea00040cd80bd002604742e5800909ba0e420b0c17503360dcc1b78161000257943cf878b2e520c620b0c37306de0584009819b000216bc08e84e524ae1fb4184416182ea0dcc967816086330154009417582ea0c641b7c15709c608c218cc00102ea0c64192c1cb09c605ea18cc19b0cde0c6427182c508a20ae218cc19b0c560a740c785d508a63562184c00103360af41bd85d52eca1cc482683972c7a44d485e923e82eb05d400484dd02ae00040cd80bd00260e4408e417581420c2423883f12d3e453c0ba807484ab48a40cd405784aa015c0194309818213fa05ec325017a18ec20796a10a9658d4b5594e112e102f61d396a116fe001a050c0bd0632028418440bd86120c641b792cf01790dbe0098309063219bc1b7837d06f2088c350837e87b702b497141a3834600021e9d0a70a0d0eae0779129065909b69ff9680808f0cec079808101321064019826d01f6011a03cc7010e2a01e21ced29700e905c63ec90f08027004c0b840978026025a146c013051901d600980748737004c3ab4393802610021c8c0132e9d0e3600985308337004c0cd428b80260a2a1c3c01318c10df6009927086f7004c6104379802651121b9c013309d0dbe00996ec86c7004c82e43598026609a19cc01330490cc60098f868653004cb7543278026438a191c0132a710c860099298863f004ca3043198026517a184c01328810c06009889685df004c44942ed8026212a170c01311d10b6e009897685ab004c64142cf80262f32166c01318bd0b2e0098c2a858b004c5e042bd802634a215cc01319750ac60098d38854f004c49142a38026292a14ec01315690a4e0098ba28523004c5c8427b80262df2137c0131819099e0098b5c84a3004c5b442398026339a118c0131a8908b60098ca0844f004c6ae41e7802635e20e7c013189d072e0098c78838b004c464419d80262faa0c7c013153105ee0098a8682d3004c589415780262b6a0a2c013168104460098b4c81cb004c53140db80262bc206ac0131645031e0098abe814b004c53a40a188e23b5204ac33127390176aa380088083000429d83790a721a12018d083016a42342408539126900862388008802b0b4430c40138026005431f80212c360e8c404854d01ca08ac0ab4021802a004c1d1854d067e0084c0380a480570aec607401380560a4400a80210082514c3db87bd0f821c0438a86910e5e0674009803100120174b808d4119c2240c000405d80560084020829100ba325cb7d8c5b05761dca02ec015067e0084148915b085e086c66e985126621dcc27282b114ad00c601094530f6a41c43dc802b0522186c0e593d51a8234f48748cb880270cfc04d882f002621841178053009e09bc8cf40138ab606cc1308013078100ae00a833d004200ac02e958722ae098c0a2808f28862184b9d98010d124674903863514c260b2015c025002b008404a81cf01aa00c40638015043600ac0e287b70e02456c3de86910002028454495e514f9028601880c7002a086c01581c50f6e1c0417181130141035601880c7002a086c01581c50f6e1c048ad802103ce044454240c7804218fc2db839f012b00ac0e287b70e020a440108031012a1fac06a80c719ba316c661915b0436036c00a40c7838a0a4401098390062031c5708c9718fe036c63a97f31869036e010863f000216d4a6a83b92b25031e0e287b70e0200c40208291108a2a0c8ad821d018d0356018829115ae326c6ab82271461025601581c50f821cbc148804120720d0404a915f19c10256015903906820cec13181c50f821cbc14880210f96174c0d996a505620dbcb478cdc80ff1b9c8d680da80630a440188be700422f8c01581c50f821cbc020968f068240e40ce40318c7e153401581c50f6a41c43db8021039e0c8401885cf0472360c2718a6514a643a45284031977e2f0c5c290e9172d008601080d500b9008614880d500fe00c416891ed02d21fac16a82c5038a1edc38a87010f72154c0c78009039608b4bd682dd05be086c0868015067e09f48cf825704ba02541939059029200840bd422d801207143da90710f6e1c5438087b90522186c3a588b52f6a350465c833f04f5072e148861b18ea5bec45a417ba3da05ec2a993252efe0fca0c7c0d500fe00c416891ed02d20b5416982c50c2e07143e0872f0f6e1c04020819d05ba086c00a90832ace61740c7419d85222f9c5cf97d71719063e19f82dd05be086c08688c082d35b7c06a863f02cd01fe0b4855300fe00c416a82d30c2e18fc25b856e82d300c416880d5052207143db81690fd656ec203416981aa0a4431f834b287900c62a9863b0c3207143de86f101aa)) (q (ReplayFast.packedGroup 6 0x10404c808d04d9010600f804700820b4494082630676510c05a804b0212040413a87bb3001012e168928104c60ceca2193e9016a471c1b69801090e09d2020c04705a24a0481c8263016a007c17c804101f608bc024935d02be0db2020c04705a24a04131833b288602d400f804b003200bc0788041013a02c404f4041816a011c025802f05a24a0408480192072098c19d805501265ddc1f585c7088e02d476f83410cea1a0c2d7804100ea1b9c17b404b84c6007c19d804b01e6527cc18404b85a2098c81c82f90286471c02581de808f007c02a8263016a0cec0aa861505b217240628337030a011c056808d222205749e8418585ae185c283965e818b098c0aa86150b8a5ac42e4952522b2031402391772e75011e023826c82ab098c19d89b3247a594c0579523055e5e74b9d85c7008f0fbc0234055803e0cec05a826300aa58740c281548417028436141fb82c210720cfd447090505c673f81e51d01059e7e38fc3097e3e3a0acc4d909d2059c3cc85fd02e105562a6827c82a3173c15c40f78b9e072a074d37b04a10206040816281b315049ac9210813f242496a40958ba617541ee825480f7036c0ae816280470cf481b80e50042058c21f910502ba036200fc33d0696007c04f815502b2008c04a832f01d203dc1af807b2e76424416181a12f4e471c9bc9801275609d423e86d681ef007ca9190ff03f5008e04f8025067a098c19980230c2e141c074c01f0a1a597a04fc33d24da36ac1a5801f004a0cf407b809f220a03a40a8801f04c64de415791f282a3045c12640e9867a026c9cd80e90a76067c10581172a41027e1a0834b067a02b406081eb06c252b419e834b27360c94012801308c6096403a831b0a7e027c24082371cf903de30b801f067a42e412f80f702a10c966d5824483f707ec9bc42cba60a034e25080d2845f0cecb2490b901f64442106d05301d20cfc1d1820d045e589c3d687af1b15083682980e901360cfc16b825f0a4608340119649233a5ccca918e0f275e50bc23f8934858b4d04010931f0911027e16282cb0462027c15e4321adf2004a18fcebf1d62389a033c48b0a8615040339161027904ee7ba813b1f65041e1298163020e3bba18cc323063639ea184c5cd00250c06009822300610bbe1ab8cfe85db043416fc021090901c60388ebc85bb0c7c0f384e7044d0b1e26c84db05610aa627683572b710a8e010825282df05840b7400187ae000214bc3d5000109ee1d9800084d70ed40004267879a0002115c44d000107961e8800083a70e6400041b788ae00020d8c3cf000106b6253800082eb0ee4000400989a600220b7c4d50011058e26b800882c30fc4004415f899e00220aec3f7001104be1f68008823b057c00440f182c60022072c15d0011036e23b8008819711e400440978456025a047c38b03a501ee03d808e818b47b427d40bd80fa0312052c4d92a09025e2a8881080c7030cb9e4057ac3604ba02ad61b03c900c60b0819d0cca01549d880630f5600c400980a500ae154c00080f1058a025c2e583f127524b24148844b2bbe432c210827b009a538a02bc161033a199402a93b100c61d2c3ec879f0f2a015c00940a582c2067433280552762018c01880a5012e0fc4aa5844b259102960b0819d0cca01549d880630f56004c16280f10001018e018819d0142018c2e9915705220a4c16783490c5a0c84a47406381420cfc018819d02c20c048ab82910e8a0b1414983490002114c0d680da80630c0400480a501de018c05e80a109b60cfc16281b300624234063c2eb275d02f60318009033a01549d8866502c21f1c86f80bd0baa066c08e9228817b0a4c0b0819d0cca01549d8874b0f3e031a031c5d30012067402a93b10026058405e819b00c60b14072862b2992339476c936b014102f62e980a501de00240ce80552762058418085db0bba0b3c31684f1299219e405084db0fb21f7492782c50ece1a449cd81490bd2132422583dd2a950296004819d00aa4ec4332816109b213a43a587c70fb2437c910819b017a48a41ee9061059d025e0ce85d30baa5c9c0cd406382c2067433280552762136c3a587d90f3e004c031878d00af0bbc0cd862b0a8e175480995030b0e3abc91085eb03620a5c0db80a5055101560ce805701960b140b0830104c623bc02a8097089e002413d80010c5e114c86480e589e20b3a065c16f0522015c162819d02ea03bc26f845501ca5fe416780cb06a609ec03a84a3274233fc0cd85d30a9655a4a7140cb819601d20bac16f06020394bfc908308e2153413b82610f6214ac06940e5833a05bc167829108e203942a6976d1f220a4c1a4830100ea075428b838904f63b7c0cd416f852200240ce8057058a136c0b0829306920b3c31684f12e9a32f487880e50bee1f642798276823b0f749e782ce80af0e8c072819d060207941488057023a03ba02bc3a306020794148854d1fe20394050819d00ae0a4c0ba800882c30c04135816f0b9e173416280130a9a07947f8819d02c2099c02b80ee84d703942e785cd058a0e8c009426780120a4433785cf0b9a0b1400983a301ca0a4c0bac3492e9a0b3a0b3c4c30ede1db438e87df2b15015e1f8826b2752015a0b0c3010b9a004c0f282910746058205ec5d30179058608e80e4824f137c133411d801a0b3a069d5770905) (q (ReplayFast.packedGroup 6 0x42941514001808209a400780130062018403a807900020b540e581ad046e02ac14b8739034e05a2000c33f006209a41ac805b00260d2400082bd054e06b431680e900ee066c03d839703a600f497485d32bba0a5412b824f091100f61a4822b0bca00f433d407b80b60d24007811d0e721f6414b85e50cf500060188013046e016c1a4833f001e02ac03b819b023a1ce4000407984d2004c11880c704590186198826906b2016c009861d014219c43a587c90e5e1c243cf8751024601840ce822c80c3016c1348359066208d48a680132cae072c11b80ab0bd20254204405b81aa0a4c13482b9002608dc02082cd0ba2032a013c0890ce9007e18e8138801f003c1a58092801f024c00f807b067e00c4007823900b60e1c06f807900c2009a03cc00f00b601e42448397002608c42e880ce81bf0c8c1b28339063614ca067c07b0062004c12880cb86020dfa03cc00f00f600c400980790462031e11b971104a101e6049800f00f608e411380750062043488086ff0e165b0c0e7805b004e0e1c030c0df0a0d016e049801f001e089c16d823900ea00c403d82c90662004c235805b021a329488086ff0e121c2c30596c30336037c0e7405b8126007c19f909d08f6016c49a853b275d003e03a800f00f600c400980cf00f600c4009806101da044202dc2950125003e007807b01260cfc018807909261c343ec807505c202a4b54862d02ea09bc33c819b0ba6037c846805b0406031a02dc09301be496c02d82010065016e049925b005e0482007c07b012600c41d8801309ca01d4065800f00f2124c92d870d05c202a4b5484f102ea09bc02e819b092e03e2007c09300ea10c403d803100b6004c0078061019f0ae411b971101a901861a480f0801f1394287833f0c3a02a415e85d1001e136c12281492c1a018406781d1056e0b02065c33f0c3a008427880a90926173415e84db001d01ee049801f05aa032c03d81750335032e049801f067e0c8c1b2831b073614ca03dc093003e00c4009807b0195037e31d802d05a60c7454b40cb8026024c00f83310062032c0e583092d06026c0e2833f21060ef406f810f249e4e6c49a93070f5a378c9c1810d05c61c143c78569072e108c9848c3709d5043e19684d90289032e00985d10126007c166803106625a0c26d81df0f4202ac06585ee81f318eca5e8619074204bcb2140f181d218b402d826b04f600f4878867b09ca13c427c828f048a0524737835d2252087c11280cf01f103a6b53806109ca13c40a48244807b1f643f087010e2a1cbc8ad910123b65784ab6821f007a043c14481a50825024e0208331012602840098359040e00c409180f10026187419886710d5e4354b7880e88247010419880a102ae0c9c091817a840f01041ac80a10662063c1668031033b0b2411e90ea8317067414983490521050e39c873b1b99024e0508143045e050c103804106620284009818b00620b242d7824d041600842a9809302c218840838618849b02840c783270b9a1cfa105d1c1229a252a0c5c1430062055c11c804106620284009861d041617344a5912321aa4534388414380820cc4050805b0062062c1268239044e055c135827b068a0d1c0a18012849b062c01880a100260d240c785cd256e08f608980748317010401883310142016c00982cd05aa08b40bd834f04d609ec1a881438b9a062cb41872f0e12087c11281432c220ad2117c041045a0b54009861d045e17349e6422f830a08b416a862d0026187427285cd0f9d081e050804100620cc410383210515081e1d8820703360104117863b047a478417a8404847b0c74808422f86ca0c548084207808202840ba82d5059e162400982c90cd2151c30e85cd1b661abc2b0907e83f70cb426f81ca83db00840f64145877a0762093c127028907b61519393010d07ae6749028825708c415e812b0561077e010856683b300840b08087030b05841514179846e57c20b7c1752c81057e239848282bb02fc87b4155abd603620a1c2bf03b20dda08ec33f0e2a27348ed81ed03d6095c7be95dc801f0d243328671001e1c2438e928c81b705840b781630c262562065c2bb02d1024e0b08553245217242e98257297501ee111816880c715347f8816100c649e42e4826100f6024cb3880db0065024e065811d04a661140498d9280f701ec0b180cb00650406b38816281f3043c15a40f382ea0a5a078d6f902d1031631b8f3f0b32615204fd2251c72079471a409987420ea42d686370cea4db496286550ca60264242809f0066500407e886101f206f40f990b10b3210dcba185d6813f00b410a90a70a5e3b1c99640998cea194c32a92c526da0ea431b861708ea11fc1018099013e5e8cbf09349152e07cc09a8365216605aa04fd2c5040611fc13282090b5a01fc23a86170c6e2a5c09a836b1bda0d940b54099a58a0eec107823d236d0236b5282072f810156852841d009705e422f40479cfa099c73f4041803e011c16892810082597c02a80fb009e012a02ac0412e76098c19d80472886597c81c82d125024fa402a801f011a0be48ce92d5090e0f4a046c0412e76098c19d804728861a74018808d21220a32046c0412cbe086cb9d804705a24a0419d826327d240e402a8013003e028408083052222012c029830f03f60d640a185530b6236e4b414041803e) (ReplayFast.packedGroup 6 0x4e077801301522b9cb0282bb29663652009c0ef09c2001c27683570026077415496bd0efa1dfc3bd87670ebe41c4a1085d3009a019c93c85c70b8616cc95886150c1a020c0ec8185233a07c421d8fae810718b40b7849b16f5019e1ee946b02c101362e980ef09da1384914940b0289004e077835709da18b427081b7001a0bbcae396151701001e00980ef2872001c041832b009a13b41ab82ef2b8e147c2e983410f021a4447b800d068501365db85cf0099004e003801280af5cc404a4013800200dc25a868100ae0b7c0098066812b06fc9084057800212d434085e72b86005c0124007800e00042d686372462116c02b89aa809b02a404a8ae6800f0004bd680a1096a001c7fa91ff2396013483440a1af5a0282003c0010d0212d42f384830042001cb9881bb0eee06a2026c001003200dc9a08051009a028434084b502ee5a8c10c813c814350e4077845f065607cc0eb94b31b624f1a04ec34929ed01762e7805c812f503c9c64095836e5a2a049cefb1e85023e2a680a7289d020e315862d0669020675b8ea304ce3aaa03ec0e52bcd01ee81c831280f3000431b85ad26ae48c2038c0712a7e28aa038c4f100e101de0c481f280eb06f471d407189d2284202ec0ab1ccd016e98f81a2806b000432d8637034500c601281f30c1e184c010847508e600c47c884a12d56584c538847f027a53746f191910022023c0569177038e027413f8dd100ba083c02d4031800211d401086170c26183c01281f300ea01dc01a94dd1bc6464400880bf015a03048d39177038e06a49a2847f00623a7473c820301324a6c13991ee8063374402e81ad00620cb40778ad3152629140768acc80b706b40188e61148900d60008475004211ac0f98e0d216604f432a810d08fe046c0278049035200d4700845f234e5d0c1fd924d08465d5c13f81f507ba16fc12e92a900e20da414781af1c62016c33b8435116208a42f187d309ba366203bc00108e611d4309860f004a07cc84f865b23b252143398077027a11fc08d804f009206a414291a70e6901de17d94dc80eb184c307802503e616cc0d191a700220f9a02ecce9015201040a780c9207613a45604041865a03bc55c96e71aa100fe5228acd2b3e2b3a018c4e71d71009600084b50d02007c19d808912721504272830b004a00c406c8155017e072401f848b115a120c0868cfb009e012423584a108460f74903827f04ae16fc0208e011c6207d4038805b80b601745298a650692294202ec66709ba13043b786d300ba01860a68dfd0b05017656f8b8d040a2e0202dc61f00b613742f1908080b708a402d8349057628e202dca3b04462a52020c03703fe076ca86898f069225fa01fc0010d0212d400f80890a8224e41858025006203640e48155082a00fc30786130406197c72d8958807f00041d396a319f6141c00096a30752046c07e810d074e12d404489392b3610543408541061600c406c81c9017e055419d803f219a0314903931d04fe095c0208e3117e6042c0d68ea680831fcc0ed403f8002183431b895880630004010816327da0edc24140258002007c25a86810112150449c8025000e566c7c2921b00420b7c3eb91a91fea317467d811b0a9a1b14a7080a703fa5bfc3288436804b000425a84830042000425a8089000d007e9b6800080275cc43bb86df2e824842003c0010d0224e47c280d88003007c00080250a9a016c19f827704c2034c1758007074a0e54ad8831d22a6049409c4007803e016c841802500021534009827704c2034c2958007052a0cfc7c880410062018401f80330902066c88f805d2bae01d4054807705a901d60ba84f11d51016e000840f004a016c01f831d0c1e185c23a84a1152e025a02dc0130142001c018861f03361bf42ea807500b63abc47f87e102a2173cb78829c80eb004c2ea80070062187c020866501ee072c05592c880b702840038013006219941a4815100b500fe000854d1f220094020803e80c300042a68f91004a01048fe85b7007f01ac76f83650631001e000854d1f2200941d19613073e45a420784a122a600fc003405b833a063a012d61b0001007e000961b003e12dc50b868308be0d8c841839303e63f1200fc0f50001004e03a8031008208b4009815704720ca4aa140138026000419f8025074608c416d8227006208b40f380ab00b6136c010807501be06b400f848305da0e5c09f910122661c140cd873d01e5007e01080750002420c19f82eb0a5614e402e82a3048a4c148528de31b820184ae79153003d018624080d70a79016e00080ab0b9e00c430f802506620cfcb0c92b72b9e04341cb90832616020c71485390341004e287834b0a1e000400982e90461004e050850f08aa010411c822702ae0e3419883570d26062c30f87c2801f01f4040400180b609a40098041001e00042e882310692072a000c041001e004c000826900c20b1c01886672d120a2a007c0790062000403082dd04d20b1c333800f00260c2411a977b20e21d6c2fd90f1044e079c1ab821680f300c4020800100c20b7413482c700b6004c30e8237057a08c40e5862d08da5e5c1a482c90abe1e5a030c04100420004a5b8397066200c40308269002619bc0fd80cb024d01860008269002618741ac83630f9204ac3a8823700c210240cd83dd03d901862e88178807b)))) (q (q (ReplayFast.packedGroup 6 0x3f418995f7003e04f401a80f9007611fc86c946500a204cc024952d01fe16348e780b72f0d03fe07e8553022d01260c983830c2a0bcc08b403b817657dc07c8133263e06a4241803b0b26166c85280ff004251a4060933d020a22b4888804902ce107cb2389891162075cb1681e2820b02ecafb80f9263e06a42cd8593090651a406180c106260414391933306d1046e179859c81fb002c01a80fd263e050a07ec00b017657dc09e803501f216cc07c847f062601442b583a50c32586c82c4035801602ec98f91751d6d007e04180bb0016007c18980f52bee4c7c090811b2e8200ec23f946501fa167a00fc0bb01ea4c7c0a98035023606a4afb85b300a215ac00f8195237103f602880d70c2a03f416882f30d52513490f91d2807706a42418445007505162b8919a8287054c0d4413d801602ec07b931f1d6d03161e583c502bd0006062800081330264000409f813e0002048c091000104ee0fe800082671b14000412f876e0002095d4d10001049e6328000824b55340004123a42e0002090d6cb000104768668000823724e40004119a922000208bd3db0001044e9188000822342fc000410fa13e0002085c663000103e632d800081ef195400040f58d020002079c651000103c6327800081db193400040df8c96000206cc6390001035e31b800081ab16b400040d38cba0002067c6610001032e32f800080df194c00040698cae0002032cd5709d23532005c00b268237d2022c6ad00dd002e6fa806b000201a47a88f5f07b23d646fa86e7001606c47ad80651e9e36846d1801d008a3d2c906800480d300047ac8f5f07b237d40d88f5b00d200748ce90b4818f00840cf82de801300240b184411d9500364bf800d13d502ee06390270176033c80f40bb81763d1c74040bb800202ec06386370cbe19cca778e808177000406380bb006e032c7d980d30c6e319432f80cd0d0226241118fd522a63a02069c0c701a6054c80f40d3818e409c067c1b11d024d0480b40cb8002031c81381f32e621a0432f86370792407c0d88e812392405a064c18d0ce9031e06393411d01031e00084b5018e09c405d807103d5031e98f8e8081773a04173931f00d601b47a98019015a04cc09d404d8026017422f804d19d2023a026c1b7000e371c6e29051011e139c26c80a9009a34aa047c08f014f00840538483001e00f4162802503e622c400980a0814f000416280a6816b127405040a7893a12d40f988b101434894000403da3be00f204bc001062657dc67d8481074e102cbd281fd08be068a047c08f012e000416f90830cae09c49a08e86812f000419f808f07020b7a047c001011e051c04ac0010232023c03590830cae3a1a047c0010042003c08b8089011e018c19f8119012a42349d2806b08be0a8c0d180870c6e4cea04ac001000e019c31b86392bee070484b820930b23a1a033c02107a6019a047d5a30595022600080210906018c19f8117001e420c3248089059615c4033c21500cd02260108063067e04641e98067042a4e940f685b280cf46dc141815d081a0022031d2870001001e0318b25000e03340008b4f164a2bcc30f806316be078425180670046008458a8ed1269634545818b430c720e8c1e9882e80cf018c5af8b4f09462c940f08af30c3e199c26c84e7287e4e645a183a316c5018e0448b6300c62bcc03380cc811300040318b430b9e1a0404186c516ce02ac5a7863102ea02249b683dd012a025c2e980a10532023a050c61f15e5023e2e787ab0e9e10249868397011d025e2f487a10f1a16142f9860125910256000806301750226000854d0d021b1493c973f12b24f7cb654083896a0002031c001019a020c3408af310de2c94943924d149a018c0c08b1481072bcc5b180cd0106022400084b52a5a06f4340886f004a19d41b390b481130004943808380022d3c592805d0112020c581934b041a2c52044cb25000f001c526408380ba17340db8b2503c22d3c30f80a50042020a033cb250c3e2d0c2e88b4f035a022402e81e109be115405280670db229340118ed0811300045a182370ba221bc34084b5017606f40558143052e420c1d880248107000431c886f0aba020c34084b503fa3174a969059018a4c72041c05d029e019c526855d07a61734b0591a280bb336c077805d1aea21745af405d8002020c4b1805d072e4034ae786450ae629c4652814a80bb020c02e80010026258c80683a30ae6117c18b904280bb336c02e82bb16bd0176000808300ba0e9c69d84db0042004c18b83ad074a02246a889630bde1e8439d80f3052e35dc1d885ad0a9652f49e0405d8106022404a8cdb01de187c3d586f1012e0e9c02e8d3a812f336ca27821b2a762d7a04ac6670cd2008c196405d80ba2d7a044c5cf074634ea041cad3000e336a026c5cf1ccd001e00388b1002601340898083012e2d7a041c013036e019e27081130a4e50343bf404d945613840db85270f0e1cbc9c680cc8027004c50c83571455004e0d6814f1aa1001e0008007179e013401b81ad002607cc8fc8681096a179c57990912729004e0038bcf006e06b402681d50026000425a80748027001c5e78013009b001c5d2401381de13840ee8357036e149c3c3872f271a2bca003c013000e000405a86810cea12d4a9696df009a4774012404d800212d434080890a81) (q (ReplayFast.packedGroup 6 0x1c2029c0c103762052027c003000a0364181838f1d0e04e423d859880570e8c015404b800a0da48a082412e06504200dc01b008f00e47434045a1f6001200dc01b000500e6ab88052805f02a4ab088bb25fd00b6016855d000a16cc04886731d0e53bc029402d805a001406c961b0a9a601c094823b21f653e400a813f0272469c14d815b06d2048a016c02f005a284c5188047144900b601780451aae338402e81e1005a00e400f808e805b000c27291bf00590116017804501523354023c17509da045467491e5058a39fa022c00501b20114674815d0042084457b90f500120cbc6f1830c808b00bc01c804500ca0b14025404582ea007c15182c50fda39fa01cc0391f6e07846a68175022900e61738e84805f000c19a8d7319ba35f451681e109da00b417391bf1d0900b67db8e2f1ed601b2002c005026e000c0168083234d00b60028135005a040c00194dd01e2186405d8553000a04d40178137018200b485a8003020653740788619007216cc2b58046805b001409a81030006537402780df0c32154c0028135005e00640168137017e000c027867303d2037c89e80c10206092c2ef94e50089013e0028135020600bc0168137018202fc89e897301a6035c12585df07964d14022c73717f6404201cc8d5000900ae19f809b03f1006e0379082800b001400d8003210601bc743401ba63e1b9c9a0800505ce0f6c0364005800a014c0158003000a07cc00d80af016209241e48039090201fc09c80b52e86591c4af8e87009e15b407891b8807300ac00281f326ee00e200dc02b000a07cc00d9377003600e60148e8712e216ca00dc00303e64aec2408045078e04e405a8467087a006a015c003000a07cc06b802b00f2014c042803926ee1f1403f919d12be591c05a4039800601e406b8029011a0f4c309847b00aa045c01c8138811b0334001895f1d0e0b0c03782a1249a05aa042c00300a607cc058807f26ee00dc06680290d1a42d4743806f010a0e5c23d83d312be5d0c04f924d01fa2622042c0b1000600a434690b5006e02b40f98271027202d4244866701ba2624bab8dd1016e261a03fc053000607cc95d84810f8a42d409c80b52e86257cb23405383e61b9c98f806d268201ac4c582c5015a006405d9111010a1094082402ba6a200140158045800633ec2408243015e030c0dd8467027100ae152802b0b2a163c2e2402b800a07cc9bb802900560a9406b80d30ce60114ba1808c808b00140f99377005200ac02280550865011606b80d30ce60a94001847b266a14da015c54b01aa51ba014c45f140e02ea002c0830007000c06c80cb024a0014014401b83ee259a001c02b0006006c01480f50222032c2d9860d0251006e03f91ad2446032c085860d0af216ca001c02b008a057c05d80530b6603d4065860f00064fb43ff40038056057c05d93030132014c07a80450b66420cacd85710006257c142833b06ca006a022c11100a500ae06b80cb01ea0114002d19d2e8601fc05d800502ae473c07f4003800600ac152917f0156035c09380cb07c65f02055c02b048e22640d9402b800645fc01540038156036409280cb019e000c33992c501724ac42cd802922ee4674475880702e102e696282830502454c8bb919d053e201c956817081570a9444580d7024e032c3398287011902660a88e8280ff467403f404581ae032c07a802880570494014c0030056026422f80bb03ca00a48e48045027a3fec28e80ab16760aec65b40298056000c04c845f017600a40f2805f202a3fe490a85e502cd026601586e700064d0405e80b9013102f68528b6a81731b9c0f280bb01c64f7204cc02b2682000c80a805f131602ea015c02b00a7014c0af80ba80a7000c981845f02a20e9c025c5b31d0d00ae087802b0b26012c05d97251cd500ae06b80cb0ce6043c093800302a200ac07f80bb239a117a015c6a700a602641d74003800600acba380bb127a3a0a015c02b01ae032c8ce97430176001403fc0e1235a1b9c6f2400582aa18f40ab40038056043c2c99021000645548d280bb01c20552001c02b021e165400180d7019619cc093857d1ffa3a0c6db8db50dce01fc78c80051fad00ae015902d1ed605740b082c32a5e3dac0ae8ce908ca02f406d402b80564674ba183c901764084133814b24464062015c0b900560cd40b4817902ee3a0c071952e82f34ac474191532b8102e6015833502d21a2489a80b902ed05a600384ed16b502e644c81832aa900ae05c802b253e4082015c0b902d200aa0bbce8322725c320b4c673226a1a240c38e82805740bc05c816900061a247fe80cb01b205dc0038233005505de06580d902ee49341b28bf3201d05de06c84e5092a13c47bb8973048905a69588819055a084c1e040b982d202e495883bf256205dc065860d0b8905de33992b107f2181404641698792467421c952e82cf40c402f901c82c30574482415f82ae055488f8e7e82af3a0c02f8e7c82ab079474141519cfe06c473e414b9d06017c0f28e7d078a39fa084c10921c9051e1a4800d0151050e7478e9103ca3a3209ecfb503ca3ec2082c1b7155d03fe0f28e7e81fb5c440ff40b7828225fa024c1b700b900ee75a80359d52079475c401f89ce13c402e400b817657dc005801f027a03f401a803b00a203e4024858b210646e2024c0bb0016) (ReplayFast.packedGroup 6 0x143c00481bd0006001c008802105be120c62e80330027091433a8191276d00462878ce9002238ec75c81e1003e02a2008c50f19d201c475c40078006005400480d901f2143c0a783572966004c0ff80a90692001c0ac814d1306382422f4007802202a2001c015037a002406c80f9004e143c001814f06ae52cc00981ff0152001c008c2df021a022401794ea800f143c009814f03fe0d5c054834901b233a40388fbb0076012c88b838e800700540de800901b203e40138003018602c40609117000e00e40248133005a0b0c2cd858d1cc2004439183d2807300540138003037a002401082df0906043401e800b013e146401d844102c600d601c8674800f06f4003803505be04340db800a806b143c674803480070134001403589d23ae2001c1bd0012036407c850f0042003c16f848318ba043401e800b013e146401a8ecb02ba021c8ca838520b20c440018056809b06f400480d901f20124016859b242a05b2016c50f19d206f401640498a1e33a40a9802d808e00ec054807103c20282013c50f004e4cf417391bd079201340168053007613a400980491d65014e2879572809b143c00a804d000e55cc02781f3004e4cf41e482e72b420364002848108f643bc02b95991ca2065c1e9404d809e1274287933d237a0b9c0e6804d09da014423692af0a4205241ee831e80a307cc00480c9048901362878027009e0b9c19a85d51bc23b0201cc0fb032259c2014c02702a64c7c0148004806f06e4ad340338876484c9418086805733a400f8e928047002404185428013005402980f500720024b6f8023004e55cc0d14023805600e40198023090500ce01580f50012414c01c952d075211fc76f805100a600e400488e3005611fc1e9867301ea016cba191cc805703d40049053007254b4b6f805311c60b7c245848519d2080c30984750056068c8d3812f08360664888831e8057014c0289486804703d40049053007254b4b6f805311c619cc028861308ea11fc0398055290a16842ab81a926de105cbc080328013014c07a803900b20024015802319d23dac16f90bd232a0f9a011c059006e00240118067035a0132033c67301ea014401c84f100420b7c12282a300ce46c2026c0530072415a015c0f5267a00aa01bc0f500720132004c0090b9a03d401b80cd00de283405189f280df0024066803701ea199403789eb0aaa2792037c009019a00dc2e680f5140e028a02cc00901ea02a4037866500b200dc5088141019901be05485cd01ea001c6a88d2b179e11540514059815200242e6861d01ea199403780ef15ce2edc0f082bb09be11544a882050dba1ea43d38a59170e1cbc3c182d106ea380c02c406f8152002407a806f10ba2d1a037c0a90cca002430e81e102822cdc0a78d148013008c07a80090152284c6928d5717923534af68b4909be199430f81e128f5008e02980f500725e64ad8845f00f2520c0d18557035247b4bd2400981ea002451880372db22824512861f09be04c2004c0f50012128c0778cd516b226446ba82bb0cca03a419680232cb60d04037400980a603d401c80091a8235d46708be72e0211540f0861f014a0b7c04a80a6801303d4332800919aa2e7c65c84ed0c3e4bba004c0f500122bb40778bbd057613b426f892e8013199407a800916b2264415d80e9065a008c1ad965a804734dca1e84db0045002630f866501ea078445184ed1a2a31d459e82d1057624bc26c943d00420394004807c80f3014c07a80392f3256c422f81a31c0a1aec0898a772f4900ae33980f50072009c8de907503e60314016802b008d000e86c800280ef046c001406f80f6000a034c097000501960bf800280af0bf4001405381ee000a028c0ed0005013e8ba800280970bc4001403980d2000a014c051007200a41d3804b032a4524013804f00a6068c0458043063d014e00180f70ce9013e0018027048a426c33a80f70345012e0019149004e5cc43bb81a301e6102a01cc189276d00a60139149007200a2023c121003e00ea022c1f300ae048201cc039229211fc01380e7082a426c7f4804502c500e68a4847f004e51247fa818902c600e404580458b660c7a01cc027229200a62d981a2804f000c01480f7004d00ae373914911c900a60018029027607cc03490828053000c18980d701f203d499e81f32b3255cc01580d701f219cc9629735052a12140148482805b0b7c03b82448053000c06c97cf239e05fa00dc98902825be4270897e802b0c4c0014005800606a48ba8080800700140958003000a00e401680d90036005430980110182469c027401b808a005600a801b03e6001401c80d9005238bc4c481d704460f4c72340298072006c3c44015805a03540234003803607cc01c802d000a036400a8003060e504ca0895d5222e0da40259739055e03542d5911300fe3a1403282448007006c01c802d008e035400180530051000e0f9800326ee1f1472380b51312075c111964680a700b4002823f008e006c06a916b0b1e000c037801503e600e412d924d2f0e0aaca198e47016a1adc4c44015803600e40168053008e07cc00280d9000603542ca858f0b36469c09c80bb072e120423d809f26ee00544c481d72c8e07fc74485e12de5014e01680c1017e006c0f98039000a0c1ca0994112b56070c742805301aa091403f8065a6ee))) (q (ReplayFast.packedGroup 5 0x36019801501b2001430b9087009e001c4c5800300121504196805d234e117c14d836920a600c450881470055002e0278007000a002400580370996569c2a091a68017013c0048483090a010c01a4007802a00140108007009e004c16f800b02c60224b90400b8042013c62e8483001e03641c2841520b24df40634007802a00144c5800301b2047402e8019000e09146f1800b1ec602a2005c2450292036408e832d06920eac0868010800f005406c811d2d660016001801501b200240038021058a0034011832d00ba002c07c8019000a120400d90f5005237ec01389ea8053378c0e494b502c5009e19682c506923a5200dc00901b203e41628005090238fc01180ef05ca091475f81491bc606ac0758dfb142227ac27b834901d244a49c082b305fe385a00cc021214a00b4151400b80060034011805d002a03bc1968007058a008406c804f05be120c0868145007a002c04f80d1002643d48ca814306920d5405489eb163e06b47008e131d4e0874110827b04d6047a009c021009e317416f800900250036003800d009e00a416f400d802a0364004811d01f246fc0284007800e00cc02240078006008c0198007003e01c402080a8800f008c019800d19d23f1c00c80071f82013c02f80748033008c019800d19d24d0471e400d802a000c077861f065a0b24674805d01b200240179647003e00349a0801901f2046400d801d12ce05d4825401d81b201942cf401b893a11b4316866701b20ec48e7911f00ee126422385a32e161d7200cc397005e33a4004804f008e54d409997111311003600a80d9000e013c0de88ad008e120ca9a81bb0032185c2cd80c1222e4c8a003d055208e099c75f812d2095000e28780270006013c0038ce90066003400e8fcf036e006a00ec50f003e13a403880a9190a2f3c86b8ac080371364287802f11620bbc2e985d52452259a006c50f19d2013c24e83dd001a4d0471f802f116211b4b27926e801b429400680050dce01ac036801d01621094484400d87ba1274287844b131602d4a4d802e800f00248418003009e006c15190a5048a378c1628007004e00142408dfb03fe023c0758e3f0a1e00bc01c800c8037001c00a82c50042000c02780270a1e036487a815d005a001471f8481006622c40eb96470cca00ec0b18101020e378c08483111bf6015c2a5801a8077143c00382c50006013c0138021005a38fc0199647005e22c400284811ed609e4220850b039237ec0ff803912fe57fc0494039857639ca019c009210500b622290a5010d001e28796b3048a143c00880fb000e469c0b24011854648dc1384007848a00240da4003804e) (q (ReplayFast.packedGroup 3 0x346748e3f005e007c75f400d926a117a005c01501b2000408e8009001d000e001801501b2000408e805d001203e40038005021a11f40b986ff0eb60034005800fa10607ca006c005006605f2005c98b1c7e002406c80f9093a0474841802f003a007c316816f12cd00060038015000a262c001804f00160034241848518ba0e5c1e1810d00664aec00b90c120b2009419680ef00ba05cc034870700021b4401f80610021003600a80051316036430b9087001a039c0098019001e07ba00cc00d00c6004eab98004802328444f5809d130d0036019801501b2001430b9087000e262c0068ce908764844007c0b30049) (ReplayFast.packedGroup 0 0x200249264001800e005406c8001023a00144c580030016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36088 : (runProg 6 (evenMask 217) (s36088,get4 s36088 0) p36088).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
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
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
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
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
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
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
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
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h4 h28 h30 h52 h56 h64 h76 h84 h86 h90 h96 h100 h106 h107 h110 h117 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u22 := (R u86 Z1076 86)
  have u42 := (R u106 Z2136 106)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u117 (R u86 Z2807 86) 117) 126)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36088 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3988 u76 76) u90 90),Z7714,(R u1 Z4 1)⟩,⟨(R u1 Z825 1),(R (R Z4847 u76 76) u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1931,(R (R Z5431 u96 96) u100 100),Z1931,Z1931⟩,⟨(R u57 Z2942 57),(R Z6750 u4 4),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4272 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R u86 Z1126 86) u118 118),Z4972,(R (R u86 Z1126 86) u118 118),(R (R u86 Z1126 86) u118 118)⟩,⟨(R u106 Z2177 106),(R Z5554 u107 107),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u126 Z3302 126),(R (R Z6843 u4 4) u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4492 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1379,(R Z5097 u84 84),Z1379,Z1379⟩,⟨Z2431,(R (R (R Z5679 u100 100) u107 107) u127 127),Z2431,Z2431⟩,⟨Z3564,(R Z6936 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4739 u76 76) u100 100),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u1 Z1675 1),(R (R Z5327 u90 90) u96 96),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2632,(R Z5868 u127 127),Z2632,Z2632⟩,⟨Z3761,Z7278,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4046 u76 76) u127 127),(R Z7750 u28 28),(R u65 Z25 65)⟩,⟨Z878,(R Z4881 u76 76),Z878,Z878⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5455 u107 107),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z3018,(R Z6772 u4 4),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z307 7),(R Z4322 u100 100),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u71 Z1163 71),(R Z4994 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2248,(R Z5586 u127 127),Z2248,Z2248⟩,⟨Z3380,(R Z6860 u4 4),Z3380,Z3380⟩⟩,⟨⟨Z499,Z4536,Z499,Z499⟩,⟨(R Z1469 u30 30),(R (R Z5121 u84 84) u96 96),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2477 u64 64),(R Z5717 u107 107),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3611,Z7006,Z3611,Z3611⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z4761 u76 76) u84 84),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u106 Z1743 106),(R (R Z5347 u90 90) u96 96),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2660,Z6149,Z2660,Z2660⟩,⟨Z3828,Z7369,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4094,Z7798,(R u65 Z62 65)⟩,⟨Z961,(R (R Z4912 u84 84) u107 107),Z961,Z961⟩,⟨(R u71 Z2018 71),(R Z5487 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6792 u4 4),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4396,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1203 u22 22),(R (R Z5028 u107 107) u127 127),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2316,(R (R Z5618 u96 96) u107 107),Z2316,Z2316⟩,⟨Z3437,(R (R Z6883 u4 4) u52 52),Z3437,Z3437⟩⟩,⟨⟨Z559,(R (R Z4620 u107 107) u127 127),Z559,Z559⟩,⟨Z1553,(R Z5146 u84 84),Z1553,Z1553⟩,⟨(R Z2503 u110 110),(R Z5742 u127 127),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3661,Z7064,Z3661,Z3661⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4798 u76 76) u90 90) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1791,(R Z5371 u90 90),Z1791,Z1791⟩,⟨(R u117 Z2764 117),Z6635,(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3864,Z7465,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4162 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z4947 u90 90),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R Z2078 u100 100),(R (R Z5520 u96 96) u127 127),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R Z3121 u122 122),(R Z6814 u4 4),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4447 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1312 u28 28),(R (R (R Z5075 u84 84) u90 90) u96 96),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 Z2364 62),(R (R Z5642 u96 96) u127 127),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3491,Z6900,Z3491,Z3491⟩⟩,⟨⟨Z641,(R Z4671 u127 127),Z641,Z641⟩,⟨Z1591,(R Z5181 u84 84),Z1591,Z1591⟩,⟨(R Z2581 u52 52),Z5818,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3722,Z7173,Z3722,Z3722⟩⟩,⟨⟨Z777,(R (R Z4825 u76 76) u127 127),Z777,Z777⟩,⟨Z1876,(R (R Z5402 u90 90) u127 127),Z1876,Z1876⟩,⟨(R u56 Z2881 56),(R Z6731 u4 4),(R u56 Z2881 56),(R u56 Z2881 56)⟩,⟨Z3886,(R Z7589 u28 28),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4004 u76 76) u100 100),(R Z7728 u52 52),(R u1 Z12 1)⟩,⟨(R u65 Z843 65),(R Z4853 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1945,(R Z5437 u96 96),Z1945,Z1945⟩,⟨(R u57 Z2947 57),(R Z6755 u4 4),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4284 u90 90),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u7 Z1132 7),(R Z4978 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z5560,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3321,(R (R Z6847 u4 4) u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z431 65),(R Z4506 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1389,(R Z5104 u84 84),Z1389,Z1389⟩,⟨(R Z2451 u127 127),(R Z5685 u100 100),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3570,Z6968,Z3570,Z3570⟩⟩,⟨⟨Z679,(R Z4745 u76 76),Z679,Z679⟩,⟨(R u65 Z1695 65),(R Z5332 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2638 u52 52),(R Z5963 u4 4),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3775,Z7295,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4059 u90 90),(R Z7760 u28 28),(R u65 Z29 65)⟩,⟨(R Z887 u22 22),(R Z4887 u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u7 Z1984 7),Z5459,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3022 57),(R Z6779 u4 4),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4342,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),(R Z5000 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2252,(R (R Z5591 u96 96) u100 100),Z2252,Z2252⟩,⟨Z3386,(R Z6866 u4 4),Z3386,Z3386⟩⟩,⟨⟨Z514,(R Z4551 u127 127),Z514,Z514⟩,⟨Z1475,(R (R (R Z5129 u84 84) u100 100) u107 107),Z1475,Z1475⟩,⟨Z2485,(R Z5723 u107 107),Z2485,Z2485⟩,⟨Z3616,Z7019,Z3616,Z3616⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4767 u76 76) u84 84) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u106 Z1756 106),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2664,Z6213,Z2664,Z2664⟩,⟨Z3832,(R Z7390 u52 52),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4103,Z7818,(R u65 Z66 65)⟩,⟨(R Z968 u84 84),(R Z4916 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2023 71),(R Z5498 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3102,(R Z6798 u4 4),Z3102,Z3102⟩⟩,⟨⟨(R u7 Z336 7),Z4416,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1242 57),Z5034,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2321,(R (R (R Z5624 u96 96) u107 107) u127 127),Z2321,Z2321⟩,⟨Z3451,Z6887,Z3451,Z3451⟩⟩,⟨⟨Z599,Z4628,Z599,Z599⟩,⟨Z1557,(R (R Z5159 u84 84) u107 107),Z1557,Z1557⟩,⟨(R u57 Z2515 57),(R Z5794 u107 107),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3671,(R Z7080 u52 52),Z3671,Z3671⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4804 u76 76) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z5384 u90 90) u107 107),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6677,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,⟨Z3874,(R Z7481 u52 52),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4183 u84 84),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u117 Z1067 117),(R Z4953 u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z5525 u100 100),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6825 u4 4),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4464 u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1358,(R (R Z5080 u84 84) u90 90),Z1358,Z1358⟩,⟨Z2404,(R (R Z5654 u100 100) u107 107),Z2404,Z2404⟩,⟨Z3505,Z6912,Z3505,Z3505⟩⟩,⟨⟨Z649,Z4687,Z649,Z649⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5192 u84 84) u127 127),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R Z2586 u52 52),Z5826,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3737,Z7183,Z3737,Z3737⟩⟩,⟨⟨Z783,(R (R Z4830 u76 76) u96 96),Z783,Z783⟩,⟨Z1899,(R Z5410 u90 90),Z1899,Z1899⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),(R Z6735 u4 4),(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩,⟨(R Z3923 u96 96),(R Z7593 u28 28),(R Z3923 u96 96),(R Z3923 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4022 u76 76),(R (R Z7739 u28 28) u52 52),(R u1 Z17 1)⟩,⟨(R u65 Z851 65),(R (R Z4869 u76 76) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1949,(R Z5443 u100 100),Z1949,Z1949⟩,⟨(R u121 Z2957 121),(R Z6759 u4 4),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z288,(R Z4295 u90 90),Z288,Z288⟩,⟨(R u7 Z1141 7),(R Z4983 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2198,Z5567,Z2198,Z2198⟩,⟨Z3335,(R Z6852 u4 4),Z3335,Z3335⟩⟩,⟨⟨Z446,(R (R Z4512 u100 100) u127 127),Z446,Z446⟩,⟨Z1393,(R Z5109 u84 84),Z1393,Z1393⟩,⟨Z2456,(R Z5691 u100 100),Z2456,Z2456⟩,⟨Z3579,Z6976,Z3579,Z3579⟩⟩,⟨⟨Z684,(R (R (R Z4752 u76 76) u84 84) u90 90),Z684,Z684⟩,⟨(R u65 Z1703 65),(R Z5338 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2644,(R Z6005 u4 4),Z2644,Z2644⟩,⟨Z3782,Z7303,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4067,(R Z7765 u28 28),(R u65 Z33 65)⟩,⟨Z917,(R (R Z4893 u76 76) u127 127),Z917,Z917⟩,⟨(R u7 Z1995 7),(R Z5475 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3032 57),(R Z6784 u4 4),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4366 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,Z5006,Z1182,Z1182⟩,⟨Z2262,(R (R (R Z5597 u96 96) u100 100) u127 127),Z2262,Z2262⟩,⟨Z3413,(R (R Z6872 u4 4) u52 52),Z3413,Z3413⟩⟩,⟨⟨(R Z540 u76 76),(R Z4595 u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1487,(R (R Z5133 u84 84) u100 100),Z1487,Z1487⟩,⟨Z2489,Z5727,Z2489,Z2489⟩,⟨Z3620,Z7026,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4787 u76 76) u90 90) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1765,(R (R Z5358 u90 90) u100 100),Z1765,Z1765⟩,⟨(R (R Z2714 u84 84) u120 120),Z6329,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3841,(R Z7446 u28 28),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4119 u127 127),Z7843,(R u65 Z70 65)⟩,⟨(R (R (R Z994 u4 4) u28 28) u52 52),(R Z4938 u90 90),(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z994 u4 4) u28 28) u52 52)⟩,⟨Z2041,(R (R Z5509 u96 96) u100 100),Z2041,Z2041⟩,⟨Z3106,(R (R Z6804 u4 4) u52 52),Z3106,Z3106⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4424 u96 96) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1274 121),Z5040,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5630 u96 96),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3456,(R Z6891 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z621,(R Z4646 u127 127),Z621,Z621⟩,⟨Z1563,(R Z5165 u84 84),Z1563,Z1563⟩,⟨(R u121 Z2542 121),(R (R Z5801 u107 107) u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3677,Z7123,Z3677,Z3677⟩⟩,⟨⟨Z764,(R (R Z4814 u76 76) u100 100),Z764,Z764⟩,⟨Z1823,(R Z5390 u90 90),Z1823,Z1823⟩,⟨(R u62 Z2789 62),(R Z6715 u4 4),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3878,(R Z7488 u52 52),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z194,(R Z4255 u90 90),Z194,Z194⟩,⟨(R u86 Z1108 86),Z4959,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R Z5531 u100 100) u127 127),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6832 u4 4),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4478 u100 100) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1368,(R (R Z5086 u84 84) u90 90),Z1368,Z1368⟩,⟨Z2413,(R Z5658 u100 100),Z2413,Z2413⟩,⟨Z3512,(R Z6922 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z653,Z4704,Z653,Z653⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5316 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2602,(R Z5837 u127 127),Z2602,Z2602⟩,⟨Z3750,Z7220,Z3750,Z3750⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4836 u76 76) u96 96),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u117 Z1905 117),Z5420,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2933 57),(R Z6741 u4 4),(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨(R Z3971 u127 127),Z7613,(R Z3971 u127 127),(R Z3971 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4031 u76 76),(R Z7744 u28 28),(R u65 Z21 65)⟩,⟨Z859,(R (R (R Z4875 u76 76) u107 107) u127 127),Z859,Z859⟩,⟨Z1957,(R Z5448 u100 100),Z1957,Z1957⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6763 u4 4),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u86 Z292 86),(R (R Z4310 u90 90) u127 127),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u7 Z1148 7),(R Z4989 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2210,Z5575,Z2210,Z2210⟩,⟨Z3372,(R Z6856 u4 4),Z3372,Z3372⟩⟩,⟨⟨(R u106 Z484 106),Z4527,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5116 u84 84) u96 96),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2463,(R (R Z5697 u100 100) u127 127),Z2463,Z2463⟩,⟨Z3594,(R Z6997 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R Z700 u110 110),(R (R (R Z4756 u76 76) u84 84) u100 100),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1715,(R (R (R Z5343 u90 90) u96 96) u107 107),Z1715,Z1715⟩,⟨Z2648,Z6041,Z2648,Z2648⟩,⟨Z3789,Z7338,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4086 u107 107),Z7788,(R u1 Z41 1)⟩,⟨Z943,(R Z4907 u84 84),Z943,Z943⟩,⟨(R u71 Z2010 71),Z5481,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3048 121),(R Z6788 u4 4),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4379,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1199,(R Z5022 u107 107),Z1199,Z1199⟩,⟨Z2295,(R Z5602 u96 96),Z2295,Z2295⟩,⟨Z3427,(R Z6878 u4 4),Z3427,Z3427⟩⟩,⟨⟨(R Z545 u107 107),(R Z4614 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1498 u125 125),(R Z5140 u84 84),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2499,Z5736,Z2499,Z2499⟩,⟨Z3653,(R Z7034 u52 52),Z3653,Z3653⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4792 u76 76) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1773,(R Z5365 u90 90),Z1773,Z1773⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R Z6563 u28 28) u52 52),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,⟨Z3860,(R (R Z7451 u28 28) u52 52),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4143 u84 84) u100 100),(R Z7851 u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R Z4943 u90 90) u107 107),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨Z2052,(R Z5514 u96 96),Z2052,Z2052⟩,⟨Z3117,(R Z6809 u4 4),Z3117,Z3117⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4436 u96 96) u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1280 121),Z5049,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 Z2351 62),(R Z5636 u96 96),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3471,Z6896,Z3471,Z3471⟩⟩,⟨⟨Z631,Z4655,Z631,Z631⟩,⟨Z1571,(R Z5172 u84 84),Z1571,Z1571⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5809 u107 107),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3696,Z7147,Z3696,Z3696⟩⟩,⟨⟨Z772,(R Z4819 u76 76),Z772,Z772⟩,⟨(R (R Z1843 u4 4) u52 52),(R (R Z5396 u90 90) u127 127),(R (R Z1843 u4 4) u52 52),(R (R Z1843 u4 4) u52 52)⟩,⟨(R u56 Z2834 56),(R Z6724 u4 4),(R u56 Z2834 56),(R u56 Z2834 56)⟩,⟨Z3882,(R (R Z7529 u28 28) u52 52),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4266 u90 90) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u86 Z1116 86),(R Z4966 u96 96),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u121 Z2128 121),Z5540,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3232 u64 64),(R Z6838 u4 4),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4485 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1374,(R (R Z5090 u84 84) u100 100),Z1374,Z1374⟩,⟨Z2420,(R (R Z5673 u100 100) u107 107),Z2420,Z2420⟩,⟨Z3522,Z6929,Z3522,Z3522⟩⟩,⟨⟨Z659,(R (R Z4733 u76 76) u84 84),Z659,Z659⟩,⟨(R u1 Z1663 1),(R Z5321 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z5852 u127 127),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3757,(R (R Z7255 u28 28) u52 52),Z3757,Z3757⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4841 u76 76) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1919,Z5425,Z1919,Z1919⟩,⟨(R u57 Z2938 57),(R Z6745 u4 4),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R (R Z3979 u76 76) u84 84),(R Z7689 u28 28),(R (R Z3979 u76 76) u84 84),(R (R Z3979 u76 76) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3996 u76 76),(R Z7716 u52 52),(R u1 Z5 1)⟩,⟨(R u1 Z827 1),(R (R (R Z4848 u76 76) u100 100) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1935,(R (R Z5434 u96 96) u107 107),Z1935,Z1935⟩,⟨(R u57 Z2944 57),(R Z6751 u4 4),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z247,(R (R Z4278 u90 90) u107 107),Z247,Z247⟩,⟨(R (R u86 Z1127 86) u118 118),Z4973,(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z5557 u107 107),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R Z6844 u4 4) u28 28),(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4494 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1381,(R (R Z5101 u84 84) u127 127),Z1381,Z1381⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z5680 u100 100),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3566,Z6942,Z3566,Z3566⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4742 u76 76) u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u65 Z1689 65),(R (R Z5328 u90 90) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2633,(R Z5957 u4 4),Z2633,Z2633⟩,⟨Z3762,Z7284,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4047 u76 76) u127 127),(R Z7751 u28 28),(R u65 Z26 65)⟩,⟨Z879,(R (R Z4882 u76 76) u127 127),Z879,Z879⟩,⟨(R (R Z1975 u110 110) u118 118),Z5456,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u57 Z3019 57),(R Z6774 u4 4),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4324 u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1165 71),(R Z4995 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2249,(R (R Z5587 u96 96) u100 100),Z2249,Z2249⟩,⟨Z3382,(R (R Z6861 u4 4) u52 52),Z3382,Z3382⟩⟩,⟨⟨Z500,Z4545,Z500,Z500⟩,⟨(R Z1470 u30 30),(R (R Z5125 u84 84) u96 96),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2478 u64 64),(R Z5718 u107 107),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3613,Z7013,Z3613,Z3613⟩⟩,⟨⟨Z705,(R (R Z4762 u76 76) u84 84),Z705,Z705⟩,⟨Z1744,(R (R Z5350 u90 90) u96 96),Z1744,Z1744⟩,⟨Z2661,Z6151,Z2661,Z2661⟩,⟨Z3829,Z7378,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4095,Z7808,(R u65 Z63 65)⟩,⟨(R Z964 u84 84),(R Z4913 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2019 71),(R Z5493 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6793 u4 4),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4399,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z5029,(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z2318,(R (R Z5619 u96 96) u107 107),Z2318,Z2318⟩,⟨Z3441,Z6884,Z3441,Z3441⟩⟩,⟨⟨(R Z569 u28 28),Z4623,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1554,(R (R Z5147 u84 84) u127 127),Z1554,Z1554⟩,⟨(R Z2506 u110 110),Z5745,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3663,(R Z7066 u52 52),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z745 71),(R Z4799 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5372 u90 90) u127 127),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6653,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,⟨Z3866,Z7474,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4164 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z4950 u90 90),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z5521 u100 100),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R Z3123 u122 122),(R Z6815 u4 4),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4451 u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5076 u84 84) u90 90) u100 100),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u62 Z2368 62),(R Z5645 u96 96),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3500,Z6905,Z3500,Z3500⟩⟩,⟨⟨Z644,(R Z4672 u127 127),Z644,Z644⟩,⟨(R Z1600 u96 96),(R (R Z5182 u84 84) u127 127),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R Z2582 u52 52),Z5821,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3725,Z7175,Z3725,Z3725⟩⟩,⟨⟨Z779,(R (R (R Z4826 u76 76) u96 96) u100 100),Z779,Z779⟩,⟨Z1893,(R Z5403 u90 90),Z1893,Z1893⟩,⟨(R u56 Z2882 56),(R Z6732 u4 4),(R u56 Z2882 56),(R u56 Z2882 56)⟩,⟨(R Z3895 u76 76),(R Z7590 u28 28),(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4006 u76 76),(R Z7730 u52 52),(R u1 Z14 1)⟩,⟨(R u65 Z845 65),(R Z4857 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1946,(R Z5438 u96 96),Z1946,Z1946⟩,⟨(R u57 Z2948 57),(R Z6756 u4 4),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z271 u22 22),(R Z4285 u90 90),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u7 Z1135 7),(R (R Z4979 u96 96) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z5564,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3326,(R Z6848 u4 4),Z3326,Z3326⟩⟩,⟨⟨Z436,(R Z4507 u100 100),Z436,Z436⟩,⟨Z1390,(R (R Z5106 u84 84) u107 107),Z1390,Z1390⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z5686 u100 100) u127 127),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3572,(R Z6972 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z680,(R Z4746 u76 76),Z680,Z680⟩,⟨(R u65 Z1698 65),(R Z5333 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2640,(R Z5971 u4 4),Z2640,Z2640⟩,⟨Z3776,(R Z7297 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4061,(R (R Z7761 u28 28) u52 52),(R u65 Z30 65)⟩,⟨(R u86 Z897 86),(R (R Z4888 u76 76) u127 127),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u7 Z1986 7),Z5462,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3029 57),(R Z6780 u4 4),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4343,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),(R (R Z5001 u100 100) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2259,(R (R Z5592 u96 96) u100 100),Z2259,Z2259⟩,⟨Z3388,(R (R Z6867 u4 4) u52 52),Z3388,Z3388⟩⟩,⟨⟨Z515,(R Z4590 u107 107),Z515,Z515⟩,⟨Z1476,(R (R Z5130 u84 84) u100 100),Z1476,Z1476⟩,⟨Z2486,(R (R Z5724 u107 107) u127 127),Z2486,Z2486⟩,⟨Z3617,Z7021,Z3617,Z3617⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4784 u76 76) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1757,(R (R Z5355 u90 90) u100 100),Z1757,Z1757⟩,⟨Z2665,Z6215,Z2665,Z2665⟩,⟨Z3833,(R Z7413 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4113,(R Z7830 u52 52),(R u65 Z67 65)⟩,⟨Z969,(R Z4919 u84 84),Z969,Z969⟩,⟨Z2030,Z5501,Z2030,Z2030⟩,⟨Z3103,(R Z6799 u4 4),Z3103,Z3103⟩⟩,⟨⟨(R u7 Z337 7),(R Z4418 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1245 57),(R Z5035 u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2334,(R Z5625 u96 96),Z2334,Z2334⟩,⟨Z3452,Z6888,Z3452,Z3452⟩⟩,⟨⟨Z602,Z4631,Z602,Z602⟩,⟨Z1559,(R (R Z5160 u84 84) u107 107),Z1559,Z1559⟩,⟨(R u121 Z2535 121),(R (R Z5795 u107 107) u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3672,Z7090,Z3672,Z3672⟩⟩,⟨⟨(R u71 Z751 71),(R Z4806 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1817 u107 107),(R (R Z5385 u90 90) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6679,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,⟨Z3875,Z7483,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z4186 u84 84) u127 127),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u86 Z1104 86),(R Z4954 u100 100),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z2083,(R Z5526 u100 100),Z2083,Z2083⟩,⟨(R u62 Z3181 62),(R (R Z6829 u4 4) u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z387,(R (R Z4466 u96 96) u127 127),Z387,Z387⟩,⟨Z1361,(R (R Z5081 u84 84) u90 90),Z1361,Z1361⟩,⟨Z2406,(R Z5655 u100 100),Z2406,Z2406⟩,⟨Z3506,Z6914,Z3506,Z3506⟩⟩,⟨⟨Z650,Z4688,Z650,Z650⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5313 u90 90),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2589,(R Z5827 u127 127),Z2589,Z2589⟩,⟨Z3738,Z7189,Z3738,Z3738⟩⟩,⟨⟨Z788,(R (R Z4831 u76 76) u96 96),Z788,Z788⟩,⟨(R u117 Z1900 117),(R (R Z5417 u90 90) u127 127),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),(R Z6737 u4 4),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩,⟨(R Z3939 u107 107),(R Z7594 u28 28),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4023 u76 76),(R Z7740 u28 28),(R u1 Z18 1)⟩,⟨(R u65 Z853 65),(R (R Z4870 u76 76) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1950,(R (R Z5445 u100 100) u107 107),Z1950,Z1950⟩,⟨(R u121 Z2961 121),(R Z6760 u4 4),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u86 Z289 86),(R Z4305 u90 90),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u7 Z1143 7),(R Z4984 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2204,Z5570,Z2204,Z2204⟩,⟨Z3337,(R Z6853 u4 4),Z3337,Z3337⟩⟩,⟨⟨Z452,(R Z4518 u107 107),Z452,Z452⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R Z5113 u84 84),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96)⟩,⟨Z2458,(R (R Z5692 u100 100) u127 127),Z2458,Z2458⟩,⟨Z3589,Z6978,Z3589,Z3589⟩⟩,⟨⟨Z686,(R (R Z4753 u76 76) u84 84),Z686,Z686⟩,⟨(R u65 Z1704 65),(R (R Z5339 u90 90) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2645,(R Z6007 u4 4),Z2645,Z2645⟩,⟨Z3784,(R Z7305 u52 52),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4071 u96 96),(R (R Z7768 u28 28) u52 52),(R u65 Z34 65)⟩,⟨Z926,(R Z4896 u76 76),Z926,Z926⟩,⟨(R u7 Z1996 7),(R Z5476 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3033 57),(R Z6785 u4 4),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4371 u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1187,Z5007,Z1187,Z1187⟩,⟨(R Z2263 u42 42),(R (R Z5599 u96 96) u107 107),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3415,(R Z6874 u4 4),Z3415,Z3415⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4599 u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1495 u125 125),(R (R Z5136 u84 84) u100 100),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2490,Z5730,Z2490,Z2490⟩,⟨Z3645,Z7027,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4788 u76 76) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1767,(R (R Z5361 u90 90) u100 100),Z1767,Z1767⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z6331,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨Z3854,(R Z7448 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4128 u84 84) u90 90),(R Z7844 u52 52),(R u65 Z71 65)⟩,⟨(R (R (R Z995 u4 4) u28 28) u52 52),(R (R Z4939 u90 90) u96 96),(R (R (R Z995 u4 4) u28 28) u52 52),(R (R (R Z995 u4 4) u28 28) u52 52)⟩,⟨(R u56 Z2042 56),(R Z5510 u96 96),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3114,(R Z6806 u4 4),Z3114,Z3114⟩⟩,⟨⟨(R u7 Z344 7),(R Z4427 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1276 121),(R Z5041 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z5631 u96 96) u127 127),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3458,Z6893,Z3458,Z3458⟩⟩,⟨⟨Z626,(R Z4647 u127 127),Z626,Z626⟩,⟨Z1566,(R Z5166 u84 84),Z1566,Z1566⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5802 u107 107),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3689,(R Z7132 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z765,(R Z4815 u76 76),Z765,Z765⟩,⟨Z1829,(R Z5391 u90 90),Z1829,Z1829⟩,⟨Z2825,(R Z6716 u4 4),Z2825,Z2825⟩,⟨Z3879,(R Z7491 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4259 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u86 Z1110 86),Z4960,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5535,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u126 Z3203 126),(R Z6834 u4 4),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4479 u100 100) u107 107),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1369,(R (R (R Z5087 u84 84) u90 90) u127 127),Z1369,Z1369⟩,⟨Z2415,(R Z5661 u100 100),Z2415,Z2415⟩,⟨Z3515,Z6923,Z3515,Z3515⟩⟩,⟨⟨Z654,(R Z4707 u127 127),Z654,Z654⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5318 u90 90) u107 107),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2607 u118 118) u122 122),Z5838,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3753,(R Z7248 u28 28),Z3753,Z3753⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R (R (R Z4837 u76 76) u96 96) u127 127),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u117 Z1909 117),(R Z5422 u107 107),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2935 57),(R Z6742 u4 4),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨(R Z3974 u76 76),Z7614,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4042 u76 76),(R (R Z7746 u28 28) u52 52),(R u65 Z22 65)⟩,⟨Z864,(R Z4876 u76 76),Z864,Z864⟩,⟨Z1963,(R Z5449 u100 100),Z1963,Z1963⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6764 u4 4),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u86 Z293 86),(R (R Z4311 u90 90) u127 127),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u7 Z1149 7),(R (R Z4990 u96 96) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2212,(R Z5576 u127 127),Z2212,Z2212⟩,⟨Z3373,(R Z6857 u4 4),Z3373,Z3373⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4531,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z5118 u84 84) u96 96) u107 107),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2469,(R Z5700 u100 100),Z2469,Z2469⟩,⟨Z3595,(R (R Z6999 u28 28) u52 52),Z3595,Z3595⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z4757 u76 76) u84 84),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1718,(R (R Z5344 u90 90) u96 96),Z1718,Z1718⟩,⟨Z2649,Z6043,Z2649,Z2649⟩,⟨Z3823,Z7340,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4087 u107 107),Z7791,(R u1 Z42 1)⟩,⟨Z954,(R (R Z4908 u84 84) u96 96),Z954,Z954⟩,⟨(R u71 Z2012 71),Z5482,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3059 121),(R Z6789 u4 4),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4386 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u56 Z1200 56),(R Z5023 u107 107),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2299,(R Z5606 u96 96),Z2299,Z2299⟩,⟨Z3430,(R (R Z6879 u4 4) u52 52),Z3430,Z3430⟩⟩,⟨⟨Z547,(R Z4615 u107 107),Z547,Z547⟩,⟨(R u126 (R u86 Z1535 86) 126),(R Z5141 u84 84),(R u126 (R u86 Z1535 86) 126),(R u126 (R u86 Z1535 86) 126)⟩,⟨Z2500,(R Z5737 u127 127),Z2500,Z2500⟩,⟨Z3654,Z7035,Z3654,Z3654⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4793 u76 76) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1787,(R Z5366 u90 90),Z1787,Z1787⟩,⟨(R u117 Z2757 117),Z6581,(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3861,Z7456,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4144 u84 84) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u86 Z1051 86),(R Z4944 u90 90),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2058,(R Z5515 u96 96),Z2058,Z2058⟩,⟨(R Z3118 u122 122),(R Z6810 u4 4),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4439 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1282 u90 90),(R Z5056 u127 127),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u62 Z2356 62),(R (R Z5637 u96 96) u127 127),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3472,Z6897,Z3472,Z3472⟩⟩,⟨⟨Z632,Z4666,Z632,Z632⟩,⟨Z1574,(R Z5173 u84 84),Z1574,Z1574⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5810 u107 107) u127 127),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3716,Z7153,Z3716,Z3716⟩⟩,⟨⟨Z773,(R Z4820 u76 76),Z773,Z773⟩,⟨(R (R Z1844 u4 4) u52 52),(R Z5397 u90 90),(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,⟨(R u117 Z2863 117),(R Z6726 u4 4),(R u117 Z2863 117),(R u117 Z2863 117)⟩,⟨Z3883,(R Z7568 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4267 u90 90) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u86 Z1119 86),(R Z4967 u100 100),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u106 Z2164 106),(R Z5551 u107 107),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z3233 u64 64),(R (R Z6839 u4 4) u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4486 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1375,(R Z5091 u84 84),Z1375,Z1375⟩,⟨Z2423,(R (R Z5674 u100 100) u107 107),Z2423,Z2423⟩,⟨Z3524,(R Z6930 u52 52),Z3524,Z3524⟩⟩,⟨⟨Z663,(R (R Z4735 u76 76) u90 90),Z663,Z663⟩,⟨(R u1 Z1666 1),(R Z5322 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2612 u118 118) u122 122),Z5855,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3758,Z7273,Z3758,Z3758⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4842 u76 76) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1924,Z5426,Z1924,Z1924⟩,⟨(R u57 Z2939 57),(R (R Z6746 u4 4) u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z3980 u76 76) u84 84),(R Z7690 u28 28),(R (R Z3980 u76 76) u84 84),(R (R Z3980 u76 76) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3999 u76 76) u96 96),Z7723,(R u1 Z7 1)⟩,⟨(R u1 Z828 1),(R Z4851 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1936,(R Z5435 u96 96),Z1936,Z1936⟩,⟨(R u57 Z2945 57),(R Z6753 u4 4),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4279 u90 90) u107 107),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R u86 Z1128 86) u118 118),Z4974,(R (R u86 Z1128 86) u118 118),(R (R u86 Z1128 86) u118 118)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R Z5558 u107 107) u127 127),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3317,(R (R Z6845 u4 4) u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z428 65),(R Z4495 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1386,(R (R Z5102 u84 84) u96 96),Z1386,Z1386⟩,⟨(R Z2449 u107 107),(R Z5681 u100 100),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3568,(R Z6944 u52 52),Z3568,Z3568⟩⟩,⟨⟨(R Z677 u30 30),(R Z4743 u76 76),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u65 Z1692 65),(R Z5329 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2634 u52 52),(R Z5959 u4 4),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3763,Z7287,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4051 u84 84),(R (R Z7752 u28 28) u52 52),(R u65 Z27 65)⟩,⟨Z884,(R Z4883 u76 76),Z884,Z884⟩,⟨(R (R Z1976 u110 110) u118 118),Z5457,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u57 Z3020 57),(R Z6775 u4 4),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4334 u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1167 71),(R Z4996 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2250,(R (R (R Z5589 u96 96) u100 100) u107 107),Z2250,Z2250⟩,⟨Z3384,(R Z6864 u4 4),Z3384,Z3384⟩⟩,⟨⟨Z503,Z4547,Z503,Z503⟩,⟨(R Z1471 u30 30),(R (R (R Z5126 u84 84) u96 96) u127 127),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2479 u64 64),(R Z5719 u107 107),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3614,Z7016,Z3614,Z3614⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4763 u76 76) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u106 Z1746 106),(R (R (R Z5351 u90 90) u96 96) u127 127),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2662,Z6155,Z2662,Z2662⟩,⟨Z3830,Z7383,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4097,(R Z7810 u52 52),(R u65 Z64 65)⟩,⟨(R Z966 u84 84),(R Z4914 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2021 71),Z5494,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6795 u4 4),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),Z4403,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1235,Z5030,Z1235,Z1235⟩,⟨Z2319,(R (R Z5620 u96 96) u107 107),Z2319,Z2319⟩,⟨Z3443,Z6885,Z3443,Z3443⟩⟩,⟨⟨(R (R Z570 u4 4) u28 28),Z4624,(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,⟨Z1555,(R (R Z5157 u84 84) u107 107),Z1555,Z1555⟩,⟨Z2507,(R Z5752 u127 127),Z2507,Z2507⟩,⟨Z3665,(R Z7072 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4800 u76 76) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1814 u100 100),(R (R Z5382 u90 90) u107 107),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6673,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,⟨Z3868,Z7479,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4171 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u117 Z1062 117),(R (R Z4951 u90 90) u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2080 u120 120),(R (R Z5523 u100 100) u107 107),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z6816 u4 4) u52 52),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4462 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1341,(R (R Z5077 u84 84) u90 90),Z1341,Z1341⟩,⟨Z2401,(R (R Z5646 u96 96) u127 127),Z2401,Z2401⟩,⟨Z3501,Z6908,Z3501,Z3501⟩⟩,⟨⟨Z646,Z4675,Z646,Z646⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5185 u84 84),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R Z2584 u52 52),(R Z5822 u127 127),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3733,Z7176,Z3733,Z3733⟩⟩,⟨⟨Z780,(R (R Z4827 u76 76) u96 96),Z780,Z780⟩,⟨(R Z1894 u53 53),(R Z5406 u90 90),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u56 Z2888 56),(R Z6733 u4 4),(R u56 Z2888 56),(R u56 Z2888 56)⟩,⟨Z3899,(R Z7591 u28 28),Z3899,Z3899⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4014 u76 76) u107 107),(R Z7736 u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),(R (R Z4858 u76 76) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1947,(R Z5441 u96 96),Z1947,Z1947⟩,⟨(R u121 Z2955 121),(R Z6757 u4 4),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4288 u90 90),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u7 Z1137 7),(R Z4980 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2194,(R Z5565 u127 127),Z2194,Z2194⟩,⟨Z3327,(R Z6849 u4 4),Z3327,Z3327⟩⟩,⟨⟨Z440,(R Z4508 u100 100),Z440,Z440⟩,⟨Z1391,(R Z5107 u84 84),Z1391,Z1391⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z5687 u100 100),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3574,Z6973,Z3574,Z3574⟩⟩,⟨⟨Z681,(R Z4749 u76 76),Z681,Z681⟩,⟨(R u65 Z1700 65),(R Z5334 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2642,(R Z5975 u4 4),Z2642,Z2642⟩,⟨Z3778,Z7298,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4063,(R Z7763 u28 28),(R u65 Z31 65)⟩,⟨(R u86 Z909 86),(R Z4889 u76 76),(R u86 Z909 86),(R u86 Z909 86)⟩,⟨(R u7 Z1990 7),(R Z5463 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3030 57),(R Z6782 u4 4),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4351,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),Z5004,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2260,(R (R Z5593 u96 96) u100 100),Z2260,Z2260⟩,⟨Z3390,(R Z6869 u4 4),Z3390,Z3390⟩⟩,⟨⟨Z518,(R Z4591 u107 107),Z518,Z518⟩,⟨Z1481,(R (R Z5131 u84 84) u100 100),Z1481,Z1481⟩,⟨Z2487,Z5725,Z2487,Z2487⟩,⟨Z3618,Z7024,Z3618,Z3618⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4785 u76 76) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u106 Z1758 106),(R (R Z5356 u90 90) u100 100),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2694,Z6273,Z2694,Z2694⟩,⟨Z3835,Z7440,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4115,(R Z7832 u52 52),(R u65 Z68 65)⟩,⟨Z971,(R (R Z4920 u84 84) u127 127),Z971,Z971⟩,⟨(R u56 Z2036 56),(R Z5502 u127 127),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3104,(R Z6801 u4 4),Z3104,Z3104⟩⟩,⟨⟨(R u7 Z338 7),(R Z4419 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1248 57),Z5036,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2336,(R Z5626 u96 96),Z2336,Z2336⟩,⟨Z3454,Z6889,Z3454,Z3454⟩⟩,⟨⟨Z609,Z4643,Z609,Z609⟩,⟨Z1560,(R (R Z5163 u84 84) u107 107),Z1560,Z1560⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5796 u107 107),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3674,(R Z7097 u28 28),Z3674,Z3674⟩⟩,⟨⟨Z758,(R (R Z4812 u76 76) u127 127),Z758,Z758⟩,⟨Z1819,(R (R Z5388 u90 90) u107 107),Z1819,Z1819⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6713 u4 4),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3876,(R Z7484 u52 52),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R Z4187 u84 84) u127 127),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u86 Z1105 86),Z4955,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u57 Z2095 57),(R Z5527 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 Z3182 62),(R Z6830 u4 4),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4467 u96 96) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1363 u28 28),(R (R Z5082 u84 84) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2407,(R Z5656 u100 100),Z2407,Z2407⟩,⟨Z3509,Z6916,Z3509,Z3509⟩⟩,⟨⟨Z651,(R Z4691 u127 127),Z651,Z651⟩,⟨Z1614,(R (R Z5314 u90 90) u96 96),Z1614,Z1614⟩,⟨Z2590,Z5830,Z2590,Z2590⟩,⟨Z3739,Z7193,Z3739,Z3739⟩⟩,⟨⟨Z799,(R (R Z4832 u76 76) u96 96),Z799,Z799⟩,⟨Z1902,(R Z5418 u96 96),Z1902,Z1902⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R Z6738 u4 4) u28 28),(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩,⟨Z3955,(R (R Z7595 u28 28) u52 52),Z3955,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4026 u76 76),(R Z7741 u28 28),(R u65 Z19 65)⟩,⟨(R u65 Z854 65),(R (R Z4871 u76 76) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1951,(R Z5446 u100 100),Z1951,Z1951⟩,⟨(R u121 Z2962 121),(R Z6761 u4 4),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4307 u90 90),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u7 Z1145 7),(R Z4985 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2207,(R Z5571 u127 127),Z2207,Z2207⟩,⟨Z3339,(R (R Z6854 u4 4) u52 52),Z3339,Z3339⟩⟩,⟨⟨(R Z462 u42 42),(R Z4519 u107 107),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R Z5114 u84 84) u127 127),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2459,(R Z5693 u100 100),Z2459,Z2459⟩,⟨Z3591,Z6979,Z3591,Z3591⟩⟩,⟨⟨Z690,(R (R Z4754 u76 76) u84 84),Z690,Z690⟩,⟨Z1706,(R (R (R Z5340 u90 90) u96 96) u100 100),Z1706,Z1706⟩,⟨Z2646,(R Z6013 u4 4),Z2646,Z2646⟩,⟨Z3786,(R Z7322 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z35,(R Z4075 u100 100),Z7771,Z35⟩,⟨Z938,(R (R Z4903 u76 76) u127 127),Z938,Z938⟩,⟨(R u7 Z1997 7),(R Z5479 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3034 57),(R Z6786 u4 4),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4374 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u56 Z1189 56),Z5010,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u106 Z2280 106),(R Z5600 u96 96),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3424,(R Z6875 u4 4),Z3424,Z3424⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4603 u107 107),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R Z1496 u125 125),(R (R (R Z5137 u84 84) u100 100) u127 127),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2497,(R Z5731 u127 127),Z2497,Z2497⟩,⟨Z3647,Z7028,Z3647,Z3647⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1770,(R (R (R Z5362 u90 90) u100 100) u127 127),Z1770,Z1770⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z6553 u28 28),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3858,(R Z7449 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z88,(R Z4135 u84 84),(R Z7846 u52 52),Z88⟩,⟨(R (R (R Z996 u4 4) u28 28) u52 52),(R (R Z4940 u90 90) u100 100),(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z996 u4 4) u28 28) u52 52)⟩,⟨(R u56 Z2044 56),(R (R Z5512 u96 96) u107 107),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3115,(R Z6807 u4 4),Z3115,Z3115⟩⟩,⟨⟨(R Z360 u4 4),(R (R Z4434 u96 96) u107 107),(R Z360 u4 4),(R Z360 u4 4)⟩,⟨(R u121 Z1277 121),Z5045,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5632 u96 96),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3469,Z6894,Z3469,Z3469⟩⟩,⟨⟨Z628,(R Z4648 u127 127),Z628,Z628⟩,⟨Z1568,(R Z5170 u84 84),Z1568,Z1568⟩,⟨(R u121 Z2547 121),(R Z5805 u107 107),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3690,(R Z7133 u28 28),Z3690,Z3690⟩⟩,⟨⟨Z770,(R (R Z4817 u76 76) u107 107),Z770,Z770⟩,⟨(R Z1839 u52 52),(R Z5392 u90 90),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u56 Z2830 56),(R Z6718 u4 4),(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3880,(R Z7526 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4263 u90 90) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u86 Z1113 86),Z4964,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5536,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R Z6835 u4 4),(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4480 u100 100) u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1372,(R Z5088 u84 84),Z1372,Z1372⟩,⟨Z2417,(R (R Z5662 u100 100) u127 127),Z2417,Z2417⟩,⟨Z3519,Z6926,Z3519,Z3519⟩⟩,⟨⟨Z656,(R Z4731 u127 127),Z656,Z656⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5319 u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z5842 u127 127),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3754,(R Z7252 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R (R Z4838 u76 76) u100 100),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u117 Z1911 117),Z5423,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2936 57),(R Z6743 u4 4),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨(R Z3975 u76 76),Z7627,(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4043 u76 76),(R Z7747 u28 28),(R u65 Z23 65)⟩,⟨Z866,(R Z4877 u76 76),Z866,Z866⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5452 u100 100),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6769 u4 4) u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z295,Z4315,Z295,Z295⟩,⟨(R u71 Z1158 71),(R Z4991 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2242,Z5579,Z2242,Z2242⟩,⟨Z3375,(R Z6858 u4 4),Z3375,Z3375⟩⟩,⟨⟨Z493,Z4532,Z493,Z493⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R Z5119 u84 84) u96 96),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96)⟩,⟨Z2472,(R (R Z5701 u100 100) u127 127),Z2472,Z2472⟩,⟨Z3596,Z7002,Z3596,Z3596⟩⟩,⟨⟨(R Z702 u110 110),(R (R (R Z4759 u76 76) u84 84) u107 107),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1724,(R (R Z5345 u90 90) u96 96),Z1724,Z1724⟩,⟨Z2655,Z6089,Z2655,Z2655⟩,⟨Z3826,(R Z7357 u28 28),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4091,(R Z7792 u52 52),(R u1 Z43 1)⟩,⟨Z956,(R (R Z4909 u84 84) u100 100),Z956,Z956⟩,⟨(R u71 Z2013 71),Z5483,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z6790 u4 4),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4387 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u56 Z1201 56),(R Z5024 u107 107),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2302,(R (R Z5607 u96 96) u127 127),Z2302,Z2302⟩,⟨Z3433,(R Z6880 u4 4),Z3433,Z3433⟩⟩,⟨⟨Z550,(R (R Z4618 u107 107) u127 127),Z550,Z550⟩,⟨(R u126 Z1536 126),(R Z5142 u84 84),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2501 u110 110),Z5738,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3656,Z7048,Z3656,Z3656⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4794 u76 76) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1788,(R Z5367 u90 90),Z1788,Z1788⟩,⟨(R u117 Z2758 117),Z6615,(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3862,Z7457,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4154 u84 84) u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z4945 u90 90),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2071,(R Z5516 u96 96),Z2071,Z2071⟩,⟨(R Z3119 u122 122),(R Z6811 u4 4),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4440 u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5073 u84 84) u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u62 Z2358 62),(R Z5638 u96 96),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3475,Z6898,Z3475,Z3475⟩⟩,⟨⟨Z635,Z4667,Z635,Z635⟩,⟨Z1579,(R Z5176 u84 84),Z1579,Z1579⟩,⟨Z2560,(R (R Z5816 u107 107) u127 127),Z2560,Z2560⟩,⟨Z3718,Z7163,Z3718,Z3718⟩⟩,⟨⟨Z774,(R Z4821 u76 76),Z774,Z774⟩,⟨Z1871,(R Z5398 u90 90),Z1871,Z1871⟩,⟨(R u117 Z2864 117),(R Z6727 u4 4),(R u117 Z2864 117),(R u117 Z2864 117)⟩,⟨Z3884,(R Z7578 u28 28),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4268 u90 90) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R u86 Z1124 86) u118 118),Z4968,(R (R u86 Z1124 86) u118 118),(R (R u86 Z1124 86) u118 118)⟩,⟨(R u106 Z2166 106),(R Z5552 u107 107),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z3234 u64 64),(R (R Z6840 u4 4) u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4488 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1376,(R Z5094 u84 84),Z1376,Z1376⟩,⟨Z2425,(R (R Z5675 u100 100) u107 107),Z2425,Z2425⟩,⟨Z3545,Z6931,Z3545,Z3545⟩⟩,⟨⟨Z665,(R Z4737 u76 76),Z665,Z665⟩,⟨(R u1 Z1672 1),(R Z5325 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,(R Z5856 u127 127),Z2613,Z2613⟩,⟨Z3759,Z7274,Z3759,Z3759⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4843 u76 76) u100 100),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1925,Z5429,Z1925,Z1925⟩,⟨(R u57 Z2940 57),(R Z6748 u4 4),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R Z3985 u76 76) u90 90),(R Z7693 u28 28),(R (R Z3985 u76 76) u90 90),(R (R Z3985 u76 76) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4002 u76 76) u100 100),Z7727,(R u1 Z11 1)⟩,⟨(R u65 Z840 65),(R Z4852 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1937,(R Z5436 u96 96),Z1937,Z1937⟩,⟨(R u57 Z2946 57),(R (R Z6754 u4 4) u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z269,(R Z4283 u90 90),Z269,Z269⟩,⟨Z1129,Z4977,Z1129,Z1129⟩,⟨(R (R u106 Z2186 106) u122 122),Z5559,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3319,(R (R (R Z6846 u4 4) u28 28) u52 52),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z430 65),(R Z4496 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1388,(R (R Z5103 u84 84) u100 100),Z1388,Z1388⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z5682 u100 100),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3569,(R Z6961 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R Z678 u30 30),(R Z4744 u76 76),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u65 Z1694 65),(R (R Z5331 u90 90) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2635 u52 52),(R Z5961 u4 4),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3764,Z7294,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4057 u90 90),(R Z7759 u28 28),(R u65 Z28 65)⟩,⟨(R Z885 u22 22),(R Z4884 u76 76),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u7 Z1981 7),Z5458,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3021 57),(R (R Z6777 u4 4) u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4339,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),(R Z4997 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2251,(R (R Z5590 u96 96) u100 100),Z2251,Z2251⟩,⟨Z3385,(R Z6865 u4 4),Z3385,Z3385⟩⟩,⟨⟨Z512,Z4548,Z512,Z512⟩,⟨(R Z1472 u30 30),(R (R Z5127 u84 84) u100 100),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2480 u64 64),(R Z5720 u107 107),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3615,Z7017,Z3615,Z3615⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4766 u76 76) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u106 Z1755 106),(R (R Z5352 u90 90) u100 100),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2663,Z6209,Z2663,Z2663⟩,⟨Z3831,Z7389,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4099,(R Z7815 u52 52),(R u65 Z65 65)⟩,⟨(R Z967 u84 84),(R Z4915 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2022 71),Z5497,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z6796 u4 4) u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z334,Z4415,Z334,Z334⟩,⟨(R u57 Z1239 57),Z5031,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2320,(R (R Z5623 u96 96) u107 107),Z2320,Z2320⟩,⟨Z3446,Z6886,Z3446,Z3446⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),Z4627,(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨Z1556,(R (R Z5158 u84 84) u107 107),Z1556,Z1556⟩,⟨(R u57 Z2509 57),(R Z5790 u107 107),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3670,Z7078,Z3670,Z3670⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4801 u76 76) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5383 u90 90) u107 107),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6675,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨Z3873,Z7480,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4182 u84 84),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u117 Z1064 117),Z4952,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5524 u100 100),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6819 u4 4) u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4463 u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1355,(R (R (R Z5079 u84 84) u90 90) u107 107),Z1355,Z1355⟩,⟨Z2402,(R (R Z5652 u96 96) u127 127),Z2402,Z2402⟩,⟨Z3503,Z6911,Z3503,Z3503⟩⟩,⟨⟨Z647,Z4686,Z647,Z647⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R Z5186 u84 84) u127 127),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2585,Z5823,Z2585,Z2585⟩,⟨Z3735,Z7179,Z3735,Z3735⟩⟩,⟨⟨Z782,(R (R (R Z4829 u76 76) u96 96) u107 107),Z782,Z782⟩,⟨(R Z1897 u53 53),(R (R Z5407 u90 90) u127 127),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u56 Z2894 56),(R Z6734 u4 4),(R u56 Z2894 56),(R u56 Z2894 56)⟩,⟨Z3919,(R Z7592 u28 28),Z3919,Z3919⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4020 u76 76),(R Z7737 u28 28),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R (R Z4868 u76 76) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1948,(R (R Z5442 u96 96) u127 127),Z1948,Z1948⟩,⟨(R u121 Z2956 121),(R Z6758 u4 4),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4291 u90 90),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u7 Z1139 7),(R (R Z4982 u96 96) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2196,Z5566,Z2196,Z2196⟩,⟨Z3333,(R Z6851 u4 4),Z3333,Z3333⟩⟩,⟨⟨Z443,(R (R Z4510 u100 100) u127 127),Z443,Z443⟩,⟨Z1392,(R Z5108 u84 84),Z1392,Z1392⟩,⟨Z2454,(R Z5688 u100 100),Z2454,Z2454⟩,⟨Z3575,Z6975,Z3575,Z3575⟩⟩,⟨⟨Z683,(R (R Z4750 u76 76) u127 127),Z683,Z683⟩,⟨(R u65 Z1701 65),(R Z5335 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2643,(R Z6001 u4 4),Z2643,Z2643⟩,⟨Z3780,Z7302,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4064,(R (R Z7764 u28 28) u52 52),(R u65 Z32 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4892 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),(R Z5473 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3031 57),(R (R Z6783 u4 4) u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4363,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),Z5005,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2261,(R (R Z5596 u96 96) u100 100),Z2261,Z2261⟩,⟨Z3395,(R Z6870 u4 4),Z3395,Z3395⟩⟩,⟨⟨Z519,(R Z4594 u107 107),Z519,Z519⟩,⟨Z1485,(R (R Z5132 u84 84) u100 100),Z1485,Z1485⟩,⟨Z2488,Z5726,Z2488,Z2488⟩,⟨Z3619,(R Z7025 u52 52),Z3619,Z3619⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4786 u76 76) u90 90) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1761 u100 100),(R (R Z5357 u90 90) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2713 u100 100) u120 120),Z6325,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3837,(R Z7442 u52 52),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4118 u127 127),(R Z7840 u52 52),(R u65 Z69 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4937 u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u56 Z2038 56),(R Z5508 u127 127),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3105,(R Z6802 u4 4),Z3105,Z3105⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4422 u96 96) u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1253 57),Z5037,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2339,(R Z5627 u96 96),Z2339,Z2339⟩,⟨Z3455,Z6890,Z3455,Z3455⟩⟩,⟨⟨Z620,Z4644,Z620,Z620⟩,⟨Z1562,(R (R (R Z5164 u84 84) u107 107) u127 127),Z1562,Z1562⟩,⟨(R u121 Z2541 121),(R Z5800 u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3675,Z7102,Z3675,Z3675⟩⟩,⟨⟨Z762,(R (R Z4813 u76 76) u96 96),Z762,Z762⟩,⟨Z1820,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1820,Z1820⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6714 u4 4),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3877,(R Z7486 u52 52),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R (R Z4188 u84 84) u127 127),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u86 Z1107 86),Z4958,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u57 Z2097 57),(R Z5530 u100 100),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u62 Z3191 62),(R Z6831 u4 4),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4477 u100 100) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1364 u28 28),(R (R Z5083 u84 84) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2409,(R Z5657 u100 100),Z2409,Z2409⟩,⟨Z3510,Z6920,Z3510,Z3510⟩⟩,⟨⟨Z652,Z4703,Z652,Z652⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5315 u90 90) u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2596,(R Z5831 u127 127),Z2596,Z2596⟩,⟨Z3741,(R Z7217 u28 28),Z3741,Z3741⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R Z4833 u76 76) u96 96),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u117 Z1903 117),(R Z5419 u100 100),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),(R Z6740 u4 4),(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩,⟨Z3967,(R Z7596 u28 28),Z3967,Z3967⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4030 u76 76),(R Z7743 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z856 65),(R (R Z4874 u76 76) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1954,(R Z5447 u100 100),Z1954,Z1954⟩,⟨(R u121 Z2963 121),(R (R Z6762 u4 4) u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z291,(R Z4308 u90 90),Z291,Z291⟩,⟨(R u7 Z1146 7),(R Z4986 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2209,Z5572,Z2209,Z2209⟩,⟨Z3341,(R Z6855 u4 4),Z3341,Z3341⟩⟩,⟨⟨(R u106 Z473 106),Z4523,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z5115 u84 84) u96 96) u100 100),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2461,(R Z5696 u100 100),Z2461,Z2461⟩,⟨Z3593,Z6981,Z3593,Z3593⟩⟩,⟨⟨Z692,(R (R (R Z4755 u76 76) u84 84) u96 96),Z692,Z692⟩,⟨Z1712,(R (R Z5341 u90 90) u96 96),Z1712,Z1712⟩,⟨Z2647,(R Z6015 u4 4),Z2647,Z2647⟩,⟨Z3787,Z7334,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4079,Z7787,(R u1 Z40 1)⟩,⟨Z940,(R (R Z4905 u84 84) u90 90),Z940,Z940⟩,⟨(R u71 Z2007 71),(R (R Z5480 u107 107) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3046 121),(R Z6787 u4 4),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4375 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u56 Z1191 56),(R Z5021 u107 107),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R Z5601 u96 96),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3425,(R (R Z6876 u4 4) u52 52),Z3425,Z3425⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4604 u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1497 u125 125),(R (R Z5139 u84 84) u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2498,Z5732,Z2498,Z2498⟩,⟨Z3651,(R Z7029 u52 52),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4791 u76 76) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1771,(R (R Z5364 u90 90) u107 107),Z1771,Z1771⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z6555 u28 28),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3859,(R Z7450 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4142 u84 84) u100 100),(R Z7849 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,(R Z4941 u90 90),Z1023,Z1023⟩,⟨(R u56 Z2047 56),(R Z5513 u96 96),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3116,(R (R Z6808 u4 4) u28 28),Z3116,Z3116⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4435 u96 96) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1279 121),(R Z5046 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5633 u96 96),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3470,Z6895,Z3470,Z3470⟩⟩,⟨⟨Z629,Z4651,Z629,Z629⟩,⟨Z1569,(R (R Z5171 u84 84) u127 127),Z1569,Z1569⟩,⟨(R u121 Z2548 121),(R (R Z5806 u107 107) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3691,(R (R Z7135 u28 28) u52 52),Z3691,Z3691⟩⟩,⟨⟨Z771,(R Z4818 u76 76),Z771,Z771⟩,⟨(R (R Z1841 u4 4) u52 52),(R Z5395 u90 90),(R (R Z1841 u4 4) u52 52),(R (R Z1841 u4 4) u52 52)⟩,⟨(R u56 Z2833 56),(R Z6723 u4 4),(R u56 Z2833 56),(R u56 Z2833 56)⟩,⟨Z3881,(R Z7527 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4265 u90 90) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u86 Z1114 86),(R Z4965 u127 127),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u121 Z2126 121),Z5537,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3231,(R (R Z6837 u4 4) u52 52),Z3231,Z3231⟩⟩,⟨⟨(R u1 Z404 1),(R Z4483 u100 100),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1373,(R (R Z5089 u84 84) u96 96),Z1373,Z1373⟩,⟨Z2418,(R (R Z5672 u100 100) u107 107),Z2418,Z2418⟩,⟨Z3521,Z6928,Z3521,Z3521⟩⟩,⟨⟨Z657,(R Z4732 u127 127),Z657,Z657⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5320 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2610 u122 122),(R Z5846 u127 127),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3756,(R Z7253 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R (R Z4840 u76 76) u100 100) u107 107),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u117 Z1914 117),Z5424,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2937 57),(R Z6744 u4 4),(R u57 Z2937 57),(R u57 Z2937 57)⟩,⟨(R (R Z3977 u76 76) u84 84),(R Z7688 u28 28),(R (R Z3977 u76 76) u84 84),(R (R Z3977 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4044 u76 76),(R Z7749 u28 28),(R u65 Z24 65)⟩,⟨Z873,(R Z4878 u76 76),Z873,Z873⟩,⟨(R Z1972 u110 110),(R (R Z5453 u100 100) u127 127),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6771 u4 4),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4319 u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1161 71),(R (R Z4993 u100 100) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2247,(R Z5580 u127 127),Z2247,Z2247⟩,⟨Z3376,(R Z6859 u4 4),Z3376,Z3376⟩⟩,⟨⟨Z497,Z4535,Z497,Z497⟩,⟨Z1447,(R (R Z5120 u84 84) u96 96),Z1447,Z1447⟩,⟨(R Z2475 u64 64),(R (R Z5707 u100 100) u127 127),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3610,Z7003,Z3610,Z3610⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4760 u76 76) u84 84),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1731,(R (R Z5346 u90 90) u96 96),Z1731,Z1731⟩,⟨Z2659,Z6145,Z2659,Z2659⟩,⟨Z3827,Z7365,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4092,(R Z7794 u52 52),(R u1 Z44 1)⟩,⟨Z958,(R Z4910 u84 84),Z958,Z958⟩,⟨(R u71 Z2016 71),Z5486,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3071,(R (R Z6791 u4 4) u52 52),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z330 71),Z4391,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u56 Z1202 56),(R Z5027 u107 107),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2310,(R (R Z5617 u96 96) u107 107),Z2310,Z2310⟩,⟨Z3434,(R (R Z6881 u4 4) u52 52),Z3434,Z3434⟩⟩,⟨⟨Z553,(R (R Z4619 u107 107) u127 127),Z553,Z553⟩,⟨(R u126 (R u86 Z1546 86) 126),(R Z5143 u84 84),(R u126 (R u86 Z1546 86) 126),(R u126 (R u86 Z1546 86) 126)⟩,⟨(R Z2502 u110 110),Z5741,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3658,(R Z7058 u28 28),Z3658,Z3658⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4797 u76 76) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1790,(R Z5368 u90 90),Z1790,Z1790⟩,⟨(R u117 Z2761 117),Z6633,(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3863,Z7458,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4159 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u86 Z1054 86),(R Z4946 u90 90),(R u86 Z1054 86),(R u86 Z1054 86)⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z5519 u96 96),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R Z3120 u122 122),(R Z6813 u4 4),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4443 u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5074 u84 84) u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u62 Z2362 62),(R Z5641 u96 96),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3489,(R Z6899 u52 52),Z3489,Z3489⟩⟩,⟨⟨Z638,(R Z4670 u127 127),Z638,Z638⟩,⟨Z1590,(R (R Z5177 u84 84) u127 127),Z1590,Z1590⟩,⟨Z2566,Z5817,Z2566,Z2566⟩,⟨Z3719,(R Z7165 u52 52),Z3719,Z3719⟩⟩,⟨⟨Z775,(R Z4824 u76 76),Z775,Z775⟩,⟨Z1873,(R Z5401 u90 90),Z1873,Z1873⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z6729 u4 4) u52 52),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z3885,(R Z7588 u28 28),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4271 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R u86 Z1125 86) u118 118),Z4971,(R (R u86 Z1125 86) u118 118),(R (R u86 Z1125 86) u118 118)⟩,⟨(R u106 Z2171 106),(R Z5553 u107 107),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3235 u64 64),(R (R Z6841 u4 4) u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4491 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1377,(R Z5096 u84 84),Z1377,Z1377⟩,⟨Z2429,(R (R Z5678 u100 100) u107 107),Z2429,Z2429⟩,⟨Z3563,Z6934,Z3563,Z3563⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4738 u76 76) u96 96),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u1 Z1674 1),(R (R Z5326 u90 90) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2629,(R Z5862 u127 127),Z2629,Z2629⟩,⟨Z3760,(R Z7276 u52 52),Z3760,Z3760⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4844 u76 76) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1928,(R Z5430 u127 127),Z1928,Z1928⟩,⟨(R u57 Z2941 57),(R Z6749 u4 4),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z3987 u76 76) u90 90),(R (R Z7695 u28 28) u52 52),(R (R Z3987 u76 76) u90 90),(R (R Z3987 u76 76) u90 90)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36088 ok36088)
