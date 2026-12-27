import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s21492 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 134702523662358) (lf 286725) (lf 286725)) (node (lf 7010591510958326464662) (lf 7305703369191469744150) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 69825364451407) (lf 3252619)) (node (node (lf 10403111059) (lf 1103490771766001706) (lf 10403111059) (lf 10403111059)) (node (lf 869299194305118384) (lf 999900283486847014) (lf 869299194305118384) (lf 869299194305118384)) (lf 8523735087) (lf 102266124582956)) (node (node (lf 103914654638221) (lf 1130534363252768862) (lf 103914654638221) (lf 103914654638221)) (node (lf 110514274869385) (lf 7674737351848366751806) (lf 110514274869385) (lf 110514274869385)) (lf 2089211) (lf 8486457131592242069548)) (node (node (lf 1417261) (lf 8781316788803793485836) (lf 1417261) (lf 1417261)) (lf 121510599237829) (lf 3326247) (lf 125358956118106))) (node (node (node (lf 73733) (lf 1130494776270176282) (lf 73733) (lf 73733)) (node (lf 34638576050203) (lf 8781541974282720559126) (lf 34638576050203) (lf 34638576050203)) (lf 6778806341) (lf 3359103)) (node (node (lf 116558702747780) (lf 138000521297968) (lf 116558702747780) (lf 116558702747780)) (node (lf 15235342531) (lf 972870984980430890) (lf 15235342531) (lf 15235342531)) (lf 1666396739890462770) (lf 139650191573046)) (node (node (lf 1564823) (lf 7969669054559328321544) (lf 1564823) (lf 1564823)) (node (lf 6107521091) (lf 8191264204709729747014) (lf 6107521091) (lf 6107521091)) (lf 69826975096895) (lf 8043645207327418089526)) (node (node (lf 3288719399) (lf 972878683977744396) (lf 3288719399) (lf 3288719399)) (lf 1777753) (lf 3391803) (lf 1103473177297993736))) (node (node (node (lf 13422895236) (lf 138001058627616) (lf 13422895236) (lf 13422895236)) (node (lf 1564735) (lf 882790196339834906) (lf 1564735) (lf 1564735)) (lf 127008828350631) (lf 8486276978811053899804)) (node (node (lf 1269787) (lf 1103503967247908926) (lf 1269787) (lf 1269787)) (node (lf 1026937276696404162) (lf 882809992917844030) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 9224480056518695862450) (lf 136352864600136)) (node (node (lf 15235080355) (lf 936849886690279432) (lf 15235080355) (lf 15235080355)) (lf 6376005711) (lf 3293443) (lf 8486367067296275890234)) (node (node (lf 12886352044) (lf 828750302298767380) (lf 12886352044) (lf 12886352044)) (lf 136354006204616) (lf 3539277) (lf 1103463281961631756))) (node (node (node (lf 3288473613) (lf 1130496976098770982) (lf 3288473613) (lf 3288473613)) (node (lf 12819325111) (lf 7674737335355692335136) (lf 12819325111) (lf 12819325111)) (lf 1621361843598311496) (lf 109961632350236)) (node (node (lf 981886983818403986) (lf 138001997692998) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 57729259987013) (lf 108864000032838) (lf 57729259987013) (lf 57729259987013)) (lf 16712130791) (lf 7084369473998944649260)) (node (node (lf 127005875298467) (lf 999873891047030792) (lf 127005875298467) (lf 127005875298467)) (lf 745555) (lf 3260687) (lf 139650862661696)) (node (node (lf 34638307581975) (lf 1071957876316946452) (lf 34638307581975) (lf 34638307581975)) (lf 9224362949183415074970) (lf 3318163) (lf 1130488178797658132)))) (node (node (node (node (lf 548899) (lf 1103489670912180246) (lf 548899) (lf 548899)) (node (lf 9076653869361651826838) (lf 882806692101259286) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 17047478490) (lf 3449251)) (node (node (lf 14161240211) (lf 1130522265135022122) (lf 14161240211) (lf 14161240211)) (node (lf 869298094524989600) (lf 7674737338654227218470) (lf 869298094524989600) (lf 869298094524989600)) (lf 16040960209) (lf 1409068)) (node (node (lf 8117288054694580748428) (lf 6493884492663606050824) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 119311039013061) (lf 7969930293024530235454) (lf 119311039013061) (lf 119311039013061)) (lf 2056429) (lf 125355869110316)) (node (node (lf 3288702989) (lf 7453160222693544607756) (lf 3288702989) (lf 3288702989)) (lf 9003002018649834406084) (lf 3178801) (lf 126459138850916))) (node (node (node (lf 10000343173) (lf 1130507970409906202) (lf 10000343173) (lf 10000343173)) (node (lf 105015911276699) (lf 909809595080851478) (lf 105015911276699) (lf 105015911276699)) (lf 134156258156770) (lf 94568469331996)) (node (node (lf 12215050386) (lf 138002669437008) (lf 12215050386) (lf 12215050386)) (node (lf 1613893) (lf 936849889374634032) (lf 1613893) (lf 1613893)) (lf 2007251) (lf 125356808634426)) (node (node (lf 1318945) (lf 693629116385280008) (lf 1318945) (lf 1318945)) (node (lf 14631395522) (lf 936857581124190278) (lf 14631395522) (lf 14631395522)) (lf 1720444884563509310) (lf 9371810780636921724982)) (node (node (lf 4228243499) (lf 7969885229540465754124) (lf 4228243499) (lf 4228243499)) (lf 8120901705) (lf 3309887) (lf 138001058430984))) (node (node (node (lf 3020136461) (lf 1130511269347491872) (lf 3020136461) (lf 3020136461)) (node (lf 69823216705591) (lf 828753601639006240) (lf 69823216705591) (lf 69823216705591)) (lf 135805189808295) (lf 7084369465202851627036)) (node (node (lf 1270064574820999186) (lf 1103490773510832196) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 1026937276696404100) (lf 972881985465417790) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 2023543) (lf 126458065109076)) (node (node (lf 368675) (lf 7305793433487435923464) (lf 368675) (lf 368675)) (lf 7449731147) (lf 3383707) (lf 119859250413626)) (node (node (lf 3959873587) (lf 720657311219318804) (lf 3959873587) (lf 3959873587)) (lf 51133398212635) (lf 3375445) (lf 1130491476795719692))) (node (node (node (lf 5435957257) (lf 1103486373450989606) (lf 5435957257) (lf 5435957257)) (node (lf 1144019871287689398) (lf 7969903254934091546656) (lf 1144019871287689398) (lf 1144019871287689398)) (lf 7449698347) (lf 119857237147676)) (node (node (lf 15944730714125) (lf 1130522267282505802) (lf 15944730714125) (lf 15944730714125)) (node (lf 48933166964745) (lf 999910180299456586) (lf 48933166964745) (lf 48933166964745)) (lf 16577781943) (lf 8412535047308448284716)) (node (node (lf 15436529831) (lf 6124985642184786214924) (lf 15436529831) (lf 15436529831)) (lf 14698569923) (lf 3162395) (lf 8412670170690432434248)) (node (node (lf 11437512784544503578662) (lf 7674755343157132083220) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 761947) (lf 3309929) (lf 138001058529300)))) (node (node (node (node (lf 1597573) (lf 1103496267982045206) (lf 1597573) (lf 1597573)) (node (lf 136352328261814) (lf 101165136936982) (lf 136352328261814) (lf 136352328261814)) (lf 811075) (lf 3219847)) (node (node (lf 5704491029) (lf 1130507971886301232) (lf 5704491029) (lf 5704491029)) (node (lf 5570650179) (lf 972868785957175334) (lf 5570650179) (lf 5570650179)) (lf 15973843152) (lf 139649520484396)) (node (node (lf 8117414157133615890572) (lf 7305577260705321746440) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 972891882211819716) (lf 7674755369545411149892) (lf 972891882211819716) (lf 972891882211819716)) (lf 2007261) (lf 9150611975841031946284)) (node (node (lf 130304007577741) (lf 7305631306099873546252) (lf 130304007577741) (lf 130304007577741)) (lf 9003002018649834291348) (lf 3309873) (lf 139653412798566))) (node (node (node (lf 13221666949) (lf 1130517866014703642) (lf 13221666949) (lf 13221666949)) (node (lf 9224218816401005428890) (lf 8781587010278994346006) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1892455) (lf 116558702215196)) (node (node (lf 2214780937) (lf 138004682702958) (lf 2214780937) (lf 2214780937)) (node (lf 97926681115941660810297348) (lf 7674737344151785357360) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 2023635) (lf 119859653066816)) (node (node (lf 12953329821) (lf 7674566185375712411656) (lf 12953329821) (lf 12953329821)) (node (lf 5033730061) (lf 7969930299621600002122) (lf 5033730061) (lf 5033730061)) (lf 1148555360443678910) (lf 8486484158687564480566)) (node (node (lf 7449600047) (lf 8781623033578455236620) (lf 7449600047) (lf 7449600047)) (lf 8120901717) (lf 3522881) (lf 1130512367248523272))) (node (node (node (lf 11543879812) (lf 1130517866417356832) (lf 11543879812) (lf 11543879812)) (node (lf 11732696719620923899950) (lf 936849888300892192) (lf 11732696719620923899950) (lf 11732696719620923899950)) (lf 1108012517094375590) (lf 9150404801462079504412)) (node (node (lf 12550643867) (lf 1130525565414785092) (lf 12550643867) (lf 12550643867)) (node (lf 127007083520195) (lf 909834889216999492) (lf 127007083520195) (lf 127007083520195)) (lf 8121147447) (lf 139652607492186)) (node (node (lf 827397) (lf 882780300735184904) (lf 827397) (lf 827397)) (lf 1712209) (lf 3293449) (lf 139650460008506)) (node (node (lf 12550824099) (lf 7969786154746709934100) (lf 12550824099) (lf 12550824099)) (lf 50033349713947) (lf 3539285) (lf 1130507969470382092))) (node (node (node (lf 1543675923) (lf 1130517866820010022) (lf 1543675923) (lf 1543675923)) (node (lf 175926223028272) (lf 828755801064947750) (lf 175926223028272) (lf 175926223028272)) (lf 199018181902378) (lf 126454307012636)) (node (node (lf 88521223397525) (lf 1130534361910591562) (lf 88521223397525) (lf 88521223397525)) (node (lf 57730333745221) (lf 114361558171728) (lf 57730333745221) (lf 57730333745221)) (lf 206716307161192) (lf 7822284272944942678060)) (node (node (lf 3959808043) (lf 7010429357724455305228) (lf 3959808043) (lf 3959808043)) (lf 48933972369429) (lf 3490077) (lf 119860995244116)) (node (node (lf 105015777091751) (lf 7674566193072293806102) (lf 105015777091751) (lf 105015777091751)) (lf 761885) (lf 3285391) (lf 1130525562193559572)))) (node (node (node (node (lf 106663500726404) (lf 1130525562327777302) (lf 106663500726404) (lf 106663500726404)) (node (lf 16644571321) (lf 7453376400973216923670) (lf 16644571321) (lf 16644571321)) (lf 15504007363) (lf 3441021)) (node (node (lf 117108525670533) (lf 1130514568956166192) (lf 117108525670533) (lf 117108525670533)) (node (lf 14161584323) (lf 972878685991010346) (lf 14161584323) (lf 14161584323)) (lf 974931) (lf 119858981978166)) (node (node (lf 1826977) (lf 5903633718300100444168) (lf 1826977) (lf 1826977)) (node (lf 972891882211803272) (lf 972885278631592004) (lf 972891882211803272) (lf 972891882211803272)) (lf 1810621) (lf 8043618185729653817398)) (node (node (lf 8707709976289488486540) (lf 7969786150348663422988) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 6376022087) (lf 3522869) (lf 1103464381204840456))) (node (node (node (lf 4899086345) (lf 1130494776672829472) (lf 4899086345) (lf 4899086345)) (node (lf 12685107357) (lf 7969714100451206758426) (lf 12685107357) (lf 12685107357)) (lf 61029808136231) (lf 7822194192156302082076)) (node (node (lf 5972959253) (lf 1103492972131467326) (lf 5972959253) (lf 5972959253)) (node (lf 125908377215173) (lf 7969903263730184568880) (lf 125908377215173) (lf 125908377215173)) (lf 2056371) (lf 139650862661696)) (node (node (lf 352291) (lf 6494019600652427411464) (lf 352291) (lf 352291)) (node (lf 1495245659191197708) (lf 8191327257303536304202) (lf 1495245659191197708) (lf 1495245659191197708)) (lf 3195139) (lf 9150620988537844842550)) (node (node (lf 11215908654132681342992) (lf 7969669061156398088212) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 14564360392) (lf 3293511) (lf 1130522262853320712))) (node (node (node (lf 647215) (lf 1130525562998865952) (lf 647215) (lf 647215)) (node (lf 140200686117051) (lf 7305793446681575456800) (lf 140200686117051) (lf 140200686117051)) (lf 57731273498697) (lf 7822284264148849655836)) (node (node (lf 120409073885339) (lf 1103496271203270726) (lf 120409073885339) (lf 120409073885339)) (node (lf 15436677319) (lf 107764488405060) (lf 15436677319) (lf 15436677319)) (lf 974951) (lf 2080894)) (node (node (lf 1324114368627269666) (lf 7674755336560062316552) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 696403) (lf 3293453) (lf 119859653066816)) (node (node (lf 1499191) (lf 936849887495585812) (lf 1499191) (lf 1499191)) (lf 121510733373595) (lf 3391835) (lf 1130525561656688652))) (node (node (node (lf 10134659219) (lf 1130500274902138922) (lf 10134659219) (lf 10134659219)) (node (lf 106115691389089) (lf 891813892429758502) (lf 106115691389089) (lf 106115691389089)) (lf 1957999) (lf 9150611967044938924060)) (node (node (lf 103914386186389) (lf 1103503968992739416) (lf 103914386186389) (lf 103914386186389)) (node (lf 57729796874249) (lf 1071978769453793374) (lf 57729796874249) (lf 57729796874249)) (lf 136905708437720) (lf 9371810775139363586092)) (node (node (lf 11544125602) (lf 7674512144379207122956) (lf 11544125602) (lf 11544125602)) (lf 12544200348022960848916) (lf 3178789) (lf 136353669906516)) (node (node (lf 105015642841255) (lf 7674593214670058078230) (lf 105015642841255) (lf 105015642841255)) (lf 121510666338460) (lf 3359091) (lf 1130494776001740822))))) (node (node (node (node (node (lf 548869) (lf 138001058545686) (lf 548869) (lf 548869)) (node (lf 9076653869361651925158) (lf 7453277321781414592534) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8523604047) (lf 3375481)) (node (node (lf 12013723795) (lf 1130512369530224682) (lf 12013723795) (lf 12013723795)) (node (lf 869299194305118368) (lf 101166210678822) (lf 869299194305118368) (lf 869299194305118368)) (lf 13503584176538181550126) (lf 105564659515436)) (node (node (lf 121506840682637) (lf 138004682096744) (lf 121506840682637) (lf 121506840682637)) (node (lf 119311039013063) (lf 8781541996272953114686) (lf 119311039013063) (lf 119311039013063)) (lf 2056411) (lf 9150539918246993887276)) (node (node (lf 3288703019) (lf 6272568601973985820684) (lf 3288703019) (lf 3288703019)) (lf 121510599237781) (lf 3195179) (lf 136354072559706))) (node (node (node (lf 4630585349) (lf 1130496975293464602) (lf 4630585349) (lf 4630585349)) (node (lf 1414164371814629418) (lf 7674755344256643710998) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 7047258181) (lf 3383707)) (node (node (lf 1237015) (lf 1130534360165761072) (lf 1237015) (lf 1237015)) (node (lf 14161633475) (lf 855785096081817648) (lf 14161633475) (lf 14161633475)) (lf 2023669) (lf 105565599039546)) (node (node (lf 1826967) (lf 675614717875765256) (lf 1826967) (lf 1826967)) (node (lf 1663170) (lf 8781560015069509140550) (lf 1663170) (lf 1663170)) (lf 69826438225983) (lf 105565330604086)) (node (node (lf 4228259887) (lf 999900281742016524) (lf 4228259887) (lf 4228259887)) (lf 5973385289) (lf 3211583) (lf 1130494775062216712))) (node (node (node (lf 1638537) (lf 1103486373048336416) (lf 1638537) (lf 1638537)) (node (lf 35738356244535) (lf 7453376403172240179226) (lf 35738356244535) (lf 35738356244535)) (lf 135805726941383) (lf 9150359765465805717532)) (node (node (lf 32437539397651) (lf 1130525565012131902) (lf 32437539397651) (lf 32437539397651)) (node (lf 954873085387358340) (lf 891817192172601406) (lf 954873085387358340) (lf 954873085387358340)) (lf 2040053) (lf 139651399532616)) (node (node (lf 12013887651) (lf 972878683709308936) (lf 12013887651) (lf 12013887651)) (lf 7449747535) (lf 3318163) (lf 9150449853951027707962)) (node (node (lf 1466419) (lf 7305631310497920057364) (lf 1466419) (lf 1466419)) (lf 1794139) (lf 3178833) (lf 1130484879725854732))) (node (node (node (lf 5435957261) (lf 1130500274633703462) (lf 5435957261) (lf 5435957261)) (node (lf 140200551866551) (lf 891800694129475616) (lf 140200551866551) (lf 140200551866551)) (lf 1621361843598295112) (lf 116558702215196)) (node (node (lf 1286173) (lf 1130534361642156102) (lf 1286173) (lf 1286173)) (node (lf 40136939708425) (lf 1071965575314260038) (lf 40136939708425) (lf 40136939708425)) (lf 16712130743) (lf 7822239236948668891180)) (node (node (lf 12215181474) (lf 5534689831825006821388) (lf 12215181474) (lf 12215181474)) (lf 14698586323) (lf 3293455) (lf 9371981922920320254016)) (node (node (lf 65425170161703) (lf 7453376399873705295892) (lf 65425170161703) (lf 65425170161703)) (lf 9224371956382669815962) (lf 3514795) (lf 1130491477332590612)))) (node (node (node (node (lf 1161964990027153412) (lf 1130511268676403222) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 9076653868811560468630) (lf 936849887629803542) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6913040483) (lf 3506553)) (node (node (lf 7748434236364146507923) (lf 1130525563669954602) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1597507) (lf 7674755353052736733222) (lf 1597507) (lf 1597507)) (lf 16040960177) (lf 125355869110316)) (node (node (lf 8117414157133615939732) (lf 5534689829625983565832) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 114912455598217) (lf 972881980096708670) (lf 114912455598217) (lf 114912455598217)) (lf 2056413) (lf 136350985551916)) (node (node (lf 103915728511147) (lf 7969669056758351577100) (lf 103915728511147) (lf 103915728511147)) (lf 9003002018649834406036) (lf 3211569) (lf 136354743648356))) (node (node (node (lf 13221568645) (lf 1130511268944838682) (lf 13221568645) (lf 13221568645)) (node (lf 9224227824150620029098) (lf 8781559988681230073878) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 134155788370116) (lf 100066027552796)) (node (node (lf 2214780949) (lf 134704671424600) (lf 2214780949) (lf 2214780949)) (node (lf 5704851525) (lf 972878686393663536) (lf 5704851525) (lf 5704851525)) (lf 2007219) (lf 126456320278586)) (node (node (lf 4362346525) (lf 828750301493461000) (lf 4362346525) (lf 4362346525)) (node (lf 5436432453) (lf 8781587036667273412678) (lf 5436432453) (lf 5436432453)) (lf 1720444884026638398) (lf 8412670160794827784246)) (node (node (lf 7449468971) (lf 8781541968785162420236) (lf 7449468971) (lf 7449468971)) (lf 729161) (lf 3350935) (lf 1103486371437723656))) (node (node (node (lf 9887652997286160605188) (lf 1130512368859136032) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 69823216705583) (lf 882806692772347936) (lf 69823216705583) (lf 69823216705583)) (lf 1108016365720846534) (lf 8043600157037493141532)) (node (node (lf 1270064576834273307) (lf 1130514570298343492) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1630279) (lf 999903583229689918) (lf 1630279) (lf 1630279)) (lf 8523817079) (lf 136353669906516)) (node (node (lf 827427) (lf 7453367386077380771848) (lf 827427) (lf 827427)) (lf 6375989319) (lf 3178761) (lf 8486484160886587736122)) (node (node (lf 12550856883) (lf 828753600833699860) (lf 12550856883) (lf 12550856883)) (lf 52232909905995) (lf 3391829) (lf 1130494775330652172))) (node (node (node (lf 3288604689) (lf 1130507971215212582) (lf 3288604689) (lf 3288604689)) (node (lf 1581121) (lf 7969930276531855818784) (lf 1581121) (lf 1581121)) (lf 6644391979) (lf 8486484144393913319452)) (node (node (lf 18143888187405) (lf 1130525565817438282) (lf 18143888187405) (lf 18143888187405)) (node (lf 57729259986953) (lf 111063023288394) (lf 57729259986953) (lf 57729259986953)) (lf 1144050661371723958) (lf 7084387488397454164012)) (node (node (lf 126456052375714) (lf 6272559594774731063308) (lf 126456052375714) (lf 126456052375714)) (lf 14698569875) (lf 3195163) (lf 119860189937736)) (node (node (lf 11437512784544503578646) (lf 7969903248337021779988) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 6241869853) (lf 3342697) (lf 1130507970007253012)))) (node (node (node (node (lf 1335443) (lf 1130517865746268182) (lf 1335443) (lf 1335443)) (node (lf 136352328261814) (lf 7453367393773962166294) (lf 136352328261814) (lf 136352328261814)) (lf 15504023779) (lf 3375485)) (node (node (lf 696341) (lf 1103490772168654896) (lf 696341) (lf 696341)) (node (lf 6644392003) (lf 7969786166841337839658) (lf 6644392003) (lf 6644392003)) (lf 15973843120) (lf 102266795671606)) (node (node (lf 1319067) (lf 7674512142180183867400) (lf 1319067) (lf 1319067)) (node (lf 936859236700815496) (lf 909834883848290372) (lf 936859236700815496) (lf 936859236700815496)) (lf 2007229) (lf 9371972904725949218860)) (node (node (lf 846773498580123788) (lf 7969714092754625363980) (lf 846773498580123788) (lf 846773498580123788)) (lf 6376071239) (lf 3375413) (lf 139654620758136))) (node (node (node (lf 882786900221427845) (lf 1130525562596212762) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 9224227823600260169882) (lf 972859989864153110) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 61029942616135) (lf 1277980)) (node (node (lf 5972959255) (lf 1130511271360757822) (lf 5972959255) (lf 5972959255)) (node (lf 117111478853827) (lf 7969885249331675054128) (lf 117111478853827) (lf 117111478853827)) (lf 2023603) (lf 1572928)) (node (node (lf 12886220956) (lf 7969714090555602108424) (lf 12886220956) (lf 12886220956)) (node (lf 6241738765) (lf 8191291228506517274698) (lf 6241738765) (lf 6241738765)) (lf 1148555360443547838) (lf 9371927874227233570870)) (node (node (lf 1450033) (lf 5903633724897170210836) (lf 1450033) (lf 1450033)) (lf 8120901705) (lf 3547567) (lf 1130514566271811592))) (node (node (node (lf 11544002701) (lf 1103500666699710496) (lf 11544002701) (lf 11544002701)) (node (lf 11732696719070832541742) (lf 972878685319921696) (lf 11732696719070832541742) (lf 11732696719070832541742)) (lf 1108016365720617126) (lf 9371765730346996776988)) (node (node (lf 14698127515) (lf 134703328591940) (lf 14698127515) (lf 14698127515)) (node (lf 13423403202) (lf 936856486981271620) (lf 13423403202) (lf 13423403202)) (lf 8523800679) (lf 1867876)) (node (node (lf 1315106069726642180) (lf 7674737322161552801800) (lf 1315106069726642180) (lf 1315106069726642180)) (lf 1513254010252492816) (lf 3178765) (lf 9371981919621785370682)) (node (node (lf 12550824083) (lf 855785094202769428) (lf 12550824083) (lf 12550824083)) (lf 12765570287955625001034) (lf 3359063) (lf 1103490769752735756))) (node (node (node (lf 1812111379) (lf 1130525563401519142) (lf 1812111379) (lf 1812111379)) (node (lf 175926223028256) (lf 828759099599880230) (lf 175926223028256) (lf 175926223028256)) (lf 1941733) (lf 136349911810076)) (node (node (lf 88521223397517) (lf 1103500669920936016) (lf 88521223397517) (lf 88521223397517)) (node (lf 48933166948361) (lf 999917876880851032) (lf 48933166948361) (lf 48933166948361)) (lf 206716307161176) (lf 8043645201829859950636)) (node (node (lf 10994520702001000833058) (lf 7231790286609372577804) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 12544200349672429731908) (lf 3522845) (lf 9371927890719907987540)) (node (node (lf 105015777091735) (lf 7969714098252183502870) (lf 105015777091735) (lf 105015777091735)) (lf 14832853205) (lf 3309935) (lf 1130534358286712852)))) (node (node (node (node (lf 1089541) (lf 137998776467478) (lf 1089541) (lf 1089541)) (node (lf 1531963) (lf 7674737329858134196246) (lf 1531963) (lf 1531963)) (lf 15504007331) (lf 3473789)) (node (node (lf 85771907383428) (lf 1103500667773452336) (lf 85771907383428) (lf 85771907383428)) (node (lf 15235326147) (lf 999900283755282474) (lf 15235326147) (lf 15235326147)) (lf 974899) (lf 1490998)) (node (node (lf 1269911) (lf 828744803935240200) (lf 1269911) (lf 1269911)) (node (lf 1663051) (lf 999906876395864132) (lf 1663051) (lf 1663051)) (lf 1126034063100707004) (lf 8486340043499488362550)) (node (node (lf 1062952877763674252) (lf 855785093665898508) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 6375923735) (lf 3359031) (lf 1130485978969063432))) (node (node (node (lf 1188989885118226436) (lf 1130496975696117792) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 12953559213) (lf 828753601236353050) (lf 12953559213) (lf 12953559213)) (lf 108203214782563847118798886) (lf 8043555121041219354652)) (node (node (lf 5972860937) (lf 1130514569895690302) (lf 5972860937) (lf 5972860937)) (node (lf 117111478853765) (lf 7969930285327948841008) (lf 117111478853765) (lf 117111478853765)) (lf 1859795) (lf 116561655005256)) (node (node (lf 2886000675) (lf 855785093397463048) (lf 2886000675) (lf 2886000675)) (node (lf 1495245658788495372) (lf 8781623067663315697738) (lf 1495245658788495372) (lf 1495245658788495372)) (lf 3227907) (lf 9371981917422762115126)) (node (node (lf 1369129474381430800) (lf 675621314945531924) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 16644776148) (lf 3440973) (lf 1130525561388253192))) (node (node (node (lf 148439304618000) (lf 134700912672800) (lf 148439304618000) (lf 148439304618000)) (node (lf 12953575607) (lf 7674728328156437577760) (lf 12953575607) (lf 12953575607)) (lf 66527500755017) (lf 8043645193033766928412)) (node (node (lf 12550627475) (lf 1130517868967493702) (lf 12550627475) (lf 12550627475)) (node (lf 15436669122) (lf 909835988728627270) (lf 15436669122) (lf 15436669122)) (lf 7986798647) (lf 126459138850916)) (node (node (lf 1324114369164140578) (lf 909801898499457032) (lf 1324114369164140578) (lf 1324114369164140578)) (lf 6107603027) (lf 3162383) (lf 9371927879724791709760)) (node (node (lf 34638307680295) (lf 972878684514615316) (lf 34638307680295) (lf 34638307680295)) (lf 9224371956933029675210) (lf 3473755) (lf 1130534357749841932))) (node (node (node (lf 10403094675) (lf 138001058709546) (lf 10403094675) (lf 10403094675)) (node (lf 106115691323553) (lf 909828290939273254) (lf 106115691323553) (lf 106115691323553)) (lf 8523735143) (lf 9371972895929856196636)) (node (node (lf 88521223348365) (lf 134704670769240) (lf 88521223348365) (lf 88521223348365)) (node (lf 57730333745161) (lf 130854232637544) (lf 57730333745161) (lf 57730333745161)) (lf 136905708437688) (lf 8043735273822407524396)) (node (node (lf 12483657899) (lf 7969660049559096819724) (lf 12483657899) (lf 12483657899)) (lf 12544200349672429617172) (lf 3162407) (lf 8486529211176512684116)) (node (node (lf 105015642841239) (lf 7969741119849947774998) (lf 105015642841239) (lf 105015642841239)) (lf 1826911) (lf 3391859) (lf 1130496975025029142))))) (node (node (node (node (node (lf 286739) (lf 1103486372377247766) (lf 286739) (lf 286739)) (node (lf 9076653869361651925142) (lf 7674638250666331865110) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1576329145188302926) (lf 3408249)) (node (node (lf 14161207443) (lf 1130514568553513002) (lf 14161207443) (lf 14161207443)) (node (lf 869299194305052832) (lf 1071957877524906022) (lf 869299194305052832) (lf 869299194305052832)) (lf 17114718439) (lf 116559775957036)) (node (node (lf 121506572181645) (lf 5460866824533992112136) (lf 121506572181645) (lf 121506572181645)) (node (lf 114912455614601) (lf 7674755366246876266558) (lf 114912455614601) (lf 114912455614601)) (lf 2056379) (lf 9371900847131911159852)) (node (node (lf 26941055131661) (lf 6493929530858903093260) (lf 26941055131661) (lf 26941055131661)) (lf 119311307415701) (lf 3244331) (lf 139652607492186))) (node (node (node (lf 106501) (lf 1130500273828397082) (lf 106501) (lf 106501)) (node (lf 1414164371814629402) (lf 7969903249436533407766) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1603338648727339076) (lf 3408255)) (node (node (lf 450583) (lf 138001461477438) (lf 450583) (lf 450583)) (node (lf 15235375299) (lf 891813893100847152) (lf 15235375299) (lf 15235375299)) (lf 2056437) (lf 119859250413626)) (node (node (lf 1827007) (lf 7231817306008113594376) (lf 1827007) (lf 1827007)) (node (lf 1786059) (lf 7969930297422576746566) (lf 1786059) (lf 1786059)) (lf 1720444884563640414) (lf 8486367065097252634678)) (node (node (lf 7449485359) (lf 7305766414088694906892) (lf 7449485359) (lf 7449485359)) (lf 8120901717) (lf 3244351) (lf 1130496974085505032))) (node (node (node (lf 1155085) (lf 1130507970812559392) (lf 1155085) (lf 1155085)) (node (lf 69823350956091) (lf 936833391868379162) (lf 69823350956091) (lf 69823350956091)) (lf 135805726941351) (lf 9371720694350722990108)) (node (node (lf 50031738724379) (lf 138001460822078) (lf 50031738724379) (lf 50031738724379)) (node (lf 1026930679425286276) (lf 909831590682116158) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 2007269) (lf 1736788)) (node (node (lf 15235113123) (lf 999900281473581064) (lf 15235113123) (lf 15235113123)) (lf 5302214727) (lf 3449251) (lf 9371810782835944980538)) (node (node (lf 450611) (lf 7674566191972782178324) (lf 450611) (lf 450611)) (lf 52233044189259) (lf 3244369) (lf 1130485979237498892))) (node (node (node (lf 2214731785) (lf 134702523793446) (lf 2214731785) (lf 2214731785)) (node (lf 17114325179) (lf 8781541979780278698016) (lf 17114325179) (lf 17114325179)) (lf 7449894987) (lf 8412670146501176623132)) (node (node (lf 18143888236565) (lf 1103496271471706186) (lf 18143888236565) (lf 18143888236565)) (node (lf 57729796874311) (lf 936859785516154954) (lf 57729796874311) (lf 57729796874311)) (lf 17114783975) (lf 8043600165833586163756)) (node (node (lf 15436406946) (lf 5682263784414951669772) (lf 15436406946) (lf 15436406946)) (lf 14295916739) (lf 3326223) (lf 9372062987713613070400)) (node (node (lf 65425170161687) (lf 7674737328758622568468) (lf 65425170161687) (lf 65425170161687)) (lf 1810525) (lf 3391845) (lf 1130494775867523092)))) (node (node (node (node (lf 1204357) (lf 1130512368188047382) (lf 1204357) (lf 1204357)) (node (lf 136902151184567) (lf 972878684648833046) (lf 136902151184567) (lf 136902151184567)) (lf 827491) (lf 3539321)) (node (node (lf 1220629) (lf 138000118644778) (lf 1220629) (lf 1220629)) (node (lf 4765294659) (lf 7969930279830390702118) (lf 4765294659) (lf 4765294659)) (lf 16040730801) (lf 126455380754476)) (node (node (lf 8117414157133615939724) (lf 5903624711100845686792) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 119310502109321) (lf 7674737355146901635140) (lf 119310502109321) (lf 119310502109321)) (lf 2056381) (lf 139649520484396)) (node (node (lf 97318390292621) (lf 7305604284502109274124) (lf 97318390292621) (lf 97318390292621)) (lf 9002984002601856041108) (lf 3244337) (lf 139653278580836))) (node (node (node (lf 10000375941) (lf 1130512368456482842) (lf 10000375941) (lf 10000375941)) (node (lf 9224227824150620029082) (lf 7969930271034297679894) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1099008066820260036) (lf 105563585773596)) (node (node (lf 1543675913) (lf 138003206307928) (lf 1543675913) (lf 1543675913)) (node (lf 6778593349) (lf 7674728336952530599984) (lf 6778593349) (lf 6778593349)) (lf 2056439) (lf 139650460008506)) (node (node (lf 4362346513) (lf 7231844327605877866504) (lf 4362346513) (lf 4362346513)) (node (lf 6241787979) (lf 999907975907491910) (lf 6241787979) (lf 6241787979)) (lf 140204310388959) (lf 9150539923744552026166)) (node (node (lf 4228243495) (lf 7969903243938975268876) (lf 4228243495) (lf 4228243495)) (lf 991321) (lf 3408193) (lf 1130507969201946632))) (node (node (node (lf 94568470126724) (lf 1103492970118201376) (lf 94568470126724) (lf 94568470126724)) (node (lf 11732417495893935570990) (lf 891813892027105312) (lf 11732417495893935570990) (lf 11732417495893935570990)) (lf 1108016365720846502) (lf 8412535038512355262492)) (node (node (lf 1270064576834265106) (lf 1103500669115629636) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 6912811079) (lf 104465953521726) (lf 6912811079) (lf 6912811079)) (lf 8121147495) (lf 1785946)) (node (node (lf 368645) (lf 7674728314962298044424) (lf 368645) (lf 368645)) (lf 7449731143) (lf 3211529) (lf 9371927876426256826426)) (node (node (lf 12282388643) (lf 6494019607249497178132) (lf 12282388643) (lf 12282388643)) (lf 52232909905947) (lf 3424597) (lf 1130496974353940492))) (node (node (node (lf 5436088337) (lf 1130512369261789222) (lf 5436088337) (lf 5436088337)) (node (lf 35738356162593) (lf 936836690403262496) (lf 35738356162593) (lf 35738356162593)) (lf 199018987405386) (lf 9371927859933582409756)) (node (node (lf 10478164982626875818004) (lf 138002266128458) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 57729796874309) (lf 1071967774337515594) (lf 57729796874309) (lf 57729796874309)) (lf 2039929) (lf 8043618180232095678508)) (node (node (lf 1400875) (lf 6493920523659648335884) (lf 1400875) (lf 1400875)) (lf 981901281160872082) (lf 3277083) (lf 9371927884122838220872)) (node (node (lf 101717107957927) (lf 8781623037976501747732) (lf 101717107957927) (lf 101717107957927)) (lf 761941) (lf 3441003) (lf 1130512368053829652)))) (node (node (node (node (lf 1597587) (lf 1103500666028621846) (lf 1597587) (lf 1597587)) (node (lf 16644513974) (lf 7674728322658879438870) (lf 16644513974) (lf 16644513974)) (lf 15369789635) (lf 3391869)) (node (node (lf 5704491029) (lf 1130512369932877872) (lf 5704491029) (lf 5704491029)) (node (lf 13356277955) (lf 855785095679164458) (lf 13356277955) (lf 13356277955)) (lf 15973613744) (lf 105565330604086)) (node (node (lf 1319063) (lf 7969660047360073564168) (lf 1319063) (lf 1319063)) (node (lf 972888033719779464) (lf 8191291225207982391364) (lf 972888033719779464) (lf 972888033719779464)) (lf 1941725) (lf 9150620983040286703660)) (node (node (lf 1062952877965025450) (lf 828753600296828940) (lf 1062952877965025450) (lf 1062952877965025450)) (lf 6376071191) (lf 3391797) (lf 1130480481410842632))) (node (node (node (lf 1122313) (lf 1130534358689366042) (lf 1122313) (lf 1122313)) (node (lf 12953559227) (lf 8781623039076013375510) (lf 12953559227) (lf 12953559227)) (lf 61029942616103) (lf 125354795368476)) (node (node (lf 5972877321) (lf 1103490773108179006) (lf 5972877321) (lf 5972877321)) (node (lf 125907571876035) (lf 8781541988576371720240) (lf 125907571876035) (lf 125907571876035)) (lf 2056419) (lf 125357211287616)) (node (node (lf 1335331) (lf 720650714149552136) (lf 1335331) (lf 1335331)) (node (lf 5436383245) (lf 936859780147445834) (lf 5436383245) (lf 5436383245)) (lf 1148555359906676926) (lf 125356540198966)) (node (node (lf 11215908654132681342992) (lf 828744804740546580) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 136903762026697) (lf 3195205) (lf 1130517864806744072))) (node (node (node (lf 94568470126724) (lf 1130522264463933472) (lf 94568470126724) (lf 94568470126724)) (node (lf 106115691405495) (lf 999900283084193824) (lf 106115691405495) (lf 106115691405495)) (lf 9076870067985174806694) (lf 8043618171436002656284)) (node (node (lf 102814874558611) (lf 1103492972668338246) (lf 102814874558611) (lf 102814874558611)) (node (lf 126457260597442) (lf 972885284000301124) (lf 126457260597442) (lf 126457260597442)) (lf 1040503) (lf 1884262)) (node (node (lf 1368103) (lf 8191246156226359771144) (lf 1368103) (lf 1368103)) (lf 1712328) (lf 3195149) (lf 9372062984415078187066)) (node (node (lf 837769598262853778) (lf 882806691967041556) (lf 837769598262853778) (lf 837769598262853778)) (lf 12765570287955625000986) (lf 3408215) (lf 1130512367516958732))) (node (node (node (lf 1812127763) (lf 137999850209318) (lf 1812127763) (lf 1812127763)) (node (lf 175926222913568) (lf 855785095410728998) (lf 175926222913568) (lf 175926222913568)) (lf 1941677) (lf 139648446742556)) (node (node (lf 103914654638235) (lf 1130525566220091472) (lf 103914654638235) (lf 103914654638235)) (node (lf 57729259970569) (lf 118759604682840) (lf 57729259970569) (lf 57729259970569)) (lf 206716307046488) (lf 8486367059599694495788)) (node (node (lf 102815948431523) (lf 7305577262904345001996) (lf 102815948431523) (lf 102815948431523)) (lf 12544200349672429731860) (lf 3178785) (lf 125358553464916)) (node (node (lf 101717107859607) (lf 720658410730946582) (lf 101717107859607) (lf 101717107859607)) (lf 14832853149) (lf 3342703) (lf 1130488178931875862)))) (node (node (node (node (lf 872488965) (lf 1130534358420930582) (lf 872488965) (lf 872488965)) (node (lf 34638576115755) (lf 7969885235038023893014) (lf 34638576115755) (lf 34638576115755)) (lf 1035953273856082082) (lf 3506557)) (node (node (lf 116558702747794) (lf 1103503966308384816) (lf 116558702747794) (lf 116558702747794)) (node (lf 13624729795) (lf 7453376411968333201450) (lf 13624729795) (lf 13624729795)) (lf 811091) (lf 126456051843126)) (node (node (lf 1564827) (lf 7305586267904576503816) (lf 1564827) (lf 1564827)) (node (lf 745547) (lf 7674755370644922777670) (lf 745547) (lf 745547)) (lf 2089087) (lf 9150422830154240180278)) (node (node (lf 1062952877965025420) (lf 891813890684928012) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 12618104422856315781142) (lf 3408183) (lf 1130488177992351752))) (node (node (node (lf 1122436) (lf 1103478676466827296) (lf 1122436) (lf 1122436)) (node (lf 12953559197) (lf 972878684917268506) (lf 12953559197) (lf 12953559197)) (lf 131407143526599) (lf 94568469331996)) (node (node (lf 5972959241) (lf 1130517868430622782) (lf 5972959241) (lf 5972959241)) (node (lf 125907571875973) (lf 972874283515314224) (lf 125907571875973) (lf 125907571875973)) (lf 1859763) (lf 1638472)) (node (node (lf 11476983971) (lf 882806691161735176) (lf 11476983971) (lf 11476983971)) (node (lf 5436465227) (lf 8781623070961850581072) (lf 5436465227) (lf 5436465227)) (lf 3252619) (lf 9372062982216054931510)) (node (node (lf 1369129474381414416) (lf 7305604288900155785236) (lf 1369129474381414416) (lf 1369129474381414416)) (lf 136354006204616) (lf 3457357) (lf 137997836943368))) (node (node (node (lf 1140957193) (lf 137999447556128) (lf 1140957193) (lf 1140957193)) (node (lf 140200686117047) (lf 882793494874718240) (lf 140200686117047) (lf 140200686117047)) (lf 66527500738633) (lf 8412580074508629049372)) (node (node (lf 14698373275) (lf 1103500669249847366) (lf 14698373275) (lf 14698373275)) (node (lf 1646665) (lf 936857586492899398) (lf 1646665) (lf 1646665)) (lf 974903) (lf 136354743648356)) (node (node (lf 1324114369164197927) (lf 8191291192222633558024) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 5704933443) (lf 3211535) (lf 125357211287616)) (node (node (lf 34638307680279) (lf 999900282278887444) (lf 34638307680279) (lf 34638307680279)) (lf 9224371956933029675162) (lf 3490139) (lf 1103464382010146836))) (node (node (node (lf 12013707411) (lf 1130507971483648042) (lf 12013707411) (lf 12013707411)) (node (lf 106115557171377) (lf 936849888703545382) (lf 106115557171377) (lf 106115557171377)) (lf 7449927759) (lf 9371981903129110954012)) (node (node (lf 103914654638229) (lf 134705073422430) (lf 103914654638229) (lf 103914654638229)) (node (lf 114912455614661) (lf 7674728344649111994430) (lf 114912455614661) (lf 114912455614661)) (lf 1121531563521802424) (lf 116559775957036)) (node (node (lf 102266125508770) (lf 8191020978444014092300) (lf 102266125508770) (lf 102266125508770)) (lf 121510599237843) (lf 3227943) (lf 9150611997831264501844)) (node (node (lf 100617327796375) (lf 6494019608349008805910) (lf 100617327796375) (lf 100617327796375)) (lf 6376087631) (lf 3424627) (lf 1103478675795738646))))) (node (node (node (node (node (lf 548883) (lf 1130507970141470742) (lf 548883) (lf 548883)) (node (lf 9076626847213796245654) (lf 7969786155846221561878) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 17114587355) (lf 3424633)) (node (node (lf 12013756563) (lf 1130517867088445482) (lf 12013756563) (lf 12013756563)) (node (lf 869299194036617376) (lf 7453376409769309945894) (lf 869299194036617376) (lf 869299194036617376)) (lf 17047609574) (lf 119858310889516)) (node (node (lf 6936696433977169445004) (lf 6272523563778688778248) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 119310502125705) (lf 7969903271426765963326) (lf 119310502125705) (lf 119310502125705)) (lf 3113052) (lf 119858310889516)) (node (node (lf 3020251149) (lf 7305586270103599759372) (lf 3020251149) (lf 3020251149)) (lf 121510330671253) (lf 3309867) (lf 9371981937213971415130))) (node (node (node (lf 9463472261) (lf 138001058578458) (lf 9463472261) (lf 9463472261)) (node (lf 1414162721943142426) (lf 8191264178321450680342) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1099008066820260036) (lf 3539327)) (node (node (lf 12282159251) (lf 138001998348358) (lf 12282159251) (lf 12282159251)) (node (lf 8338874188302428700867) (lf 909828291610361904) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 2007267) (lf 1523770)) (node (node (lf 999903581619568790) (lf 7674539163777948139528) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 14631395522) (lf 8191291226307494019142) (lf 14631395522) (lf 14631395522)) (lf 1720444884563640382) (lf 9150449851752004452406)) (node (node (lf 3154468903) (lf 7453376395475658784780) (lf 3154468903) (lf 3154468903)) (lf 729173) (lf 3277119) (lf 1130500272620437512))) (node (node (node (lf 1946263557) (lf 1103489671583268896) (lf 1946263557) (lf 1946263557)) (node (lf 69823350956087) (lf 972862188887408666) (lf 69823350956087) (lf 69823350956087)) (lf 131407143297191) (lf 6863008536317934354460)) (node (node (lf 1270046982634954770) (lf 1130534361105285182) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 1026937276495052932) (lf 936853188446388286) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2007253) (lf 125358553464916)) (node (node (lf 1017911383730471075) (lf 101164197412872) (lf 1017911383730471075) (lf 1017911383730471075)) (lf 6375989323) (lf 3514795) (lf 8043735281518988918842)) (node (node (lf 483379) (lf 7969714097152671875092) (lf 483379) (lf 483379)) (lf 52233044189211) (lf 3342673) (lf 1130488178260787212))) (node (node (node (lf 3288473609) (lf 138001058676774) (lf 3288473609) (lf 3288473609)) (node (lf 17114325175) (lf 7674755349754201849888) (lf 17114325175) (lf 17114325175)) (lf 7449894955) (lf 8486457122796149047324)) (node (node (lf 18143888236557) (lf 1130517869235929162) (lf 18143888236557) (lf 18143888236557)) (node (lf 44535120453641) (lf 972888582535184458) (lf 44535120453641) (lf 44535120453641)) (lf 17114783927) (lf 100067101294636)) (node (node (lf 126456052375714) (lf 5903624713299868942348) (lf 126456052375714) (lf 126456052375714)) (lf 14295916691) (lf 3490073) (lf 116561655005256)) (node (node (lf 65424633159703) (lf 7969885233938512265236) (lf 65424633159703) (lf 65424633159703)) (lf 6241869909) (lf 3408231) (lf 1130496974890811412)))) (node (node (node (node (lf 1335429) (lf 1130514567211335702) (lf 1335429) (lf 1335429)) (node (lf 12886417590) (lf 999900282413105174) (lf 12886417590) (lf 12886417590)) (lf 843875) (lf 3187075)) (node (node (lf 237589) (lf 1130534359763107882) (lf 237589) (lf 237589)) (node (lf 5033746499) (lf 936839988938145830) (lf 5033746499) (lf 5033746499)) (lf 15906513073) (lf 136350985551916)) (node (node (lf 8117414155484147122316) (lf 828743704423596040) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 119311039013001) (lf 891820485338775620) (lf 119311039013001) (lf 119311039013001)) (lf 2007277) (lf 8486529189186280128556)) (node (node (lf 103915728511117) (lf 7969687071156861091852) (lf 103915728511117) (lf 103915728511117)) (lf 9003002017000365523092) (lf 3260721) (lf 136354877866086))) (node (node (node (lf 13221601413) (lf 1130514567479771162) (lf 13221601413) (lf 13221601413)) (node (lf 9224227824150619963546) (lf 936831192845123606) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 134156258156740) (lf 109961632350236)) (node (node (lf 5972877333) (lf 138003608961118) (lf 5972877333) (lf 5972877333)) (node (lf 6778691653) (lf 7453376415266868084784) (lf 6778691653) (lf 6778691653)) (lf 2023651) (lf 116561118134336)) (node (node (lf 1297071879269613584) (lf 7305631303900850290696) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 5436432397) (lf 8781650087062056714310) (lf 5436432397) (lf 5436432397)) (lf 1148555360443678942) (lf 119858981978166)) (node (node (lf 7449468967) (lf 972854492306014220) (lf 7449468967) (lf 7449468967)) (lf 66526426865737) (lf 3440961) (lf 1130511267736879112))) (node (node (node (lf 10470137988) (lf 1130514567882424352) (lf 10470137988) (lf 10470137988)) (node (lf 11732696719620923932718) (lf 909828290536620064) (lf 11732696719620923932718) (lf 11732696719620923932718)) (lf 1071983720075411622) (lf 8486322014807327686684)) (node (node (lf 10537361555) (lf 1103503967650562116) (lf 10537361555) (lf 10537361555)) (node (lf 12027736546106405347394) (lf 1071961177267748926) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 991351) (lf 125358956118106)) (node (node (lf 827437) (lf 8191237149027105013768) (lf 827437) (lf 827437)) (lf 7449862223) (lf 3227913) (lf 125356808634426)) (node (node (lf 12282388627) (lf 7969759133148945661972) (lf 12282388627) (lf 12282388627)) (lf 52232909840411) (lf 3490133) (lf 1130500272888872972))) (node (node (node (lf 5436219409) (lf 1130514568285077542) (lf 5436219409) (lf 5436219409)) (node (lf 1441187619047604256) (lf 8781623044573571514400) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 199018987405354) (lf 125354795368476)) (node (node (lf 10478164980977407000588) (lf 1103512764146368586) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 44535120437257) (lf 972891881070067792) (lf 44535120437257) (lf 44535120437257)) (lf 1693419988264484952) (lf 9371783753541599313964)) (node (node (lf 3959791659) (lf 828743704692031500) (lf 3959791659) (lf 3959791659)) (lf 1744981) (lf 3293467) (lf 136352864600136)) (node (node (lf 101717107957911) (lf 828750302432985110) (lf 101717107957911) (lf 101717107957911)) (lf 6241820701) (lf 3457387) (lf 1130514567077117972)))) (node (node (node (node (lf 1597603) (lf 1130522263792844822) (lf 1597603) (lf 1597603)) (node (lf 136352328261814) (lf 7969876227838769135638) (lf 136352328261814) (lf 136352328261814)) (lf 15369789603) (lf 3416479)) (node (node (lf 117108525670547) (lf 1103492971191943216) (lf 117108525670547) (lf 117108525670547)) (node (lf 13624713411) (lf 891813892698193962) (lf 13624713411) (lf 13624713411)) (lf 15839396016) (lf 116560447045686)) (node (node (lf 1564833) (lf 666607518621007880) (lf 1564833) (lf 1564833)) (node (lf 972891882211819656) (lf 936856481612562500) (lf 972891882211819656) (lf 972891882211819656)) (lf 1941693) (lf 7084387493895012302902)) (node (node (lf 1062946280693907596) (lf 7969759128750899150860) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 5973270551) (lf 3424565) (lf 1130484879457419272))) (node (node (node (lf 1140924421) (lf 1103473178908606496) (lf 1140924421) (lf 1140924421)) (node (lf 12685107373) (lf 7305631313796454940698) (lf 12685107373) (lf 12685107373)) (lf 57731273252903) (lf 6862963500321660567580)) (node (node (lf 2214764553) (lf 1130512370872401982) (lf 2214764553) (lf 2214764553)) (node (lf 125908377182403) (lf 7674755358550294872112) (lf 125908377182403) (lf 125908377182403)) (lf 2056403) (lf 126456722931776)) (node (node (lf 319523) (lf 828753600028393480) (lf 319523) (lf 319523)) (node (lf 1495245659191197764) (lf 8781587038866296668234) (lf 1495245659191197764) (lf 1495245659191197764)) (lf 3187075) (lf 139650191573046)) (node (node (lf 1369121227842879504) (lf 7674521155976508391444) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 136354006204616) (lf 3227975) (lf 1103500665089097736))) (node (node (node (lf 647185) (lf 1103503965234642976) (lf 647185) (lf 647185)) (node (lf 12953575611) (lf 101165808025632) (lf 12953575611) (lf 12953575611)) (lf 66527500755045) (lf 102265050841116)) (node (node (lf 120407060603027) (lf 1130514570432561222) (lf 120407060603027) (lf 120407060603027)) (node (lf 126457260597442) (lf 999906881764573252) (lf 126457260597442) (lf 126457260597442)) (lf 8523800631) (lf 2031736)) (node (node (lf 1324087980348203042) (lf 891787499989942280) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 1728595) (lf 3244301) (lf 8412670166292385923136)) (node (node (lf 20669939732) (lf 891813891221798932) (lf 20669939732) (lf 20669939732)) (lf 12765561280206010400794) (lf 3359067) (lf 1130514566540247052))) (node (node (node (lf 3422773267) (lf 1130534359494672422) (lf 3422773267) (lf 3422773267)) (node (lf 106115691389105) (lf 882806693175001126) (lf 106115691389105) (lf 106115691389105)) (lf 15906676909) (lf 8486529180390187106332)) (node (node (lf 86322065875085) (lf 138002668781648) (lf 86322065875085) (lf 86322065875085)) (node (lf 48933703852041) (lf 1071975470918910040) (lf 48933703852041) (lf 48933703852041)) (lf 136905775325369) (lf 9150449846254446313516)) (node (node (lf 102266125508770) (lf 7453151215494289850380) (lf 102266125508770) (lf 102266125508770)) (lf 12544182333624451366932) (lf 3277089) (lf 126458065109076)) (node (node (lf 135802102669463) (lf 828753600967917590) (lf 135802102669463) (lf 135802102669463)) (lf 14832803997) (lf 3482023) (lf 1130491477466808342)))) (node (node (node (node (lf 1409359877) (lf 1130491477735243802) (lf 1409359877) (lf 1409359877)) (node (lf 34638576115739) (lf 8191246163922941165590) (lf 34638576115739) (lf 34638576115739)) (lf 1876069) (lf 3539325)) (node (node (lf 116558232961156) (lf 1130525564072607792) (lf 116558232961156) (lf 116558232961156)) (node (lf 14161600707) (lf 8781541985277836836906) (lf 14161600707) (lf 14161600707)) (lf 679987) (lf 136351656640566)) (node (node (lf 1826971) (lf 7674521149379438624776) (lf 1826971) (lf 1826971)) (node (lf 6107553867) (lf 7969903275824812474438) (lf 6107553867) (lf 6107553867)) (lf 69826975227967) (lf 9371783759039157452854)) (node (node (lf 3288719403) (lf 936849886958714892) (lf 3288719403) (lf 3288719403)) (lf 12618104419557378146326) (lf 3359035) (lf 1130491476527284232))) (node (node (node (lf 13422895236) (lf 1130500274231050272) (lf 13422895236) (lf 13422895236)) (node (lf 12684992669) (lf 7674728324857902694426) (lf 12684992669) (lf 12684992669)) (lf 131407143526567) (lf 8412490002516081475612)) (node (node (lf 1261056276323024904) (lf 1103500668712976446) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 125908377182341) (lf 8781623053369664536624) (lf 125908377182341) (lf 125908377182341)) (lf 1728691) (lf 125357748158536)) (node (node (lf 12013854883) (lf 891813890416492552) (lf 12013854883) (lf 12013854883)) (node (lf 5436465223) (lf 999913473465630800) (lf 5436465223) (lf 5436465223)) (lf 3260675) (lf 8043645209526441345082)) (node (node (lf 12953460909) (lf 7969687075554907602964) (lf 12953460909) (lf 12953460909)) (lf 16644776136) (lf 3490125) (lf 1130534357481406472))) (node (node (node (lf 2214731789) (lf 1130534359092019232) (lf 2214731789) (lf 2214731789)) (node (lf 17114341567) (lf 7453376406470775062560) (lf 17114341567) (lf 17114341567)) (lf 1621353597059760200) (lf 8043681221830785957916)) (node (node (lf 120409073868947) (lf 1130525565549002822) (lf 120409073868947) (lf 120409073868947)) (node (lf 44535120453701) (lf 972886383511928902) (lf 44535120453701) (lf 44535120453701)) (lf 17114800375) (lf 139653278580836)) (node (node (lf 10847144912193109418018) (lf 936823496263729160) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 5704933395) (lf 3244303) (lf 126456722931776)) (node (node (lf 30239992635415) (lf 101165002719252) (lf 30239992635415) (lf 30239992635415)) (lf 9224371956933029609626) (lf 3277151) (lf 1130485979774369812))) (node (node (node (lf 14161191059) (lf 1130511270018580522) (lf 14161191059) (lf 14161191059)) (node (lf 106115288670369) (lf 972878685722574886) (lf 106115288670369) (lf 106115288670369)) (lf 8523735119) (lf 100067101294636)) (node (node (lf 121506840682645) (lf 138003608305758) (lf 121506840682645) (lf 121506840682645)) (node (lf 119310502125765) (lf 7453376422963449479230) (lf 119310502125765) (lf 119310502125765)) (lf 136905573990584) (lf 8412670155297269645356)) (node (node (lf 12483649698) (lf 666609717644263436) (lf 12483649698) (lf 12483649698)) (lf 119311307530389) (lf 3309863) (lf 9371972926716181774420)) (node (node (lf 105015642742935) (lf 7969759134248457289750) (lf 105015642742935) (lf 105015642742935)) (lf 8523604059) (lf 3506547) (lf 1130500273559961622))))))
set_option maxRecDepth 524288 in
private def p21492 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e40544c1b8a02141413b82689833132c2784c1782260a122ecc6170bb1305623c84928c0f18243034c099052046c40345cb8c2e172a5e4c1c703ad2dce19488ba96c705fc43e47e78a0a2edc0ab8bed10451f9645d8349118d03de281850500f603dc07047e1904611a4417462796c61e722cfc0b10f4914ae1a5834718110246048811d0a061a1c2828681022e1434285810b0c5203143f0804d0a55024628186870a0a1a0408b850d0a1604740488029005a14ac08680c50c5114ae08b879d103e02c409087f4812306cc04887e5022e00f45f0808d0a061a1c28286810a021a4423c8241038e075c2cc85930b66188c313859f0446067c5d984010a551f863f387e10f8603943e347e181d6039c3f047e78fc6207c07487c8896f01ac3e44091982a304408b81b30a1a142c25284b7007a009c014802b17920474086838f00d62f045b986290d0a02443f34c1582422f04608811717c22dcc3d2883b182702c43fd4b7383421404243843116e62faa608c1b31809302e0c481830f9914f6281888516f2220a29bc1a500b6157c29e857d0ab614dc2c48c0a97a314140bd817f030204d45e84c0b8a0a14046058bb6979314342858027005204745e487c9021a1f8c40f80e9031218a2607c6010a9d303628187b316f21ec23f2c1210b221fe43f2811710711f9605880ab0f462f543f24c0b83b209a413581ba981321bc5bc886c980f10d421c88e097c301ac033879e8aab15545f081b6980b14242494c03805200fa600c86f0872235a5d9cbb3036d2d562818821105e10e45bc882c8a9312842838b550bf114a62a4852897ff18442c14bfd860a00fa5efcbdf0af90136013804c97f7143428580270052043a5fcc349069a235a5fbc55f00b52fd602d855b0abe14dc29e854b0b6e000e001803a97e7016c167855f17e318042db4bef8afe17842dc4bed826a05fa5f5c13b02b12fa6281832497b3140c1a4834d11322de444a47e996f2237a31dc34f0232222a2c8cbb117b218ec28685050a02045c144826903fe200c4208591015600f401487e897cf20b45bc882e97cb012c0da855517c318442c54bd5805200f231dcbc91782143428585050a0614040f8811704d2058c1358125023a005c086832917aa20fc41287cf10f2227c44c80e7079e061c31d4bd597c211a45ea4be18a1a142c08685030f9a208c41d88851116062407383cf0c752f7e300855e8b231ea405888408a87150c2c8400380060b3a5eccbc3022e04842868509032a2f6441f87ff01621e9c5eec02700a12f665d88bc317b22f7408b812503062f7c5f0850300d611a45f1c325109d2f860d58be10b1214dc2ad88af069e016a5f0c1ab036d2f7e0f8816297bb058c0f8887a8adb17c42b64bdb88d2203a5ecc50d0a122f0c0ca800f00a12f560d58899109e23ac0c1806b069e2ed25e1c50517ad2ec628685090a0a2ec45e18bd5032a2f5e09e817e97ab2f0c4588bd38a0a140413b8bcb83e209a25e1c87717a6228c5ea8bb11796063444781a70a0a14040928901174e016c2af853d0afa2edc0ec8bc297ab2f2c08b885f00ca2efc3df4bc3978609a25e9c877026e2ec40c08bd317a201ac08b885e97a72e9c092890097a30684282850100b62ed42af826b0a7a09a42be81d902ad2f1e5e3857a97732ed45d38bb8979f183c2bd4bcb976214342848bcb03352f36308856a97971f6c5d8811710be017c0c085050a0605fc00b8025023a20d4073804b0aa614dc2b4812502420ca4480881d11e201d41e780c897931434284819c976322c45d888a304ee07025d8cbc1111e060c5d84bc78c1e152a5d8c503024a048408e8117120220745d88bc591e22de41cd88e2978709dc4584bc18a0a05ea5dec3cf17792efe013803c977b0c944784bbb8afe016c2a18562977304644804bb78276055a5dac1b51767016c2c4860f0ab52ec641a885f0fe614342858503079e18ec5d7c10d175b042c5d5c02d00a11fce07180e501ce1fcc3ed8ba9805a01325d3c50306960d1c5d2c8e316f223c25d1c02b00812e86015830a8a9318842a48b9f8c26141a5a6c4cb16992e762428530828304fc0a084c09737130c1da84f89733131c28d4b97899614a25c6cb8d0b3d2e560eb86050b2b185c2ca4b938c0a13ca2a2c6070a8a16bc138420d89c6130c10684fa89fb138c261820d09f9166e311859a96db075c2cbc50716da165a5c8c35109212e3e05281ea8bfb17f425045cd8c1217322b3c50109be14c22a3c5470acd175e31185d6971b188c3014b8b898613e22e9c6230ba52e26282822d045e07440bc4b878c12165a20ec013002a10725c2c14502f12e0e052839c970308f428d4427898a109c28a838896ff0d641b94b7d801a00541614b7b84b208b25bcc29d06512dde0008b75834205645b9c1b716e315ec30785888463141411b823096df14141184b6d8c1218625b5c07f06d92da6186803e96cf04645b144ff898613fa5b2c60f0b852d8e3d983cf0f752d8617e8b5f852a0b525aec30505a90c2e185803e96b70c141694b598a0e09c430a86170b592d5e1f4831d07a6141c2eb8b558c46184a5a9c6050bcb185c2f24b51897e12c408d811d04092d3e1f4831d07ad2d362788b4b8a4e2d263018b478c4618825a2c4cf075a13ca5a1c4d109e50d9e1b2836700312d060e482430445) (ReplayFast.packedGroup 6 0x88434942938a0614140bf817b002e06041948bb5069223aa01bc1ad03c2019c2d686b10d3200dc1498bb90a460d3c62e4bd198b6016a5dcc505177231243f3c18102f516b62808487086216b40ae46b1835a1a6464e87e70afe15ec2be85e10c1e18042b185890b4a094429188350d62209403381ba8d631a64246883100d20d0402d42938a06141464d871885231a6414888290162211464a80a3097212b4105826f194e077c65588a517a20a4c4638501090e140c25a84ad0d621142149c69910522d8c05181af069e31ac6268c7702b215fc2f0856300b60a4c02e88bb0fa23114234887c98ef140c21c88b70d632de445d83cf0d6131ae0d7806718a92f465b1850504fe313403381a110aa231c1a78bb5030205ec5b8c18310f921560d08501090e10c40ac85ad96e206ea148c0b104de329c0ef8c950d32045c40f8855052206840d3883f107615060df8bc085231404282884104ee20fc033829110be121c21881bb0b1a18042be815917d631aa29bc17f10750a4641f834f17a214dc41d41df81621a64652826f03be20a408b881e84df0464092884483bf028c0588ca5194e09ac64a8503097212b42828855041632ac0ef81a1034e06bc6548c4c83cf0b5416e803a83bf32ac0f381df16c601d414881590afe178414988bb068e0f3c13742938a0631da148c5010862121c4638435118909be2b185410ade016c064806701c63214137800b0b5a0a4414985fb8c2e17ec2504cab8a060e6c45b8b7911760f3c3974ca990fa231c0bf8c45002e1f442468329117a0cbc45d4855992a02c42808505022e09a40ec8ca9109e00dc0d081a7035e20fc41d885f188a1f24246832f10a100de03a8ca9109e0d1c051803518da15fc2f085630a82016c034803710aa0e6c428884b060604dc169828b001532a62818b790736212a653c8c3022e2162652cc95014612e4256824103c2082c6514c2f835a141411080c5111605fc0bd8c45026a06043ec815700ba00740258c2f0afd328e28085050d4232861228692993f06040b94c9d9066046440f4c9b8a02141464cc3ff0e3d325605880a30d32140c25c84ad104220e408b8119041621ac4398c9518c60f3c4378b79073621b2631c5030a0214146318243048e1d3264ac0b110720464439852b0146045c43584b9095a082c34c88210a06141464a886102fe05ec00b8181065221bc1e78721037e218c03381a317691c8628185010a0a1c843ad82490e7d32560588839023221cc08b886b0d32208428185010a0a088464a874507fe1cfa64ac0b11072045c43581a9023221cc2958c9510c6325e13f8866992b019c0c18bb4992706fc1424c8f84420932646cc0f0b19321600d801d009e1f425b1c505026a04ec5b147eb81ca039c3f58c750fa131f6281840898eb00b40274c1f803a307a638c431090d307e073804a8fc7121c451469982261a646388c850a0614046468c83178631c40898c7518e2044c08e811b0a06141463e8c1f0162211464787e30352007403d805b01c2156c071860f0aa6061c0254c7d822600d40328be118fa20fa648c1a9033e2242647c7c901ee1f8a63ec11300ca01a44288be918fa213a646cc710226047c6344c8b8a020d141a488df120232262238486990f11a44754c85816220e2295c5030a55320e1a3834f06962e9c243844719030c9446b4c7f8362223a63ec469091a217a63dc26d037531e628188bb18ef2de41cd88b698eb02c441d4c7385c60b3a638c11b023e2064629811d100e1a643fc8bc30ff606a408987f700ca016c2b185e10be6157c30085b70ab6183c2a5850300062074234880f0652005c3ef8c6f88620592001c501090e111c218880d10360bac00147df8a46120a34cc113023e047408d87df0d321fdc403881900ca06b4629805b0abe18042be8bed8a0a2edc0ab8bed0ff531b62828bb702ae31ae5f6883a8d33044c08f869918d302c442c4c6797da222a632c34f174d1a663ef811b023a12e425681550416140434c83ff0d412f7e5ef815c8d331f7c08d811d097212b40aa820b0a061a62631c5030a02141439982450e31318619288ea98bf213c5bc884a98bb016c1288c5b8ac231462f885a68fbf3144089811d02361fdc4038065035a1f7c626811b02261fdc08e880704da047c40c8c5318ab016c2ad860f0b1206ea3efc11b023e2064629811d100e06b408987f700ca140c282805b0ab6183c2a98c550f8a007460f87df00f60384071804b03020c945e0880f0ff60cbc2348c599026123440e4c5784d606040e04c558236044c3fb80f7016e1f7a629c503068e0d2c4078b7910193146089811d03c202c44224c4f868e2fa445d4c4d912207843ff45878ac605cc2f08586989707cc60d4c49906a08844474c4786522262622c505031a05ea61bc24d018e16a42f0856e96cb016c1a98b650ab52f2e28085051795307e0568c3690ab307c42a4c4389da0852620cc0f0aad30fe1108172987b044c0884c3b8a1a14242828c3982fe066a2d0c6170b4130de05b87f6986b066c0e04b95838e2e52619c29505a530c62c38c2f8bc215622d7c6070b5d30b62818501081130ae2c3800b185317842a04c2789e2309628386050c2e1852611c00d004e04440704c218be2158260fcc1f0fee02f43cd4c1f816a02cc3cf4855902e215405887b8983b)) (q (ReplayFast.packedGroup 6 0x111c46f88eb068a2eca295c19f006e14345f48501090e111c00181290a061414142829104da08845da81b90e7e16342c5831f0c02184447688d70a9e160c1758173000200ea148c8c3024602c440341e784da08843754003806e140c2808c830a12124c01b8bc30006054c0efcc91034621f20a9c05b1766156c307858918f62dc2001c03700062f2c1358153033e31520a9c03702422f0c6094003806e04845e18003033e21ea001c03700b6156c2af860f0c02152c2db80b1000500de0ef82910242045401b81e7107221ac439852b00ca016c2ad860f0b12054c63d886282a70a4408a81e71072019401b81df10e614ac02d855b0c1e170c0a9848d10ea21c429bc2f906a5079e01b850102a6121c2188291022a077c28281e70a6e21640328c09183e227c1368855026a04ec5f34c1f8a02121c28184b5095a123422888f516f20cf44754c0980b6157c300857d0a0a1ac45f58c6697cf05fc4454537806e14040a9848708620a4408a86990a0a14dc40f80650af62ef40bf81350d612ef64118b5582761ac22bdc503068e0d2c5f34537806e14040a9848708620a4408a85030af614dc42886b1068e0d2c62f485180ce01a441f848d10a114de2828135027614da2bdc1e7006e14040a984870862140c25a84ad0a0a019422882cb16f215ec09a8005027605fc29e8347079e016c2ae855f0ac2184430085f10ad615f42ef80cd02ba0924202457b8d6205641a083470af6239c307848d0b1231ec44c457984421d220f3c0370a02054c24384310522045409081df108a2d8c4618065189e1ac201bc291022a048401b86990a1a142c2bc81ad0342069c604884510fa2244622810d03ce1f422bcc291022a048434c850d0a16208441c886b0352068c4308863188a04343e581e781ce18ca0a9c2910242054c0edc1db035e06c443541db90ee06b4463415398a60a4408a812103be14140ed887710be231c4808ba700b6156c307854b0af2079c447817f02f604d40c080210d6200ec0a984591205079e34c8835174e016c2ae86110b0615ac2818221027605cc0c087f3177a032a0edcc5303be140c0ed887303ce0d241a687e98fd223aa0f3c1e71116140c02d855f0c0216dc23488eb16f20ca446f828b052e10e4468cc7311a1079e281850502fe005c09a832911d600841a486b100b610c421c855b11be183c0f341db98a60a4408a81210a1a140c280834f16aa0a140ed8c1f00b6157c30085b718b231ac41c886b10de218c63bc52318ed31ae09b8c6a98ef09b41e7875a98d70d3c02d855f0c0215f42868121022a0a1435881570872076464a852318ee31ac42783cf18c532562188505116e21f40bf8c85802e0b6a63bc52318d609b46368c6298d70d3c28185010eb631ac636c3cf1131307e1488121022a0d3c34c8c1e83b70a44090811516aa0d3c34c81db183f2084414881f104a09b46354b55869e314c34c8503183e208463688230fc2016c2348b790652157c5aa882d05160a5c300882b0b6e31ca636c6990a0a05fc6228017026a1f1c00e805b0d62156c21884390c1e20b40f3c54b03cd307e1a78c5305220454282805b0abe18042be81db183e20e441d817f002631b40ec80a8983f0d3c629805b0abe18042db81db18b215842f885df0ab6183c2a982910242141463b8523080a0f3c442817b188a060460f87d698ef141443e817b188a060460f87d098bb148c1e7840498b7140c280887d110a148c1e7878698b3140c282831b0652005c145829702fe21fc4308c590a79076e1a78c5300b615842f885a705220484281832503b5316621c8c7283b7076c0f1c4691175076e28185010a0a148c110874d04a60f3c1e683c708ce21bc0f181db0a91314e148811500ca019c02e885f107e1f246228be9107630be234884e852300dc34c87f503be2064281850505221fec0bf80170652203c5f6c3cf0d991ac65dd8158852300dc0ef881918a61fe41498501034e0a4440e8487086205642bf85e10ac6016c23ec06700d21ffc2468812852300dc5f48bda83bf00dc09187f9024a201c08c87f7097212b410581df18c60a4c0d68065052215fc2f0856300b60c7c5f4880e852306b4280850502ae090c12386ac83bf00dc09187f90526049440381ad02321fdc03285030a02077c0ac843108fa121c3ff881d087220345bc880f0692016c2ad860f0aa60a442acc4690ff511f614987f700ca215440e847d18d50a4e2828135027605fc3fd41df806e048c09288070d321fd43fc81190fee01940ef81ad0af6183c2c4829303763132149c123006e04643fb80650d321fd43fc8125100e06b42bf85e10ac6016c2be86010b4a156428184b5095a140414887fb0442093c23f881d090e1234228881316f20cf440742918d32048c3fa81190fee0194282817b188a060460f87c483bf06b4281850517da15fc2bd857d0bc2183c30085630b12169402d824d04421fec0bf817b002e060419481b5101e1ffc1a4833d18b100de25c84ad014602c464a81df052209040f0820b0d6200dc61681e101460a4c0f081ad04a204dc0ab42518a0615f430085a504a20ffc3974bb98a060d241a68c5e8527090434c8505024e22bc44f827f0e4230bc38b4037816232540ef829103c2028c25c84ad0482082c35881ad00ce16b401b8c2d120206b428282931116) (q (ReplayFast.packedGroup 6 0x94a40dc819079e203a2cfc901079e167a2c8cbc308ce088428188e311be0f3c29188d704a60ca40ec85908fdb00dc061824f0232140c19088df079e32023f1c7e3035206ac45b8321118d1f8e5e1887d11060c8440d453b8c0214ea127cc2d049d1f56071884b01ca039c3f687e30fa9093e12788a118d22062450c24f0a060f3c4508b79109e02c440748a18186212c058880c8fc723dc5d445c5800600dc34c812717a6030c19088a6849f00dc00180c311a22f0c23385030242163411081a900b617142ad855d0c1e18442e1856b0b0614dc063800502e606043f1805b0ac217c42d380c300060f3c2cf85231142093a468c5031016319446f8c8b16e1202e190848d11be0d0446d45c5806e2f0c0618467024216340d4850300b6156c2b0860f0be2170c2d385370b8a1f8e46f863b92022de464345c58b1a06a41108503079e167c291824f0256212c5bc8c2e8b3f140c5d245378186000c01b8321091a238429b88da8b1b140c45b88c316f20f3c45d44678a7a0f3c44540c38d3200dc5e185c50c76030c41a882308ce06ac02d40c391a2171401b8bc3018604942c640c38a06167c06185050fc614043a68bb90b8a0b2c34c84b5095a049c5d8847b08961d2a3f1cc2d0b3e2ee431d85c50fc62f1402d47e38fc6167e5dc88d102522dca061c0c31772234431d85c50d3200dc5e1880b0b3e016c5e58bb28b3f2ee44688003006e1574308856b019201d42cf880690172ee4468863b0b8a00dc5e1880b00b62f145e5c12510fa06ac4634bc5806e2f0c34c8bb3824e2ecc5d8480b8a06140420487e39772000c01b8699024e2f4c42080b1177218ec01b850310320f3c40783290fc60a5c4054bb991a2171401b8bc30242163643e88c703c600dc5e1863b11a21714463887d0356016c28183290fc60a5c45940c3818616325b9c1170ffe09ba2c6c58d024a2dca5d9c1ab174f1fec1cd888a96e716340908003006e2f4c401839b115d1636468863b0b8a00dc5e1887d118e06ac02d855d0c2214e42c644678c76171401b86990a06212419487e3052e20aa0eec46703b923de09c8c9e91a300dc5e1863b0b8a206c02d85610be2177c5f4884911a2223c4428c2d18ba222a468c5c517d2212401b8bc30c76206c02d855d0c22160c11088f702e6060446848f78b8a00dc1658135096a12b4225816491a317145f48849044200dc5e1863b1036016c2b085f10b4e0b2c00184b5095a112c126c16903820764135824c914309ac0e047f190321fc43ec807501d2031a42ec5030a0214143a683cf0736203a424c03717861a643f0c7e1106919b628185010a460f3c336481b835231fa3f1c55f0c0216dc145801705c631bc167463b8b8a0d341a58c2d120117160018503091a17141a2833f064a239a2e2c0030a0212342438431006e2f0c281863b0b8a223447b81a905ce016c2af86010b6e0c94167828f11d9171601b8bc30a02121c218863b05d61714001848d06a6221c0d48bf48b8b140c2e285c70c0216ac2db8565059e016c145828f03520ca4442463b8c76231408b812110ba02c440d463b8c7609bc3f18845022a1ffe1cd88068fc7000c01b8bd3022e2102137c26f194d18ee280850308120bac0018501091a121c21887e3024202c431d47e38a0622f41a985c50c0216dc167828b051e2dca31dc129000600dc34c81270b3f2f4c40140038006167c4488117024220fc05887fe8b3f00dc00185030b3e2f644518321112a0d1419288988b3f00dc5e1800310f2140c2cf889516f22264190846911450c862808c88800f088400383210199167e01b8bc3000621e40d4805b0abe18042db850311420bac2cf82cf05160a3c623459f8a0210c421987e28b23005c0b14003806e14042c884870862111c2cf81a30006045408c863b1092234447f839b103523461758bf490931a6401b8bc30346016c2ae86110ad620b446f8883101a088403a80cd079e2fa446b463b8a0618ec46f8347190118ee281834b068a3182001c59f034614042c88037090e111c21880030a06217442582eb17ea0d145f1459f8b2200dc2808487088e000c137859f108a212c42c812107361fda2cfc00304de164401b8501090e111c08a8117100e22dc1cd88c28b2300dc5e1859103be000c34c85030b3e18ec41a885f1892045408c881d120201d45d3805b0aba18442b580cd079e2f1231dc699006e000c2c88bc303be167c281863b08d22ecc02d855f0c0216dc4248bcb103e3274417811516f21fd41cd882c90932ecc281852308f6234408c884f16f20ca4425828b052e0b3c171884891a3140c4758b790652237c145829711a12ece2818bb9069e2eca5e5c221006e2f0c28685010a1214140ca81e583061bba0eec1e503ba152231dc83b104618ec08a811900b61fec44585610be2177c62e839b0a792ece1a681190fd12dc65bc88ea8b3f2f0c1378845118e21f44618115100e11a463c458d806e2f0c43e8503004204e4005828b08d22dca001c5090006124a2a7cbf911c60d1447842919186048c40340038522060c001452b8ab6016a001c03700062f0c01a888b0246167c3fd4291806e1404243844700062f0c5f482911116220c4428125068a077c5d94291806e2fa42808487088e000c34c819f0a9e0494148852b04da20b441783451769153e01b8501090e) (ReplayFast.packedGroup 6 0x6fc029453b97660a441108455174e07843f943c5891a14141e28c4502fe003c01e80030f2a0cbc3da43c58246030c16583c50a9e155c110853b004e235c09188f68aaf140c280850508ce1cbc3c282490e91153e091848d0522088446b87d9065e23d229dc0030a061414313874888ab140c28288c6878b2144091848d0a02121c21881d908aa2efc1e2829111c221ca22ac0030c4e2dc43d243c58522088409d815f0afe15f42f086010ade16142d2888918ae323a148c88704df0cbc3e640c38186153c0ed83c5117621ac2c888b716c60a3c148880700ea11a434c8025001614e4308855d00b60e6c02f826e852321ac0618591116e10e425684b508aa14342858503014604541488845079e11a443e8699188a039c086866a878b12b406184b508aa12e42808505078a21bc4788c010fc6030c4788c01095a12d422a850d0a16140c2808115024623ac29185650f0e088406288850cfa311408643c58186076c25684b508aa153c286850b097214143a8820b0aae046448183c502da31140bd817f021a060409a85c50c9e21b43fc88390eda0a3c03a80e7004a017c005853b0095193e0f0880d0fee1f1421c805f0d61171632787310b8a21b2398cc070c9f140c282871b0e62031432743c5878a2e942348860920712b425a84550a1a142c281850510ee207447181e1120610dc38d873118920314622810d0c9d155e06185050aad1f8e105880f03c21c6c39d8221048a22143f18724878b11a41e2485d800621743d248c7863a1c623f9cc970e411d4606185050246155e2ab87510fe6231c44547f3975205fa324c5010a0a194c32382450c91155e25684b508aa000c28185010f461efc3d886270fe61eea29dc53b0aad2ece409832f0f892ea6007803c91632e9c31d87210e9a09fc4584ba7879e206c0f08872974b07842ac485d8006148623487be8a3f009c02044658a06140444584670793148c39943c5911e140c25a84ad0a021414441845510ba1c6c398873b043f087c1e883c90a3e11942a4421d8a4208741e247ff897212b410580030a0614143d1879b0f5a189c3ff4b7381ce1f6a3a8c469095a12d422a88e312020f3c3a84b718a0614142bc47518a061414110874d0ea21d2a47bc003007a1eea474c8e700da213a470c22111af0f3c3f548d180061e7c03687b4918f223c25a84ad1106115442e8c5a90a321440d481a710d52146428887c91430f3c457489585ca0d4a444c173000a04ec066886f079e21ca43ac345064222da2acc55910390f2e3418681048a1a421e2c3cb078a15220efcc9103be21e242ec88f08722182428c1ad10c1212e136873e8e43318c390484984da1c82416cbd911451ffe11081e10e31179e2fd85e68fe7148c21c87868fdb038c027474d8a06140428282210a461d3231dc50311be18ec44547eb8a0614143a4424b87361fea0b8c5030a0214143a4878502e2092c43e47e997be016a3f1c1bf02f519b6073866c8fab140c1a0833d0fd1000602d855b0c1e152c01d80010d611db64308c450f951d4643b843712051a663e88c4510f9030e25a84ad0a02030a2f9c1a3035a218a2e2c43310e916465d888c68b1b016c2b185e10be6120a2b2c8f1096a12b4280850508aa30043a9453d8a0214143a845378a12124201bc03700b511f6284849683cf06140f34091830602420eec503065106ae25a84ad0a022f0c061c451090d00de2af8c0f0075000e34c800300ce01a401b882510622fa42468848806f06ac28285030e9214dc01b800300ce01a40ee847d17d2030c08b822103c7078c4634537806e000c033806903ba11f40d580c30232045c08a8bc30a06140443e88830ff6222c44788870a460e5444483030eda0b4c14a887f05ea223223ec321112a123446d41ab97d2030c08c811508fa06ac4758537072a23a229bc1dd000601a45f481ab11ce159446b41ab83ba030c08c80370006019c03481ab0b3e2f0c234846683570c840d588da83bb030c08c8117022a00dc5e181dd174e14f4110858d08d22fa429b458d92020e6c40e453d8ffe230a29bc8f111d6148c42e447d97d2206a0eec0c302320454001806900ce11f40ee848d0736227a0eec39b11e906ae246889f17d231b2061c00300ca2fa44278037178620ec061846910bd030e001806510a1000e01b86990a06030c001882d16f20c8442440038186000c01b8bc303ba06ac08a811702321f8c468805b0aba158430885f10ad6177c1f583210a060fac5bc8537079a2f6c03a80cd0442078a1e6c81d079a231a29bc87d0a7a222c62e888e87d7203444188b7079b01d411080cc835730b401b8bc307d60f3406187e3176206ac0018bd310f50fae1e680370006030c46881dd1786016c1f58bd302422104058880287d715842f885df0aba18442c1856b0a0614dc06583eb044222dc4638b7903c50fae2b085f10bbe0faa2b2c30306a914de07183eb0a6e15943f588448acb140c280850504421f543a68b790a46321a29bc85f118e1fcc1108181019a00140b943eb90fa222c447852308090f3601b80030186234429b85c50b8e04842d587e3049f159402d41dd8186000c01b8bc30a06093c08a8117023216343f1846711a2088402d855d0ac218442f8856b0b4e1fb42c88b790b3e206c0ee8075018d077611083eb08d223ac1e6852303ba)))) (q (q (ReplayFast.packedGroup 6 0x143428085090a0a22140ca822103c9013606181e7009a04b41288bbf0006189c3dd85230a061404368412d825a09ac2f980030f7e2404632821f177e1f6a10fc06103122ed2096c0030a0a1e9c09681db801e009c61d817c825b000c01e87a6809b030c28680c503ce12e42568509022a04c410581db0792065402640c583ce030c2f9850d097212b42808505050a04b4437889911e2213c136806b018a23ac091820b101e078438b8729044211fc44287e7176904b628680c3050a04b41fd8123097212b4105872107a22d5a096c50d01860a140f3821f080a20fc41688a3025a227a062c84f11e2140c280850518ca148c02d875b0e8a156c062860f0aea04ba202c50d01860a140f38251177e000c28185010f7e1e7c31387bb04da148c3ad42518a1a1424282819d02f504b62f985030a020f3c291875b025a101402d8c210bbd079e28480c303ce14140bf8465026a005c2f984b9096a12b42808115090e082c21884550232045400187a30c4e1eec3cd8c6302b207841284465818614240f3850502fe04d400784b5095a140424384650a3e000c3d1879f17c209b442a4465802e000c25a84ad0a121e9c22ac49716b611420f3c0c3097212b40f3886f110a119408a81190416203c22a88ea88cb221409d8899109e09b4035885483cf140424380c3097212d4256850903ce045408c820b03b6119429b87fe88cb046408a84310be6218444587fb079e0784631825102b9076e06184b703b6119225bc50d0a12066425c84ad0416140c43c886111161fec1e781e118161b920f3c501090e030c28684b9096a12b42848285043e048c10581e70a76088425b8537804e147e24b8bfd08a112de00185050f461e9c3cf879b04da078438b41e78a1a030c14284b9095a1404243821f0246082c39084310be6142c28485050332043428f82210a6e12dc41c81e70f9512de5f5813b0afe15f42f086010ac616140b9831f030a12dc02d4537897212b4105850510c620fc626859f0f9d147e2f9887910c220ec3fd826d00d607842d64401910a226428685030a02142428281990fae061403086ed02e61bbc2c186110aba016c200811911d5119e28185050e7e14043a283ff11d5076e11080c30be6143428185090a0a06640ed818500c21bb41e7831f10e6016c09d858688cb088428181190006143428485050f4e227c1e781950dda061c5ee87ce878b0884136831d0e7d0c2e2b0805a843f14340618285043e0a465df850d0a1614242828199021a0a44110830b078a0f3c42c81e70fb10f1628185050e7e1bb413681850f910c2e2818505107e1f3c44f80e7079e1952148c50310f21f3441d888b01ce09b41e7865a843f000c28185050f4a1e9c3cf86270442212a0edc50d0a12066428185050f9e1f641e78c0b0dd9030e28280c3105220bc0ed87e1188a05fc3e3800f00061e74198832f10560c2c41841db904206b441785010a0a1234243883108620cf40ed8c4502fe1f1c09a829083b720bc2468831067a140424384311042000c3ce81db00c6078e5df87c683b706b45de40c3800612d425685050186087c3d6886b16c60f140ed85910fca078c43e869902fe005c22688c516ba10d414888bc83c7087c0f183c5843e22ec24688bd078a05b41978698878b214410f8501090e10c424688bd10d622ec00187ad078a2efc3e843c5867a2d8c148c0630d61087e25c84ad0522087c43783c50416203c0f0846711e212d425685010a0a088438f847b089a1c6a10fc2910186143428584b9096a12b428283c50416119408c821f188a05fc08680170a3e159400185030f461e6c3cf879503c2039c18e864a8a3f0a4429b421f88ca04641e282910186217429b83050a3e12e4256820b0a1a142c086821f044211a4282887710be1f6c40e81e10b3f039c323421f8a061404282888f10c21f343fd883b03c2039c3258647043e194a232c4b9095a0f14105829101860b2c25a8505024e11940bf80170a6e0f242b2c44d16b90f2600185030a021e8c3cd87bf0c4e1eec0f083c888cb119411088b10b3d119644788610ff6078423245578a0614142ab82210aca18ec3a6865516e6217a2cfc5030a0a1c642b2c4690b3d155e44787cd107619b4445454f8006143428587bf0c4e1eec3cf874d0f4a3114086866d0f290f16091829101860f1400185030a021efc31387bb0a461e121e2c4b5095a00f4008844d05b50a4606184b9095a1404246848708620a4443788ed035a0f14105880f00ea07842338221027611540af88eb0afe15f408c85e10c02213c2b785a5018e04ac64744678a0a22140bd81bf19461a5222ac1e10a061404282822119321c621e2c8e70596045409188e90faa016c2ad860f0b860d4c16e82ed1866232a148c48d0006143428584b9095a14141e2820b052231140bd817f037e003c39084670232043422a854f007a1e8a2a7c1e1176511563908455018a1922233c3cf0a02121c218848d0fb22e9c60f887311ea06b403187e8852312e425683c504161234001885108ce0464148853b0442153c3fc87a310e220e403a8027067a01b402d855d0c2215ac3f680c68a9f000c22a81e1177e1e6a29dc003177e1e92148c291044211545d981e110e20cbc3e54467897212b41e2820b091a030c16581270a76153c3908467174e088422a454f8262) (ReplayFast.packedGroup 6 0x6ae001879a82e3000c3de410984760652083c1090a32041a096c1a300d609b40da40c987fe0ff45e8825280b706b4647805b176d017e28c828080b715f430085a4800f001408e80050a02141400382690a8200140038c1b104e001c002805b18361404282826910f606fc28187eb02de1c1a02dc005024a306c4504007800a12e42568007007f0484103400783b200fc0028125022e001c6228bc102e20604007803d00061e743cf86270f2a01d401280e700be012c06485530c1e15a2003c00504ee045c00381c1177e1434284819a800f000c3d187a5034e11a400387be807f0014092811718961fe43fb829310320d1c01f8005189609dc09287f51036045c3fb81b3048214342858503188a04343e280e70cb60ccc5ac403f8a021fec2ac81a7091a121c409843100da2eec0af4005800a044c002803f00b6054a07bc0610312009402540cd801630a42bf403f800a044c0028003019a001400181ab007e04b45e1850d050a001402d811b00061e9c3cd879f04da03dc055879681ef000c3d287a70a1a140c28085090a0a03dc3ca8199030a1bcc08f86f90dd611ac10e87ba8357016c3d9412d800a046c25c84ad0416143401f8285041d00fe0028113000a04b4002805b007d031600a82c6807f00fc5e180030f661e942908bc30a020c842468c71018905c6282817e807f0014089803e82a7000c3d4403f800a00fc096c003019b016c3d6403f800a046c25c84ad041600fc02dc03d0052143428585030a0a308a01fc11b0006140c28087a30f661e6c0d681e1000e1efc18e811f0e66148c3dd40078006141424687b511a20cf402d855f0c0215f4003815f026a04ec0bf87a4800f14046384005800a20bc001879d007a009c01587c7066220aa002c00500061eb445d803d004e00ac3e88331116500160028153000e00f45fd8132800f00140a9812d044200fc5e180cd03be1434284850504d60a04021803d032a003c014802717f6001c08a81ab03b2323c2d485e10ade05c444c87ef0fae302c074863682e304640b841ab894a12d4256821502ce13e4183844a82e308843f883cf0e9a0f32003c153007e0014066850d050200f40138029001e010c16e8bc304d604b411081df064205940b1843103b207d408c8c8f0b4a16a430085e10b6e15bc3f8800702721002003c007068e0f3c16783ea82a704b411080050a061414352800316cd04b601f8bc300061e94442803d004e00ac3e6833110fd0336002803f1786143428480cd025a054c5df819a82a712e425681c1007a09fc0a9412d9786000c3df811907910336002803f000603340b887b2819b00fc002812d019a05c65df8bc30a1a14240b8827f186905c625c84ad007a054e0078163022a0812066c321091a033400187b1051e0c8400187b1091a1ed43de82e5035214040a981c1030204e461f85850c0216dc63882ce82a7000c13f87a8825b123401f8bc300061e94443812d004e09ba096c003178600f43d24005807e001409688bb180a2244422806b00061eb45e181df0a020c8443a88b7051e016c2af86010b6e11f42438431118a0b3c1708ba1116504b62868005050a00fc5e1812d1132213c442826d044230b4233412d807e00142868285025a30b4286828517860a42096cbc30006140c28287a50f4e0f143cf40058a0231f400240cd868a0cf446d40c580061e9446887b50f621ef40d4833d051e030e1728bf2800b00fc5e18005117621f406184690b21030e00187ad091a22f419588b3009b00ac01e4005807e2f0c0028885044223ac28185050a7a0ffc3a44005807e00142a78bc30a1a142c25a84ad177e04342ab82cb08962ea40b24005807e2f0c2468321018a04b402681c10302030c454800500da2102002c05b0aba18442c1856b0ab6183c2e188af079e001444188951119030e0e08181178604b4061805b0aba18442b5858302a500161108c3f000a03320a9cbc302a6222c1108c3f000a0c74066415397860f3c39081f507d61fac110824a809b2f0c246812d018a030c026412d8352222c1e78170818b0d1440540c39786030c47a88e1110d030e5e1806d1076238442c404d891a2f0c2818505037e013447a8887079e15e2026c05b0ac217c42d3855f0c0216dc2ae86110ad6140c5f68bc3111623fc1108007049a10c422388df05ca0b3a01fc04d023200fc06188290be6031441280030f3a143428085090a0a076c411819503060f2a062c825106615ec001879d04d6087c0f1404d807e20bc06188290be620942868285103e01ac062883506920132062c06b105209b441080c5063e21240ec85ac818b01ac026c05b0ab6183c2c48c7a807f030c02688bb007e046446183cf00061eb40ed88910a1a140c284887d032a060c343403f809a030c45d8c0510d630b442280030f5a14144618347018a04b40d5817f060a003c01f412d912201ac0d08152818b230c1e784790a06140445e878509aa149c31086230c260cb4283404d818a04640f380c3000601343d988f111d6148c0ed812c809b0134062800304a207943dd81db8a0a076c01e425183ce0314026825107a211a444543d1818a01340f2c4b9095a07921e4c0030f4a189c3a687ba84a312e4256890103cb0f3c3908115041501360f380c30be6000c135804d0f6622644758c65043e2efc3eb412d9132)) (q (ReplayFast.packedGroup 6 0x103c238480b879a201e251851a8fff0f2c25485030b491e9e3d38b4284e709cc5a147fb93a6278429189dc8ff32e1c0eb45ed8a6617b23fbc42b0c0a30623fac303089d1fce26f83cc8b6f16dc1ba47f1881a11c2077c09501dd1fbe26585908fdb309427a47eb899e1642212c4570849094e0d482528f970d443e547a585d61e923f3c1a9187d0d4e03683528a7301ac29c4535846a14d23f2c5030a0a038400a8329023a00122aec02d0ab9015623a87e3064a0c8c3ec801100a91f8e3ed80508fc30c9419183630fbf0a5c18f45b3864a0c8c00b82a30b6605f23edc00f02f11f6628b85150faf03643eac3cb097e2dba3e8c4b30455186604986188f9f12c45c546ef84ba1bba3e6c4e9040e180625e845082bf12fc103413b8276057a072c0e50c0228e23e5c2e70f5d055e09b81ad02ad1bf638482af0df91f261b183ca8f8f130414c841b883600623e2c13d02f11efe314814f0c691ef623a81c08f770e9c1d68778884b1334205842509e11be60e2854887cf10e437c437387ce0d6c1b947b984ee125a292c525169213ca3dac4c701d7130c1db40e581d603944c747b395f22ba42348a9a8f5f1ebc17782f516511ec65c584b107151e9617287a48f5f2c3417c8b0e8f5b11cc32a47a9899e13ca174c2e911ba0bcc46442e985c60bac1748b1883cf069c5f540918122076a003c00703cd188e3118bc88f4f18142ca861e8f4b0b844a6445388260f7a227c453095e113a3d1ca090162292a3cfca97030a2a92074c79f146e03a44c8479f81d603944c6479d898a171a3cdc245172d1e5e5ca84f48f2b08ec0df82888f0f11dc28d41b7991a06da3b6c9430166246a3adc0ab12351d463a880b1016e26d23a8c9c1015a27ba3a6c91f0156244a3a2c59503ad1cfe05880b7136d1cce12c8731846a0a12394c3f50a351c863098bc88e3f08dc116471987ea044238bc1370df306bc0ac46f387ee0c82377c4e707b51bae0a081628dcb0a94260415f834e057a368c2a506451aee21484b708d9176e25b85da8bc308d42f044258c0a179421246a589be2e2a34cc505046a146a33ec48509ca0f42336c2db0629185e20684248933126424d86168cd7139c12e83cc8cb7145c28a8bae8cab104c1c44653856a0af400c40c5801a0312327c02f00a9192e49b8a7705c629e21f0c4e507c1192626f82928c8f138414944018802141c1b9463b813e043a31bc3ed0b21189e0eb86238a5e18342794621838a023c0eb461f838a075a077c0ef085d187618e83d28c3713745c7461986b20e9c1ba461786ea18560eb86138a5e1742308c4b708dd16662cc846e8c1f071c5b646098b5e1012300c0e9132517fe09e81648bfb1b1c15686ba8287050c0a284c08bf3014411f804e8bef00b40c680508beb134c29345f396a613c22f8c32f065625ca2f7cc25168517ae4bd80b512c517a609c818702e5179e20c85e389d213022f0c255039608aa050c4e305250276050800d0139177e1b183208bbb0a7416a40ef8a4203ba2e7c473092d171e239851a8593130c11f84750a350b0616080110591171625783de8b87141c21645bf87e60d8c1c545bd86c60c7a0f5c1c5048e07aa238c429096e11c22dbc49f03ad16d61fa85b381b20f2a213c2b9084d16c60e181d68b5f17341ba45ad899613ca2d5c099063d16a620b84150031169e1b183908b4b08dc28d42738b5e09ca2cfc09501dd166625b84288b233094279458797e22fda2c2c29505fe0b4a21dc5e70875160e017804e84a70884129457f8046019c17a803a8afb0034027457b805e01422bcc30f008515de245851a8aeb0c0c054856b05a515ce2b9834106962c722b9cb33067e2c822b8c43d088613022b7c3f70a3515ae0f781f705430a8414f84c08ad3040c027456586060b620c8c19100a1158e13e851a891f123c28d456196760d3c59c455f86b2154a2aec105009d156e261851a8ab3145c24b4557852a0b6a2aacc310095084e26182128aa70ff42c94197886e0a341674027804e013a0c9c1970a2e064a2a7c53104e50a6e08081030a350a6614d8299098115060d08061004a06245f2453f8aaa012a104c02d01f6013a100c2010966082229ecbef059d14ee1a787de86a70d041a94539834631ea29bc0030c4d14d62828b7a8a6718242fe442b8c2e10aa295c60f0a5514c62d985b08a5f16cc2cc45218b6615ca28fc5e30bb9141e2f185ce89f7178c2df44f98bc615c225bc5f70bdd12962fb85bc87fb188c1fe44a18b5617d223fc5ab0bd511ae2d585c688cf17842f444658be215da1f5c61107d5115630885b4885f187c283442d8c3a141a215c6150a0d10a630d8506880b186428344018bfe12821fec5f90941002e29f800a87d714e400543e389c22e6a1f0c50117390f7e262842887bb140429a43db8a0214c2116c50504590f46280852e879b1404299438b898e0e2a1e5c50307b90f2628183de878b140c1f043918a060f6a1c7c4c5085d0e36262842a871313142164333898e0e42196c4c707190c862638388863f131c1c74293898613ea119c505046508be282822e8457141411542918a060f8a003c31b000d09be0018c0c84a313845c5424d853a0b4a125c02b16d1087e00187b8843b000c3da41e780061eca0f2c0030f61078e00187ae83bf000c3d341db80061e920dac0030f45) (q (ReplayFast.packedGroup 6 0x13ee23a85a489f3053c3444047808e0c92252c3e90f05126e0bc8b6e893302345b6448187d21e12238c3e90eb10f661f4878086f3053c34342c587e60d8c19085bf052e00c41624047808e0d8c1f980dd07950dd6239861286bf132c1af43718b22101424d87f886bf13343c8435d829e1c3219dc3f10c650ce61f8866e866f13a43e3431b8be6185a178c47509210a8e0a786828453024c1ba40ef818205b45b74055838a17ec5c94047864a0c6c19c850f0a2a11d42398823008e015441380ef066e0f6411484fb0ef908a633e82f107e21aec23c83d109921da4380864d0dc5015619c84750c76011c02a866281db0e6c4be405580aa0ce402384730d8e053c411847308ea145c18d87050e060fc421587f10d76167c2ce816d08f2203c2278665097a0554371822b038a135c40c4055808e0ce4239847500aa053c23a868480ab208c18d877f0dfe132c1f88768808f0ce423a8047066e145428780ef01da0a8c239831b00aa173433c405580aa053c11443378a2a16cc3ec4229904e19f423985170a2a08a41b842a38cfa11d418d82a30c861c541f687d902da2032151c055054619f423a831b07da0abc3f8842502da170432042a3904e11cc23a85170a2a18fc114c0d9021e02341d2847081df141426f87f306461b4415183cb04521302076c3ef0672011c23984750a2e145418d842d080a13e45c380ef012a0fbc413867d0dd21fc435d816d08f21f543e883d10182096426f80ed0256157a0a8c61506f5011e19c847308ea18ec3df804706721454077414b88ce16e2077c04907da03ba023c33908ea18ec023814b0c8a086c18d82af07da1aec21487f10902129419d833702a217a403185548297011c04a82af07da165a023c33908ea18ec02384730c7e0fb42028b87085a141c04a84990b6e1c42023c47308ea0c6c33b87bf055e0fb428a821b0636025429080470d220abc1f686bb0fe210b4240850706f2052c2f4835d06be30aa348c4750d2119de23984750e261c3c1f685b08b9b0fb42e6463b8a2a18ec3ec466589d2208c422455f812a1bdc37a86e10c3e134420781c50abd136e0e284db07f9167e37f882f0e0110be217842c896f053c38544718f4e1cd2217c5070c310ce623886fd0c2610bc19c83d98c72053c332433988e20f64309842f0b3e0ce43ab814f0de10ce6413882306360ce425b84fb87e21aec23c83d109be053c38144b78cfa0c6c3bd877d07e212da19cc67d05e20fc435d847907ba09044198b5885e31bfc3bd872b07e2012426d842d09f60cec19c835105e1193626d8457184d10be23883d9085e0c6c41386fd0cfa1be433e864d0cee19e41f684b68df30dc4326c3ed0fc50dc633b864d07da103c26d81c5080a1be42c88b8706e2075a37ec3f50b661702217c3d9104e0c6c1f7842f0a5e1f8c04a861f0e691ba630f86e8893302541f783a50931167e11a880a896f103c21484df096e0f4423c846c87b320ec2e083d907da198c1f883d990761704238859f07b218e40a786130cc90f66309859f107611c418d88231062204c216842909f612dc3ff88490dfa053c11a850506361df43bd855b009213841ec8339052608bc1a887b88dfb0c6c21484b70ffe21242158625029e208c3be877b0eae130c19182a3054a209440786fd0e552126411831b0dfe1c0c38086bb09c211e4422c6d1089520c640984cb0d0a1da621684fb00920cec19c8351029e0bc6154842b0c0a164427883a105e20c443b448138e0a053c3bf46e5836612522cfc61308e220ec2cf86e48faf1bac22846fd88f2204a372c5c10f7d1736157842d0fe213ec0c3833a8b830fd411c87d68b770a8c372459f8c26167a2d8c429096e1ffa2cfc83b08e216c2290c095067616ec2e085cd0a420de42cf835701820f2a2d8c095085e14bc37e88310a320f642d88b6e906320c402480ef81de03041e582a3064520c604a8429096e10b4283842f0a5e0c6c3f187130e221ffc2db870e8dfb10bc29780950636187c37e851907b22dbc0e58831107f053c39a46fd8dfa02542168507009203bc06083cb06ae20fa418c7e30dd11bf62168507085e14bc04a81d70dfa20c23ffc40f08f611b23f1c2af085a1aec27d847917220cda3edc1c1092518ee3ff87db0fc618ea420c23503960954116483f874a0dd231dc23901b218ea41dc47110730c8c00b81788fff004c0bc44718ffe11c441ac3ed07e2198a238c2370ffe11c41918011009e066a419c1b30925165e216859703ae141c418c49f06f120be23d86ba8b6f09441d085b688e3184c238482d802a0c8a309c613064520ae14b83229017141412c880b079a0f64414c4b30a69209e131878989ce0f32238c16d063611c43f8877488e305b43ff831b104e11c41d082510fe220343c4447182da1fc40b6866f012a11c2413c16d06361fc43ff88268c130d643044827904e0e943c548278cde1e2c04a849989321642412c5050396179a411c29d06452086188802b062d1ffe1fa80d90ffd1f463e883cc8a9307141b085488d77103435d45a58a0a1692294c4d507fe14a23efc01901361f7a40fc23b0ab509ce1238272903b0054008809e903702340eb4819848207a2409c4d7048e149a309c2a5052e0e220a2c14507bd16be2ca85cb0b6d1276309837488e311c4202849d0b5d203e270844a901b) (ReplayFast.packedGroup 6 0x13a410541c7838e05bc11345f38232044c2f9486387de2db2430c4c7047e15ba42fc07d00311c5623b83de8a1b047c38a40918a1a14240ca809090bb145428b810c90b3131c28183f30a3520661fb88188493077414b8004844700c419041c984920724111476387ee0c7a3a0cac3086e29d22d9c4b10b651c963b1874104921c92428c13502f1213e02e803a90970fbc215446588ca25d2424c2d300220102422c01505a5163e4bd89bf01ce271a232c9c301ce26f2097c12f08ca163a3b6c76d017a02c4506483b847a0432419c0b1137520c62a18538905f11dc1c44761827a058a38bc11502151ac6014809e8b0f0a7416d447f886a1c5c2c0847f08bd00262c382cf00121ac233ac761025619d2084c475021120a62ac82848e8b024c3a2482580ce06dc01d481b89761b441e2481986ce0c82201c4030615204e11d8c92901f11d434c480d8c26020400c480b868e0d041a78b36887310e421a8ae08fff0bf461947c987e61f223fcc23904590f9e1a6813707cd1fc627d800a8fc70b8c58b47d987ee2e023eac2b907191f4605680ab12691f1e2ca81c707fa10ac1f2849e8f7f11d40df84928cab11cc15c865482af111c0b240cd826e03340ab457387f615ca3dcc5010f39035e1fa80d68f4f11dc3aa45df87e6177a29ec50311c62ec45bc80048a7706c429d43e7887214f41f3477f87d2101230ac619038e18523bdcb7d0a910e761ce83e0858700c41614771838e023c3134769805e00c40834767888a13023b2c3ed0ecd1d6e2748450821f30f40874759864e00123aac41707bd05160a2817e8dfb1bf43b24751822e041a3a4c32500091d0e20b87128e7b0d5439bc48709211cd60e086e28e571d44495875b121d08960e382248e4f047c1e2471d87d21d2238ac125045915162a28a93030e26622a2c1830312265a112c245044902460ef80910009035e06b85448e2711cc1ef470188e61c02388c17f0331114e388847308a6121a388c4730e1f0d54248470b8e16271c48a80b113711c360df819c8e171c1c49080b713e51c1e05580ad126515ce1a385728e0b06fc381c17f032902460bd80908e0306fc37141dd83ba001237fc2070242080a26bc3ff0f0507ae26b81ea8dfb1d54121873c8def0fd437b46f995922bcc2918af68def0dac06b86e186460f121e5c0d3079518de27486f1098101fe03f86368d2b1b8465086948deb0b9417c893e8de307340e780188dd311cc37146e7890e1252371c355092d1b8612382490d45191626586448c772a845858221148d149626585248c6f1d0c12487268c232e2c2f4c4ff09c6083a2ebc3f706ce006404b838a8b6712fc101459f95922aac1368a528abf0ffc3b845498062027a03fc247048a1c7203ec07d00fe13022a2c36b079514a61d286368a430c5c410803c89370864100441187fe1042216c4e9089910461b08b8287ab15145a1421b84b20a1424583da83a7083c149414d847203442cf40ef84720994290400b882213e400580ef0c220f62077c4f90822002c1f687748017126c1d084f9082203bc3c5800b097e070c5b6808d074a1dd40a4c3f70715002e27c8411047214a4308878100161e341ff83d4801713e420885290c221e0438480ef0f16086c00581d30e69002e5cf85d7080a0fdc07184d1038a10b45b68357029205340054529893613e420880ef0a3f1e2c283c3a50ee9126e27c841101de1fac3c5442d838a10b42f74481811a0e2a216c3a109320e2a20dc41908350f561b0842d0a52147c12085b307a911c61d886c487af12042c8439d824a19f21bcc4570da90156268805481df104407786d286bb075c283839c81df126c11c80ef0bd20d741bc836107fe2d5a077c49b047218ec1eb81cb0abe090407783e909360de2077c0ef0a520de2077c78509020d845cf831d0bae03ba1ebc63b093610341eb835d029e1c1c37383e9048e14a21ebc4710a9103be1eb80ef0fe115263b087590e4613542a4469187721a92308c3630c211a0e107864888df1034237449b8936184606c82390b3e16d224dc363093510a6214840d0c21176e2dd832888db176c236467985420b6a30ac0930c2919de086864d805a027a2e6c5050b9919165a584f2810b0214054449b81b20fd411c849a8c7f1934017810e83e307c4115436d8026005c1b6463b8c92074c107449b897e0dac24d800f0c75104620882390c7d16e60e2853381262db2208c0d9018216e4320842d0a3e104432286cc88231dc41b08b4e80e717bc3f78736801714cc5a7841100e6002a320c3ed0c81199615480c788e60e3a005c0c70ada002a331c47308a51936028810e8c7f11cc31f464586b62d3a321c00f002e0b0a320c3e90ee118fe31f83de8bc7131420985e283d3071426881e88c7f12f420b849a8c77027c31d43a98f060d6c3bc43a387520e941d143a98ef20ea43b343a387461dba2f4c4df0bd2170231dc239045a045c085461383a208b20e9c23901a215520e8c1d103a600622fdc26d14d117ce41485c08bd3047c2cf45d584b22e222e6c22b0b8f2e1426045c184b20f322dcc3f70472131428285c68b2f2ba456b83311345127e1ab849f0b2d16de239855a8b67030411645a585a611422cfc1251711167604686268b2f206c18f455f839608e429045558396098c116452181a208b2283c5950ba9))))) (q (q (q (ReplayFast.packedGroup 6 0x4222d3c01d109d14f623a85d484df0fcc2d341db896a12b4225850909220c1422682cb04de14f45e1846903b5135623a8704882313542084707815e1c1a2eac23b0e190a7e11a85d4852b0a5414f831e8b1b026c04e80310bbd14fe030853e82bf12c40af45238a46163216bc4af097a12d416b40978132025c20d47c387ea1fc23e0c47510c11e4e3aa81648f0f1ffc22746ef890a1bba3bbc4750e191db615d832c8ecf13143c34449847611223b1c4e704ce080a3a8c19d032608dc0bf4045808a22144c142a183aa0a823a2c141040d1cee1348ac88e4329244fb80b1126d1bf6127844c8dcb12f40e781cd0ca60e3232cc08f0126196235fc0e1023e0e42022c045110a06244fe466785420b4a2fec5fd0cce0aac35f4667855e17f232dc08f0ccd0bde11d82f685af0a8416b45f18cea04cc52944d789ae1e4a2f5c4750cb50c9e15283268bbb11d40df84968b6b046c3e282268adf11d424b453b802a004404d43b187621dda250c5170501120e50589d9015a250222fc4b1097e0812224c1bf05010e4e08d8204834f069c5aa437b8eda1bf2186c72106f508e611c830c869b05bc0e4427188f21b94138434387ee0e2c1848762867b0144083430d8a1a16d2185c1c50e8a0c063028b4485ef11d442c42d584721414263856e849f12f42578202846708f41424197823a1d420c1c05102b70044191415785ba0932010c15b0042222a0a0c14102c901a6043808900d104be1e1832881db05fc38f817880d3110422484c0807310fc3b3402b8e3e1f1411940098012241401582dd007221244ba4009805600244bc803912ea0bdc177834312f500ae0048979005600e44ba833d116100ae097896701da241401589710242055c4b1402b801225e403480ed120a04bc4b3802b12d206b40ab8963024622244be4157807225d4446889881db00244bc806901da00ac4b48183000104be004897900d203b4015896908be045c4828971035a0002034c06900da055a076c431007225d40768905025e0c044b9803912ea161c0048882825f00e416c897481db10c401c8975001225e409780ed05aa177414a85f112ed04be015818312d103b6097803912ea0bfc4b98023006d00e60048979005625a401c89630242048c08a897112fa259c0d6806d01da2414173888881db010c00489790072258c0158969022a259c036812112e206b4091897d05ba222201cc00912f20cfc0158969072e25ec076896700da0e6c4be812512e206b45fb8bf10162241402182dd061a25fc0cb897280130024482804300122414187830512f625d41c9897d0246223a004c97f0012019c4b68039091a2602004c24f005625a41858975086e0bac0048183835a060c4b8430b805625a412787c30f820c2c097818312e20d344b182d3002a15d44b7434d835a07843f4843105b1060e08b812103050d0e2c2897286170c0c0974143828605fa127c24f12fa0d2c1a388b112e9093e09181190307258c058896682af259c22f8904805700ac185896e8057227c015898100722412015c963030605940ab843112ea00ac48280b101da259a015c97f12c6117c01e804312ce00ac16e80b312e621d44bd8579051a25e419f814a8307003c01e8905049e259c0c1873a849f241405889628307008409e896b027e259c089811712ca08cc4b882210352060c246897f12f20be40348341006d060e4b5896d0326060c340412f92f617ac05e811512cd00e64bf812f12ce04542f5803912dd04be05e896f12f600e6127812f12d200e44b1830b83ea2252127c34d06860d244ba897912ee06be181824c825f10d40d78963022a259c032812f05ba0bac17a8975186625ca0d7c1af0162259c08c811712fa25c40f0815d0b02128429d40398162259c08b8971023225f429180a30bd611e41278069007225e41ee839b0d860c0c4ba424f822e25c40d8811912fa148c1a7811312ca0c2c1278c510942120c21881690bfe0764129896a9163208c4bb48a380d200da450c44705b5227e01e8963002200ac44f89730646220a44fc45f12ce15e444cc0b312f522560b180130151223e1cb896288bf117c447897491230454100488f822a04644b1897d072a25ec446c3071091222e5e3803a91130d045b24887834614aa435cbc702b903b608c80ec8ea701a401d414b82960b3a22fc11912fa04541cd89628297052c22f473b823225f2097c43510d504b6096826d025d1c96392875304861cea38dc725048e091438d46fd94a624ac05a89ee80ff01fc37e40bb816a02ec05e89b281f303e428d4231846e08c2442c1870306261231cc08f012618e21e5c3f50795220e44189e9066225e2441c335065625da43fc157088e321243ec4c3037e086443dc3a5115621e626184c7077521ae0d78000874b130c43583a50dad08c6118822b823a08aa333c0930ccd1ace359812b0c6521de17382df12a1218e0188079013d14a626785288b1f0254431446d96862e345a040e581ca163a1b8c08f06e10f4e18e846d07a51ebe25984bd08951e7e17587ae88cb1e7c4ce40e981d21192438c871030e060c48446018966180243ac42312e51ef63de84908187018c0614873846a08ba438c907031224e20eac017002a0752437c4750ab521b61f8842a8caf0fc432b415b826e056a27cc4f90da521ae26386c4844f) (ReplayFast.packedGroup 6 0x14100820508be03e4093829905660a9a07cc4c7010e0fdc07c8342840300fc1628325000a123424480c302c2000443f848508f2131c0fe803906ce0a2c15d8315177e1d4427c40c389da0b14000803f090a11e410c84e9040608042d981c30c02046c16887c90de2030c0ff828b874204ec36c41ff85760ecc18c40c385760c0c111832d07ca126201fc03f024a13b410c803f09d2030c3d788d6818713b410c828b02c20b1400083e1099e00fc0ed84e905a211041b488df057612fc0e1840907e6177c165831e807f106406182c5000213b410c803f03f207fc26784e904c2045c08e87c908d6112c24d83a1061e1cac292c08d0c461c742c8449b89362f541bd449b89761db43f444958976025c1a1446b860a0c0c1bd403f89d2212401f40c3818610663de849486d3131c1b3863685970e842ce40c389da08641458161058a000433e84e905961ebc22582050976106408d8115014e0c8c3e4801905761f6c1d68369061e11ac01686d909da0864061859688d713b410c86d90ff6030c4a280b714a90ece014832c859719f427682c504320a2c0b0800105a20c0c17e82cb075a0da2165c8db0b450a6609981150b560812145c4e90df909d623885250db108a61d9849482771494061c3ff0d9901b60298032800300041fd82c509d213b403687bb0776030c25e81fd03da07e408c813b0a4207b452981fd141a0b44378837b015600a44ed413b87c204ec2258479091a14942cf86b882770c141bd40c389da0004274812511bd01b600084ed024a048c24d40018cfa133c27687bb09e6183429886030ba60eec10c8af300022bbc1a088ab058a10c409d822903961c340fc8a99159206a4036887f062e208456f8bbf0de2268414580c280db2b245798aef0682125457b86f90366148c35c806d04e908a645688ab09d208a443f831110420a64163422989d222b4455835309820d5c0b0844b05960b4411481ff022e283452980ab13b601f442f854906310d4e2208520827713b41dd821900021eec57788ab15e60b1416e84e90862076453f86ff03961c3454c813b0b0211ac1a98a53022e22421dec51709250da637c85f08453133c274820501460e7a000c67d099e13b43dd84f30c0a172c1dd821915e60b1427483bd0c4e00045eb8a990cc221fc56f822903fa0e6c506422989da1eec1dd8219115a22ac57984c106ae2d4451e822906d20c8c1e483e507ea1fbc2f84229915a22ac2ed864115ce08a41e7855f8abe1dca330caf70896208c2348ae680030b742748431089a1d6c53f848d060a208c555894315ce019c0d083470001189e25e841906462b9c23e8bd7087e2a642348af688fb13a437f43bd89d20ef4130802a877b072c37f43b388fa00e419bc50f092d00ae0e5802a86430ce422e8660858b0ef43878479090a1b0c19b84bf058a0fec204852507e6047c1d0832110560f12162c33703861c3c24286c3099611e41de82c507421494363826f07e6189c04687e0866f1c3c24286c308f20cdc1fd83ad0a490b16387848508f20ef436182c50d8e14941d986bc8e1f0ef426388e3097e072c42487af03f207b412683e10e1a1ecc204870f0e4d1ece13786c70f65238e1de84e909da0efc26384ed04320eb436f88ad11c6199c22548e387ee12ec04b838a866f19f41de84c709da08641df83ad11c61b7c45686c707ee035c1b185df04460cda387c5150e1d238e2768219077e0eb457948e1941602c44a048df8432235e09182048d8f1b0c46b839388ba1b4a015c39300550ef627683a3077a1b1a3edc3f701320c7c017810f0a2e08fc3ed46df82661acc52946c38dbe1b0a3d4c87d03811b7e22e86de8d8f0b0427682190bfa2b52111c22307150ebe35e845d075e1b1a1bbc35901261ea430285cb08460dda2d5c3f7097e1bc415d85aa91b702642eb40e580f2039232fc3f107d2197a46bc3ff0ed5096612c85c10232047c409829e91a3209c465c1cb0246047c015820a9193046c10548c784ba19ac08c88128fb3131c3ec48c58f82002a330c3f10cc10446088802f03210f9e14783e6893f047c24f48c384f621da24fc11d07990156154849f00a90d7626e835c858b0b14137471782361c5a0eac1d50ccd053612c81311026053245ec259117704c411948b7899e309a3f3c3c906d20c8a1e8c12507a113362668c2680972c6c58983cf1481009601281870272012c61887e6885b0584216421b846a086c34c48b386b210021aec0a5038a0d72458c25d041516f61f985bc90c311dc430489f847e06523f1c3850a9117562ea895f0fc62ca23ebc4cd09a21a723e5c4bd096612e425f87d68bab1f2c2ea89569133048c09087f28b470fdc1994427895e12c41da8426868b0d1450c8347143d0d161a58345144d094e12982210b462f3406548958a0613041b58369003101a6168806900311fa625d87e8911f06840338b77104906de03381b70afd22361ff878c9113048c105485f8052217a442cafb08722a0a441c187001121de08c83cc90eb046c083484f88ee0e3c3d38652909312cc25e844c8fe309bc191853b0fc102ce059890a8fd3022c20d47c593921f444fa41ad835a06a4538474584321d12382c4b309561c12386c4b30e0b12e425f81428d7f1afc1e24087810e03822eac2e510ed0246282809085af129c16b4109837e)) (q (ReplayFast.packedGroup 6 0x16b4302860d0b4214c413880010d461a241a687228057075c039802b0c810ff610a828087df00043504073873a11c403943d7869e148a121c00107ae1ae435682430d410f5e000869483af198c0eb83d707e218a21ebc14f0671075e20c83a107ae0fbc26886290d1610145cf81c5081a2e1c0eb858f07fa023434285bf06c21a1a20cc3d70bde0fbe000867e87af0f5c0a78635038a023c5b64073800201ca115c22b16dd0f5e000883e864f1a7434686ab064e1ada1d9c1bf117905461f7809502a10ebe12f848686ef1ee422941fd86ee07f21c9c4130e290e2e2768368814f029c2df43778d7a0ddc1c9437d8f3e1e944a482ed12a50de637a894105d62b721bbc39d08a50da610a820086a71e1c248434384020004621432782de11b2168c3ed07d21bea0fcc07b10b9000600081f909da0b4413381f909ce048c1e642d1873a1c4c20b8165097a12ec26284e70a0222c43a242b58a521aba072c11b01c90a9e16d852085170fb436241f9854e07e4276800105161b9423984c5071e0f7c15c82b5097612d425782d10dee0c9c238840906861d1410c83bb00f202044ed8a3d15e62b9c1e780930abd0d0e23982d107be105c25786e502ca096c01f42a78516000415383218572031a188c1bf0476048408a8284854f07e42388835054d0b46239838f0e86194a165c2db06250b160b2824e854f0d7c2c84299825619c2145c1f903fb07f435e41ff897a07fa114c2bf0b51089e25e83de840f250c4ed80b714a508165d1838e83ff12bc0ff42018f2a045c22441ff8f26081a0fec45b0da907e6331800083db107403e41dd863a16c20e7c3570901058615985d68277123460b40018002049e1bc86d28187017c369845706ee1b2204bc88d0f0100ae098823d07ea034c01540698652005c0bb405f8762115c283402b975a20ea000c00100be000401586ef00d2027411e8131012e19040614097903a02741fa86f701a619da034c06906aa000412d8097098e08f41fb8131046612340ed848e812f000401586ef011a14ec19180a7075a133c1eb87ef0c461c72034c0010dde01a436184cb012e0ebc27986070726049a04bc4c700021bbc03486c3099600ac5ea825b09d213b41df83ad043e04ec11e83f7012e04c411985770506113422581ed0ccd04ee29d813b017f0c8c053c36307e6057a034c02b17aa13b403483bb017e031418c40698002177412d84e90056131c053823d07ee025c09880990466014408680d3064a00142bb844d089610b403440a7800200ac05383a102c1029e12d853b03ba17745ea83190062029c04d86f106a601e41134161805614ec191837f0706057c267852482bf1afc03d83c4824f1d9420240bf8a921ac418c405f824e08d42f08255039611d40ba80be805700ac000815f0c8213b43dd805e82bf000401586ef02c204c40af41618002058411e83f501a6042a0b0c0010dde00ac0afc835018713b43dd80c282b708f438c405f8dde030a015c05f00560d5202fc0010bba017c2de80010dde00ac36184cb02b6168c1d6813b024f072c12a812680bf00ac1aa805e82b700ac01c405f875a000401586ef0d86017c1f287ee8277164432f845d0c6a1dc4354405f80021bbc36185dd00be08f4036c57b021d017e19087ee807313b41df402b80021bbc01c802b0b7a1022015c03900021bbc01585bf081100ae01c80010dde10241c082b305761bc401c84e90056047c40d40398002096c02f8039065a0ccc25f85150a3201b427c4127908216d42f0406d902602fc08a8161044d00e6000803904b6017c2df8325000a0acc15d82fd00da1d6c0b0836880db00e402f8001097612541c585830a321ddc27c405f800200e412d84c709d20c0c18783090b7a0c94002812708961d6c244848d02c21f6402f837d06ce146c11d806c80bf131c18f84c103da017a093c039061219f41d084bb063e0f94061c7ef0db102fe0df81951026044c07640a789d20acc15d86f106d205840a3820b02f6046c420403f814e082a01cc0010bba13e2015c4c70a060d8c26040018056049401584ed000200fc24284cf043213a42048123023e0d8c1f98205078a070c41587e10596177a015c4ed058a000401f8485099e11e410c84c70056090405f8127027605840fc8117023a00e41b382bb10420c4c1d0837f177e13cc3228107018500e611480390382054c5df8c3a8277049c276802b043204843e6412789d20b1400084ed007e02fc0158241090a133c23c821905a221fc090820702be16ac37881ff074213cc32280c38c1a1ae433a854e817f00ac12084ed058a000401f848508f2086426384e9022e048423587cd02c210fc0fc80bf09820d9c15d80c3074203e632286d88187133c18a8bd506660f941d68590817f22bc453839b100500ae01f8001098e13a40618161087e00ac281836304de0fcc26081cf0796056c3ef402b89d20b1400084ed007e00ac10c80c310fe058424284cf08f203e41b2836708be0a6415d88210146046c18983a106fe00d45df84f3020e182c2a3813b0cea02fa07cc4e9058a0004276803f0056030c10c887f087e121423c80f9040a12e414584c706222084159863681f3131c0fe80390a1609240a98bd5063d00ae000802b06c60fcc1e587f080570b1401f848909d213b40008219018600ac43f843f064a) (q (ReplayFast.packedGroup 6 0x1de20afc32302bd073e39f874c808b01140568870836f073c0db8916840f140c39441fd855a0aac3be41eb94162b1c0f08a7c83b70f3c4ad41d194da0b9c53141cf8f8a02dc41941b78fa2248a0d9ca7f016a27da02ec8a3006e01744cf41a7834e10d421b8ae2834f29e42198a84834b2b2c50781e11501066e1be85d483330de44a38af105ce2b820c5cae3150a10dc57d416787d20fc4334403986c600e414b83c480ab179c20d863680730d8c3704033875a1a6c019802709da085c09986b314ad00ce2768217006601541fb866302ce002c01c802709a213bc30285950c060c9c20784db039e187a01cc055064200e2019c02709da00ca0b3c05502ce009c27682170065059e11f812b87ee0c841bb405589da085c013805502ce04cc0958a5682cf059c02a830b0ee9059e0b38055004e13e426884ef0c0a165430f86030b36052c3c681eb015609ca02ac05509a20a2c2c84167804e134427786050b2a059c0c5802709a213bc302859502ce015432c861e80ab009c3f583e500a9059e0b382a30d69059e11f802709da085c0cd816707ee01cc0cc419b804e134461383e500aa0ad20ccc0a51421063e17189468317188432e416f8236307408a833c82cf0c2c3ab414b8a021f02095c66f02561d7209fc261119504b600a86f6824f03fc1c1809c81f308ec26a406b80d6221a067c06b0259030e1f483d280e7307438b405589ea18142ca85e5081a015430b403180620b1a037c2a90c2d00ce1dd8af480571234014c3d107b5009e0fe80730642049c01580270bba01cc1ce8431098e00042768211005208fc1fb80c300de090c13488a5006501be039802b08ea0b5401440338aee00ca027c505118900ce5638475030215640194029800200ac01385dd073a00a4134824309da08440278559031e266c563806303162a54218806f14ea069c197833f158a208c561406f800200ac01385dd073a00a4134824309da08440278559031e266c5638163002e0c8c1978ac4809f000401580270bba0e74014826900e611d40fe824309da08445638859064a2b14037804f065e266a037cac705760cac56040339546052c381806f14ea04d45ba4029805608dc282802700e6131c23a81fd018600a4027819b02ea0d9c01e803306320c5c15981d10ae100a600081fd0056030c03980270bba003415d80a900660c64014813309da000410886b313de27040578a52806700ac11b80330a0a01cc263857707ca0e841b88632818700ac23a8027092100ce0158475092e009e015839d00e600042768033004e08fc1fb80c30a060c9410a8005040209a2061c4751731009e019802b08ea009c11d81bf0e06003c027853c804f00cc0fe802b08ea0e7416e800109da08441218269004e123456780c30ec2058c54a8017064611a456240c3959e0d4c53a8ac1084611fa013c001006600ac1ce826900e611d40fe824309da0844551833b0862060416e80270a320ef423c843f0742030c2fc87510326266c09a813d00c22dd453a40c3801e0aec3a88c750665009e5518181032a06743b08027085a29d2019c073005614141a188c5005607f4039800109da0844061848d06b604fc18187ff060a2124118818d02ea00cc1b380cf065900ce01980cf983a04cc1bd40c3846e11d40ce8c75009e009c006813301521caa039c1fd0056030c4278015019e01cc27683bb054d030e06180cf88e200ac0b381b3019e11e41ce80730bba03e4121864507de0f5435c40f9805601cc2ee839d09da06dc0b3887d0002033c3e1832501a211e4108816f048203e20b7c23f09da08bc0c683bb15ce2bbc19789a0827f1d840b1813f0461059e01580730add052e3b08194819f01cc178802a80e700ac00084ed06d206dc0398663029611c40fe800109da08440b7802b047e1e7424687a7109e131423a8487019e0e2c0bf8199053604140b3838d17420c241034167897612f4257808b024604841e6414b805601cc3d3800103fa213c00a832309da0844331816708e20b740638b6106122b7c5738af707ce29fa039c02b000213b41b4812703fa00ac0db823f00e621f424681db091e0f941fa8471064a00ac1ce843109da000410881fd05ba06941218269069a10fc562830306120d245618ac1051e108c0a541a586b6034418187ff08122b9c51e8ad515e60f3c21186ce80e700ac1ce81fd036e069423c841d07ea01cc1fd8274887f090c32285ef07dd1076238841c885b223c49d41a588ea08fc00084ed0422060400081950ec21fd422787ff060a11c40d2441d8c821faa1c5c26501b506de0db800109da085c23883bb0dbd06de000838b0055036e11b8015001a036c30941a595ee2aac56a8943034a06da20cc71b0e49101625587ca86b71ebc227876104610d3600082430e75072612f81310bd608cc08f834c805707f401581c904e10d3624583dc84e30a2c26784710b2107a623888350fd5075e1ad861c83930c84093416f896a054c5d0838c80570e741d681d7001607f4015865504e21b640f484d109e618142d081c902de1a22138c681029e1d3a0f4c0010d3500ae1ce802a81a711cc2628b80805711c4015407381a61f9c1e5402b83ae002c0fe8001005609a412186d900e6000427682110c8a16b456484790c061fd42cd815503d21a6a039c6d903ae002c01582430c8a) (ReplayFast.packedGroup 6 0x6cc05689cb070a045c53a804900c621944338a83017e027407e80ff0aed032e03b804d14ed02fe54281a7017d03263f983ba80bb009408a8a48809301dc53b804d126e012417c8a8280930124071899500ee29dc0268937003a29cc07b8c410ea50126541807714ee013449b8a73132a018c0128a4900ba0be42d3862f0aa2150c024813304d606f202ec2dd14e601dc53b899506a200945248937003a032408c82ff02fa045c02e81a314e9032649b80251492026e08a81b280ef0cd44ca4069822a27da032cbd513950096012893700ca272c05c8a7f049629dc021830f14fa0cd45df899480cb00945ea8936804b04a401a80b7017a1c844e58a7f00f2009403280a908fa155c2c382d914ee29ec181832b14f901960128035025202f453f8273016e272c39080790196019404e83850f9229dc04d853b005a01a2032c1210ff201e401a87e314ee192c054876303b216cc10183cb0992019440e864d00d32654198832914f50196071812114ea28ec0be8a8100ca04a41c18077132a0434198823f019201a453d407786de038c0908a7514f201941cc80c9019e0a34011812114ea019407382cf00ee153401d4077826a005c1468a75025211541f582b100ee108421183290bee10ec53d8a73050e31da073cbf117ee068c2fb8a72819700d4094811b0e41009601a81290e420194065899502ee07ec0e581cd14ea046c51d80e702fe00945384177806a04a405b89cb183a1c82065c035025209cc05b89cb0e42019460e811b1476048453a802d150201e40ec81cb039a026c07180cf019329c40d682210192088406582530ada100a067ca7502ee06040c680cf14e509de218802708c109ce091872084bb023c318425586ae0f141d4424f8e92146a04ac651012a1cb211ac4bb097a022a0f8c2dd05b105d623a889e808b01140ba41d183e20742111c769067907c60f882eb05ca24c20f8ca6105f224ba048c3c30811010625b86dc800f004400b85050082058c5f4800702fe024209cc1cb03e204e20ffc2370f4e138c0b2813883a3074449a41e985321d7a017c02f187101b61fb806d0b45077601387f6836306c417082f5125d07561f481dc8393075416940bb822e04643f940b38e1602ec059870701722462059c0bb016624320dcc3a70d8906c652c82eb125906a6052869a833f271449880ad13e105f653c834b1501030e20780c282f30b5c5af838882eb00244418189139905ce29d829482c30d6426c8400829b058440c412d895a201a053c12d09e101be037803f06720bc2037c06f05e220d40a783f10c7a131c1f284fa80df04ac00081e905e2195c0b380a7074213d43cb8605011a1794037412b800a00ca037c06f0b7900e61f980388213109c5cd40bf83620f5a03acbbf17aa041a002c005021202fc12e80750262204a03ac005004e042405f866b029a09740ec80e309da1404135817b0392047c09187d90f760eec519863b148e2c2c5508075035230da05fc005021213b409581bf04be02fa084c12b02120cec0b9816d0f7e11e42144005804e001436c412d8636181430182a90f8d0016096812b08ea06fc0ba87c105ee0c940028241182a2d320bacc190c0a1b141f6842a82e700fc369412d86761fda095c03f09f102fe11e83fc80c3053c346403f8cc6018419080c7055a02fc03087430e260af40b284bd007e16a205fc061057a04ac01387130e8612f4257812d0c8202fa096c4c5025a0a6a030c3ad09da018410c802702f904e60e588c9045904ae1d68175004e13b4190812b077e0d8c1f985bf014e177c11180f9013504ae15584f481f30fcc06f8038817f0d7c61340618cc60184190812b017e0b1c1d980f8817f04ac03082ad017e04e413b827b08e6031c3a181730af6194c03c8874817f04e409582ad0e26031c3a180bf02ca12f4257857b04fe082c4318874827304ac071802709da0eec3dd826b018e1d0c0b28abd152215ec2a089ae8257018419081e8817f1c4c3a182c480c30eb403040a7814e16fc2ef8297017d01860bc823d025601840df82ad02f2114c03084e704ba198c3a181650272031c389827f0af61dec25e8875041505e6331802700c205d40bc84ed02fb0efc57a417988e6131413b827d10b20c94002851b07ca1fb209cc25d02ca04e20bac027106a0a3a09cc24f0e2501863318061060a0ab409c82ad09da05d40bd83bf00a609ca0bac23504aa305c420406180c20ab4229825d0cd604641194061855a018409cc4770476067407c8175095e160c417406189da0ab40308179076e04e20bcc23504aa0a02030c2ad00c2072c11a82550bc221040f8811b041612bc1c6864302f105ce0ff83de82731d0c0be813880c311cc27683c104d61d0c0be80610c9e0e3a09cc26b00a6018604e80270a8a18e400489cf13a204e40cf80610372162c5ff879702e505d62f0817504aa072c0b282a281f31d0c07c42c78cc60b1a156c2ad00660b54182c23d02550b5616a841c85e3009c45b42d5855a0fd4019850301a50b1e24387be8577160c06342b590da1812156c0270cc61f5c19d8c268557181c3bf860510da19a2153c18913390a8e464871e83e317fc0f8403f89ce00fa147c28f0fd90a6e2d48894851f13341d8427591121e2201fc267007d09ce2a2868884d3137426c8738848709e443b4231855e)))) (q (q (ReplayFast.packedGroup 6 0xd2c1a083fb008e02fc56e8573027204840a6810a8273236400186d102722a240fa8445005904e60aa875b0217307408a89e5016e298205fc04705ba0d1c1a0805700b20bfc05f8ae515a60a742c38023114210c4012803b0a962f3c0a340bf85fe0b7400183470682015c02c81390862110c21e8447104623945888a8b005a008c0ec886b0075011e1a58341069e02fa000c34b06820d3c0008047017f202c4118b2a808f0004023834f017e09ac0c0810b175626c40c481c1157d042e05f834f13da02dc08a8a6e817f09ac1a5834f030204540af8303024202fc085415f80060d1c1a5834f07f6057c57680cf11de05ee422857482bf0d2c1a78181049a057c0c189aa82bf0d3c1a5824d04d606040c4810b83822ad2023c001069e28d41a5834f14420d1c0d78a2a80030d1c1a583fb18ae0004023810b144a208c50e410b821628040d78a0282170604085834502b706244c4857b14260c0c514814985ea1af2085c181035e034e0c18189130d011e0008c5700060d1c1a583fb02b6057c069804702162a92023c1810292011c0bd40d3822a04840694149829206bc2324149822a06040288121002205bc0a48a4c82df0c0c169415f95be208c573415b98ae0d1c0ad815d1572048408a85fb160d05761a5834710462c7c559815d031226a20aec1810305056e0008c57068e0d2c08a815b02ba04843688aaf15fe09b452f415d860610f416b415b822a000c1a3815b02ba0c0c16c824d0196110c426866682bb000c135815f02b9056e001826b068e05bc0ad815f8006057c0fa875a829309b40a48afe82b709ac09083030216110c169826d02b6093445c856a82df000c135815d824205740afc15b09ee085a0aec3fb029b1e24243414984da06040c481831349000662b834706960d0402c814900020534001858702722b92000c05700b2000455b8121160a04541368a668003000455d8121161209b408a8a6a800300040a6cab102422c04136811514c10006218826b0006111c221843d0b0a093416e814d004600ec2a58551179e119c000815b04ee2bc20adc213005900060ec815d151e0004230414d955a048457e811504da296a0a4ca05145a288c50d8a2f0b0e10c422389f9028e2f3c2a5857f0b0a28520a3c13702b104e62c382db11ca00542b580a882170c0c12682d3154e225c00a857480ef08f412b80d100ee042c08685f710e503e613c813281cb00041d684f481a72b14527826d154d02ce2718138814b024c362406d823e04743f94031839e067a016c08501961302006c4fd00da00b41d586bd07c600c4084800d043e02940e286330d9a1b54369808f0c3e0d842058552814b01b401683ab0d7a00342ef85bf05660292016c02d0166023427e869b038a187c366859306c2166c2e9835d0c3610441fd82410fe61b62016c0d3001a00b406984fd011e06a44dc40d3801a18ca059c00d0a7601b4052c3f30b1a0d8c2ef80f902bd01b627e80618d360a2c2dc86c4805b13f4054811503f20392006c00d03720fdc3d88bd5041213f411e83f700e606ac3ec800d07561af4084847509f10036006802d07ee04240f880d2805b1b1427f84fd04a200c411e835907da00b430c81c50b9205a434e81490ba608241cf89fb086e28ca018c4d909ba1a72016c3ed0a65003610484fd02de205c030800d0f820264036400d80c2003427e816f0412080c01685fd0582285a016c01109fa05bc1288b8b095e0294358802d006102960598bbf009a262c0ad8a1706620ca45124061801a13f40b78203039a01842a4804d0165018610484fd02de205c1288169043e1f04036808d171612cc25780610d7a0534005817b028d018605280610db5073600684fd02de080c0e687cf0de5073604f803d0165003627e816f04a20824009800d002a175c0628a17039a17f20b7c0a9062205ba10fc4fd0d3505260428121023630740658073045a05241f286930c2a1a5a0b7c00d02dd082627e81a8840713e429e8bbf0206087c16441f98afa02a2018c81d0cda00c42a481f907bd07ee5df819c83e3010c10f40a5814a0b341d581f1143a30744f3417382e60b4a0ebc11710ed073601e866c837b08dc2aa811f104d06ce5e486a68363024c12e40fd836203f20d6c3e903ad032e04180ca834f133c134418d8a06001c3ac418b82fa083c0c54161881e05820c5c0330dae0a4c257871282fb0e4c3d3823b08ee04d4427817d031609240bb876683170e4c1d787be82fb1efc3d3820108ee0e3410a84b5103e0ebc0bbc00d037e08ec40980db0ad21c4209ac3550bb904a62718b9a81fb298c52e82e3126903de047867280db08f403640e784ae098401940cf819e0d1c1a78b22819f2c841a48b2e819707bc05440ab8156247205fca6504da2c0a04dc1cb054501de12b873080cb0844032406b834e2212034c78f059a1b02032c02500ca1e3a031c78f00fe018a032c4390315018e3a08acc8033047c11a801880bb14e4035858880931c9c2044025804a292402e89370136012453e80251492046408a8a8113ee018c181839b14f1018e024835514f901760248a7d0af2019453f8025149202bc034404980922efc02480251492017410489ca80bb00945248937015a01a2024c07714ee01740658937036616144ca80251492046454080cb00ba27dc03b8a77126e) (ReplayFast.packedGroup 6 0x640e0407b88e60e3c184873680c7018c034c00d0c21018e00c804708e6125c24986e906121eb4243401988ee0f7c257801900ca2e2c1d08665019d006603286a70e2a12d4430801900c6059c034808d0c1d01a623b80dd0032018c0c584b510c212f425d810909c601a43f9849f0242022c11480c680d301a420982d70daa0aec09986bd059a03a431940698fca021c07080890bc61cf2031c37504dd015e3e486cc80a30a2c3628359012612745e4402f81ba01a200cc065005e0144204850300ae00642db4057807e00bc20480dd0a0601943d381250246020423b84c50726059402b85c50415015e27582110cf2018a017c06500a21ee400cc1230f4e11dc38a838f187210540178583020a0062028c06508ee146411f80570e2a0e3c25d84af00f601442c1802b0325014623b87150a32198c1c784bb00f6105416d807d047e020420380bf009a037401980510d060c8410881990edd01460b38477071e0aa4331805080f720ac024406580ca01ec040c4bd0e2901ee11b850c80cb11dc1ef84af00ca035428284c5082612ec25e80e7028204d438f884f01be026c03d80810216037419080c909ae08440d2809513b904d606e809b0065039e20a841301aa12f40328237095e12ec28287a701ba13140a080e7101a082c01981d30dad039e01f80e717161b5a073c477071e0afc36282a9076e07fc1d0863302a2071434d40d5897a019438f810b01aa213c2294065897a104c2578505098a19e4209810b090e12bc06e84770f26098407381d300c9042e06e81bd01a700cc34186d680a30374341803300a2034a05fc4e7017d041e203878881bb05f406e823b08ee13143d38701109e096c0bb824e81bb06fc11d847701ba1e9c0ca825702fd037611d8813026a213c1ba85dd0f7e0dac09d81190521032611b850507f221ba034c0330dad01461d086a50dad011e04f8713095e011c1d08b8b0f75011e05580470066031c154839d013e0a2c34180d2808f031c1548473013e140428e84c500d2042c26f864917161a441d08309057a097c06485cf00a2101c08f81190ac6011c00883f9020e023436283730ba214bc0d94047808e037414f410b818e0e7405582a9013e0a2c3dd803f01a71e3c34f86cb038a0582034c39d0156027c23982dd02f21a441d183b705ba085457a8adf004e01a2067c28b0d8a1a9c049830c8157139c23980ab044e02fe1338274815711cc3aa839d02c9027e1908473013d029e01881b703a20be417280ab1221027e39a84730b8a027a022c0450d11027e12f80c7057211cc04f82b7057e140426283cd0dc6048c5d18713082e00641c383850ac60dea04fc8c30dc501f628b83df0cc6105c0b2407995b2063c570405b8176097c409405582860db40bf40118f0a004402a40598be61cca02ac76b00aa1e0c5cd86c517360a2c30a86a70b72005c397405788e6051202ac4df0f05011e23984c50d32002c1fc8259095e1f52010c29f023e1702008c0050042004401f8780802300440a786ed073a01bc3a5814b084a0abc3a34011804e053c037801102960a2c45b40218066005e13184e711a10046178840d05a2133c0534003812616ba000c0010042011c02b848d00b20d2c1fd8347002206bc00b800303ee20b4054400386960fec1a38011035e060400b883903060154001805b03ea1b44016405b87f6000c1a58347002206bc00b81811072060c02a805b08a200b40f9814c80b70d2c1fd83470da2004202ac7d311020614449401783022a940c182a68023004456d87ff06062b440a48aea8023000c03e801100f2278c08a80b714bd0046001807d155e23540c0812115fe004400b811b019604540548a4314be07640fa81f7150e02dc02d89e3153a2e14260818916d6269c2ae83c8802f000c03e818102422bfc46a80030236032c08a80a91486297c0ec81f503ee2a1c05b805b13c62a741bf85c680230484001807d11aa005c008809f06ce032c05480550299027e001807d0022045452f80b7013e278a03ec30302de00543da857480b30d1c0ae8ab900b227ac05b811514d101660c08189175626b202bc34f0696008402383fb068e000c02b88230042011c02c818107f60d3c1a583470006015c0c189ab030e2a7a02cc3fb069e0d2c1a3800300ae060441c40578ac22bb406788ef060605ea023c021068e0d2c1a78047145628d40d78a20808f00841a38047144a06041fd8345068e12340ad8a02808f00841a5804700ae123450040578302034a023c5870042015c02c81810862111c023801f00fa27ec0ab803b0a962f3c0f3815910a227fa03ec1af0041011e0c081af13722eac4c5848d0312281a010c34706960d041a7805700b200845168a231462286c14e8047136e161c03e8023142a0bfc1c282c280fb28bc40880030862110c21e844700fa27e40a38bcf0a9600ec17a87e31429011e1a0834f14620d2c50d83471446015c02c801f0b0e10c422389f9049a051c16e888a8043011c1a58341164a0d1c598829d069e2cf45778057049a161c45082dd0862110c21e8a8d11e6000c01681d90041011e00183470682011c05f824d05b20b4c4058ae511ca110c21e856b005902fe023834b06820d3c1fd8add165615cc05f86d111b2000c01684f7042902fe46c800303ea07cc0f781f70b76053436885a4808f)) (q (ReplayFast.packedGroup 6 0x5e00880bd0001004600b8011037a17740694017802e00bc04f84df0081005e00b8047004200a428a85f300fd0086008849700420702014c683008100461ce8265005208dc032801101de022402780d10766070c25981cb045e0f6c0b684790d0601ec002840f034e01bc2f6846e802300a411b8265008a0d54008848d00560f74259850c8023004411b847504ca0f941ce8493032a11e40b680590fe6014a02cc479073a14b45cd805380f6103c2cc404584ca00a4008802f079a101c1fc402984ca01143f9802909be04fc1498059041d00a6132848d00520f74259811f0a6a0702022c0470081000602484df0526083c12f804909be0034000829304860e745cd82d90d7a14042b38043008a00ac13e819b070201e2022c4df17360d5441440018092021c02480bb001a030426f85010c920004036805b04be159c022848b091a01741fc80750092137c1ce850100a6088c189809b0595014e26f8019073a140405187e3103a0b2a022c00d113202ec1198829013a014c2bc804480a3014435340c18092030420387f28183012426f825f03a502d618e86cc812f065c45d4005800a1e2a045c005016901ee002878e80830014020406f800a0ea2031c0050949012600286d6807f0014347403988b21af2019c0d70d99009e1b186cc800b00fc03180050066009c1d68039099e13bc302886d0cf500ce01c80050cde009c15a8c18800b009c03180390f1a306430285d9000a13e423a80330092022c1fa86c50d9a025c0d64033804e00e43c68c190c0a00cc0e5842b051601ec1ec400580c6009c01c878d0d4e306430286030b422d1c002806f0eba0304145406f80c600e40ee878c80c709c4031806f029613e205ec267020d02362de86cc811702f43e040398256023401c806f047e022a061c3910d990306112879b01820fec1e38056807304ac072860706021654061841f09da1dfc36680390365030e005806e811b1b3407286070efd00e6061800b0d4e0234020802704e204ac07285bd0c0a0aa42f285a10c2e1c240e380c10071030e03780f6807300e42de40bd8a1208f40df819d177e142411e81bf032a2f0c13581df02a606d409b80bd17c2215460840bd8a0609e43a440b587c20f341ed878f07f611e4061408b88ea022a053c925079e252a02ac19b0d7900060008054814700040f6402d800200b204dc0010541025600081c881170004103408980021f0a03fc001043501f6000866680f300042bb40678002203a02fc0010b99017600085628093000434c403b80021baa011c001091d007e35e817300f1004627d80018022000403e84c50a26130c28781fb0081004643d84c3000a0862000c05d003e008c25384a30076114416e800107f6144426184c70952017c024851d04e20f6c033878f04aa11e41e280c300210126255805f000200ec251812304160122033c001080e0c9202fc1250001017608f800080930004011807d0956144c26184c70a1a04640928123050a012445a8805072e0eec45f4049898604ac03f403b800212ac092803b027a047c076403b80fa144c2878195098a130c26382710081008e0118001094612ac02481250f321eac04487a10416078434d4023803e012404a830305fa017401180b51011008e0248095003e0c0c17e805d00fa008c05a87fc8047008c000801f024a0b74033803b0aa2012404a801f06060bf402e805f011301f4287887f0925017e2a1800100be21a429c8119106d017e25584a30416150c03381a1037609ac05a82131001017603e8001119a226c47d857f0aa204942a188bf0a72046442940498246000200fc3a5003e1ed43db401f803e01243da8c331199012626384c509861af413881fc806f0934024401f8d7a131426382c101d60ba2000c8790002026c26284c705821af404580888003130c26383bb074a00dc00082dd013601f426284c711f2226c45f88dd00ce068c1a5852b0a960c54062803b00ba007c1cd88530a9204543ee40378136048402f40018136000401b805f822e0e9440a80b110a500de04a82fd0986131c01b87bb119900de26284c3098e00dc47d851f055e1b1201bc001006e01f402f87fd072a226a02fc09b006e128c1e684a905ba1444262857f0aa2119c13b85870722108c04b4037898e130c3dd88f8800301f404a82fd01360484000889d119e23f4460857f0aa2150c29c811510ad000604a809b014e000408a88428003025404d807d014e028c16e80bd0046017c44d806703462094000803680bf017c08a885a80bf026c03e82dd00be045441e405f8afe15442338277098a130c263805f0462118a05ec2fd022a211a053c2fd014e02f446640a780fa02f444d88fb0afe04842a88831117d026e26184c7074a0eec3db409580fa0cda045c2fb05e6234a044c8cd05ea23ea03ec07d000a1ea203ec4c3098a21f4020407b86c608e2031c0ab025500be01784e7025500be03184df09ce00ba031c06309be1e2a031c07b09be1b2c0e280630516137c272878f0816132415788b280f7137c273869e805f00bc023406389be1eea00cc07d0032018c0068663008e01ea031c6bd00c611cc102866305b20d540cc4063811201f4006847300c60834102808b0cc60b64262856307020d540cd408b82a6306c0c6408980fa021e1dc800c8103029c35e407d80c6) (q (ReplayFast.packedGroup 6 0x640164001801e00340048001003200143c6800b0d8a0094005847b0516000c31285f50482091435381cb005d001600c8005001e19ba002c00500021b62002c00b0d8a212c23d84d30c4a149c12280170862002412080050d4d003e00586c500160a2c0068025055e170c5bf4005846e0012005c001003e0d54004803900160084007801d002201541c2801302460202009c039003a008402a838500ae046c0404011804e00ac126803700c5003e0058119001d002e048804b0022002401c801d00962e8c04885850026002c593804712a9004e59f896100a22cb2008c01100262cfa008c0110027010c03240119636013c0218960801f00a41fb805701e203d4079810e800b0124002400d80720022005c059008a2572004c00d0009001e01a86c4800b006c0118005001202a408a8c1d024600d40458001001e002c03d80330cb6001c4e0400b801e002405481150242048c04580011596295401e800701b6002a007c0090152004c045816b002a0b6c000848700d5001600480a90106022c0908c1d0236000403a86d9000a00fc3fc808f0c56091c01840058116001456640098012008c01a806080130024008801909f200640a980230f82010416085fd127a003c09387a2801f282449e80ad13a900265ea80230af2003c5df824b00760294004833513a900ee01a80428023008c01d80350086022c011803b006a01341c2838300210136014872a8077027401481b100762702025c3ff0db101260598048800f001c0f440418592012201fc0070d2900f600384188077001c359403989c6012201ac3b5009100c6003862c805b001c3ae4029800e04ca012c3a1003b2e2c024400f8092003c4a080a10039003e0078a51004a2bbc05c8bd513b100960248043076a2f5405289d8801f003c00dc0a10091003e0038bbf17aa0454021803d009a2764505800f00362b4c057807115de0c1c0998add02c6065c1468025158e07ac066401d800e012445480350052294409980e3005a267c00e864702d20094018800700920704164811501fe120a018c99f15520684036853e805b001c099810301f6040438b8482805300d405b88e1183a2762011c4ff009100865d18c030119007e024812900920ed427f800d841e001e024800701260fb400683a10c11001e362801f000e00842c1401f8a7a005e00b8048800f012400683b50086012400683b50042001c25784e109ee08040088515071213e2008c005003d001e02480070476005a003c049052600341da80110a2a001c13f86e2800f01240068011076a0d54024802b052600341da8021041a001c011803f0236048c016804b054a04ba011c02b004600040484023809200341da829300420834003807d019602541c1802b0b8200c436c83ff00ca25840278b1a802301241068021001a0ed40148023002205cc01f40118092008c01c800d041a0a4c1da8021000e03e413f81730076019c008840508a212ec02f403b8ec201fc01d4039809200341068029076a00840118041023200e4046831f06ca04bc089804a807314ec0898057025e012a014cc1d010a0c7a011c049001a0ed41aa40078a0200a43f28007012204bc29b4021809200341da823d07ee008c1068073007213dc021813100420d54020c06f012a00fe020803f00a62c5a01fc077029200fc4a9404180b6011c02080591291016e02e895100b6255a029cb2900a6257a03bc94d142a02c452d406f82e2078c020821c8097012c032806f00f2052403b892680f32c441e78a3e80df011c02080a680cb01940238041129d01964ae81491629012e037804b009e01e2002c005009101760278051161d00e602483f700460a4c258831f013208f4096813105060a2408e81910219008e02483f7047a008c2ad800d076a010c0b880390b0a0192011c049004614241fb823d001a0e14437857b012d008e0248023001a0e141fb823d04fe0442011c049001a0ed43238b5f07ee08f428483850086080404d805d004618fc08e84a080bb01740448ae08137251c49f803900b900be3fc802f000207543c6408b8c8e0122044c04715b901a60348048810f094402440198032012203fc4bf0455018e013806280f70ffc3c8405d80ba011402c894080bb01744a34079948a2cfc1e78b3480ef25641e7895c80eb277c03a89d516be275c0228ba3121d01d601f82d913ad01be4b081db125101b64cf8189155101960f28059043900e6024803909c22e6c1aa40638056030a01cc04900c6001600280390da9018e1848b9b001a17a202ec05115e1016e16f86bc80b30b9435e405385c61af2028c2e70d79013e17786bc808f0be435e404585d61af2020c2ed0d7900fe17086bc805f0364366402b87e61b32014c5030d990086098807680230004373400580321b4a000c011000200a40028bd70e0a02fa002c0110002001410684e71716008423a8497017615e41d0839d00561acc0c985830aca03f435e8b9b00a100ae01081748053001400bc01909f100160148005002e053c01f4017804211d424984790052001400b80630d76005c05a4029802202ac00040218042005c36680110002139c014806f04ce022a014c0110002139c5c583a100a2008601080110002139c01588c70a021f040eb839d009204a435e82d900861acc0e8402180920044000820d0381) (ReplayFast.packedGroup 1 0x201a40038005085d00060008003010d000600086d4800b002c145400380160ee2000c001001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21492 : (runProg 6 (evenMask 217) (s21492,get4 s21492 0) p21492).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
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
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h18 h20 h26 h28 h30 h48 h64 h76 h79 h84 h90 h102 h107 h112 h116 h117 h120 h128
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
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
  have u82 := (R u18 Z864 18)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4161 u20 20) u48 48) u84 84) u112 112)
  have u5 := (R (R (R (R Z4163 u20 20) u48 48) u84 84) u112 112)
  have u12 := (R (R (R (R (R Z4761 u20 20) u48 48) u76 76) u84 84) u112 112)
  have u38 := (R (R (R (R (R Z5141 u20 20) u48 48) u84 84) u102 102) u112 112)
  have u43 := (R (R (R (R (R Z5158 u20 20) u48 48) u84 84) u107 107) u112 112)
  have u53 := (R (R (R (R (R Z5174 u20 20) u48 48) u84 84) u112 112) u117 117)
  have u54 := (R u62 (R u53 (R u38 Z2780 38) 53) 62)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s21492 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6194 u28 28),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1388,Z7241,Z1388,Z1388⟩,Z2415,Z3854⟩,⟨⟨(R u65 Z424 65),Z6466,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1654 u128 128),(R Z7594 u28 28),(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u53 Z2840 53),(R (R Z5059 u20 20) u84 84)⟩,⟨⟨Z692,Z6708,Z692,Z692⟩,⟨Z1848,Z7777,Z1848,Z1848⟩,(R u126 (R u121 Z3151 121) 126),Z5272⟩,⟨⟨Z1076,Z6900,Z1076,Z1076⟩,Z2173,Z3506,(R (R Z5817 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z6244,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1461,Z7277,Z1461,Z1461⟩,(R u18 Z2570 18),Z3880⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z6528 u116 116),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u65 Z1701 65),(R Z7683 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5101 u20 20) u84 84)⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z6760,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u53 Z1888 53),Z7820,(R u53 Z1888 53),(R u53 Z1888 53)⟩,Z3230,Z5435⟩,⟨⟨(R u7 Z1135 7),(R Z6997 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2242,Z3591,Z5978⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z6312 u28 28),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1553,(R Z7375 u116 116),Z1553,Z1553⟩,Z2655,Z4932⟩,⟨⟨Z599,Z6590,Z599,Z599⟩,⟨(R Z1759 u102 102),(R Z7733 u28 28),(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u121 Z2964 121),(R (R Z5136 u20 20) u84 84)⟩,⟨⟨(R u65 Z853 65),(R Z6843 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u7 Z1986 7),Z3325,Z5516⟩,⟨⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R Z7072 u28 28),(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,(R (R Z2294 u76 76) u112 112),Z3679,Z6030⟩⟩,⟨⟨⟨(R u7 Z337 7),Z6404,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u79 Z1591 79),Z7469,(R u79 Z1591 79),(R u79 Z1591 79)⟩,(R (R Z2691 u20 20) u56 56),(R (R Z4995 u48 48) u112 112)⟩,⟨⟨(R Z650 u69 69),(R Z6648 u116 116),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1821,(R (R Z7752 u28 28) u116 116),Z1821,Z1821⟩,(R u121 Z3046 121),Z5209⟩,⟨⟨Z958,(R Z6881 u116 116),Z958,Z958⟩,(R u57 (R u43 Z2095 43) 57),Z3386,(R (R Z5637 u48 48) u112 112)⟩,⟨⟨Z1358,(R Z7136 u28 28),Z1358,Z1358⟩,Z2346,Z3756,Z6108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6202,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1392,(R Z7249 u28 28),Z1392,Z1392⟩,(R (R (R Z2448 u103 103) u107 107) u112 112),Z3861⟩,⟨⟨(R u65 Z431 65),Z6480,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1658 u128 128),Z7613,(R Z1658 u128 128),(R Z1658 u128 128)⟩,(R u120 Z2907 120),(R (R (R (R Z5066 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨Z700,Z6720,Z700,Z700⟩,⟨Z1855,Z7787,Z1855,Z1855⟩,(R u126 Z3197 126),(R (R Z5292 u48 48) u112 112)⟩,⟨⟨(R u18 Z1088 18),Z6911,(R u18 Z1088 18),(R u18 Z1088 18)⟩,Z2183,Z3545,(R (R Z5838 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6260,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1485,(R Z7281 u116 116),Z1485,Z1485⟩,(R (R Z2608 u82 82) u116 116),(R (R Z4904 u20 20) u84 84)⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R Z6552 u28 28),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨Z1712,(R Z7692 u28 28),Z1712,Z1712⟩,(R u121 Z2952 121),(R (R Z5109 u20 20) u84 84)⟩,⟨⟨Z758,(R Z6777 u116 116),Z758,Z758⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z7825 u116 116),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,(R (R Z3234 u61 61) u64 64),Z5442⟩,⟨⟨(R u7 Z1143 7),Z7018,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u43 Z2250 43),Z3611,(R Z5992 u28 28)⟩⟩,⟨⟨⟨(R u38 Z267 38),Z6320,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1566,(R Z7413 u28 28),Z1566,Z1566⟩,Z2659,Z4953⟩,⟨⟨(R (R Z621 u5 5) u15 15),Z6602,(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R Z1764 u102 102),(R Z7737 u28 28),(R Z1764 u102 102),(R Z1764 u102 102)⟩,Z3018,(R (R Z5152 u20 20) u84 84)⟩,⟨⟨(R u26 (R u18 Z869 18) 26),Z6856,(R u26 (R u18 Z869 18) 26),(R u26 (R u18 Z869 18) 26)⟩,(R u7 Z1993 7),Z3341,(R (R Z5559 u48 48) u112 112)⟩,⟨⟨(R u57 Z1248 57),(R Z7080 u116 116),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2304,Z3707,Z6044⟩⟩,⟨⟨⟨(R u7 Z341 7),Z6414,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1601 u87 87),Z7475,(R Z1601 u87 87),(R Z1601 u87 87)⟩,(R u53 Z2735 53),(R (R Z5029 u48 48) u112 112)⟩,⟨⟨Z657,Z6660,Z657,Z657⟩,⟨Z1827,(R Z7756 u28 28),Z1827,Z1827⟩,(R u121 Z3059 121),Z5216⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z6888,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,(R u121 Z2126 121),Z3441,Z5666⟩,⟨⟨(R Z1363 u28 28),Z7158,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u62 (R u38 Z2356 38) 62),Z3799,(R Z6132 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6214,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z7255 u28 28) u116 116),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u57 (R u53 Z2524 53) 57),Z3868⟩,⟨⟨(R u12 Z453 12),Z6500,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u1 Z1677 1),(R Z7628 u116 116),(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R Z5072 u20 20) u84 84)⟩,⟨⟨Z704,Z6741,Z704,Z704⟩,⟨(R Z1865 u116 116),Z7803,(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R u126 Z3205 126),Z5301⟩,⟨⟨Z1118,Z6939,Z1118,Z1118⟩,Z2188,Z3550,(R (R Z5846 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6276,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1498,Z7286,Z1498,Z1498⟩,Z2613,(R (R Z4911 u20 20) u84 84)⟩,⟨⟨(R u12 Z551 12),(R Z6568 u28 28),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1736,Z7713,Z1736,Z1736⟩,(R u121 Z2956 121),(R (R Z5119 u20 20) u84 84)⟩,⟨⟨(R u79 Z787 79),Z6788,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u38 Z1931 38),Z7833,(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R Z3259 u128 128),Z5483⟩,⟨⟨(R u7 Z1149 7),Z7033,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u12 Z2258 12),Z3619,Z6004⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z6332,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R Z1578 u15 15),(R Z7448 u28 28),(R Z1578 u15 15),(R Z1578 u15 15)⟩,(R Z2663 u116 116),Z4964⟩,⟨⟨(R u79 Z628 79),Z6620,(R u79 Z628 79),(R u79 Z628 79)⟩,⟨Z1794,(R Z7742 u28 28),Z1794,Z1794⟩,(R u57 Z3022 57),(R (R Z5171 u20 20) u84 84)⟩,⟨⟨(R u26 (R u18 Z884 18) 26),(R Z6861 u116 116),(R u26 (R u18 Z884 18) 26),(R u26 (R u18 Z884 18) 26)⟩,Z2030,Z3357,(R (R Z5571 u48 48) u112 112)⟩,⟨⟨(R u121 Z1279 121),Z7124,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2313,Z3715,Z6068⟩⟩,⟨⟨⟨(R u1 Z389 1),Z6432,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7568 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R (R u53 Z2744 53) u54 54) u61 61),(R (R Z5037 u48 48) u112 112)⟩,⟨⟨Z679,Z6672,Z679,Z679⟩,⟨Z1832,(R (R Z7761 u28 28) u116 116),Z1832,Z1832⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),Z5237⟩,⟨⟨(R u53 Z1038 53),Z6892,(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2140,Z3456,(R (R Z5761 u48 48) u112 112)⟩,⟨⟨Z1372,Z7197,Z1372,Z1372⟩,(R u62 (R u38 Z2368 38) 62),Z3823,Z6160⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6224,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z7272,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R u121 Z2547 121),Z3876⟩,⟨⟨Z484,Z6512,Z484,Z484⟩,⟨(R u65 Z1694 65),(R Z7648 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z2940 57),(R (R Z5094 u20 20) u84 84)⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z6749,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R Z1870 u116 116),(R Z7813 u116 116),(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R u126 Z3209 126),Z5423⟩,⟨⟨Z1126,Z6988,Z1126,Z1126⟩,(R u43 Z2200 43),Z3570,Z5962⟩⟩,⟨⟨⟨(R u12 Z159 12),Z6300,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u126 Z1536 126),Z7303,(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2632,Z4927⟩,⟨⟨(R u12 Z559 12),Z6578,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1752,Z7719,Z1752,Z1752⟩,(R u121 Z2960 121),(R (R Z5126 u20 20) u84 84)⟩,⟨⟨(R u18 (R u1 Z817 1) 18),Z6818,(R u18 (R u1 Z817 1) 18),(R u18 (R u1 Z817 1) 18)⟩,⟨(R (R u38 Z1948 38) u54 54),Z7837,(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,Z3319,Z5501⟩,⟨⟨(R Z1206 u56 56),Z7049,(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R (R (R Z2290 u76 76) u107 107) u112 112),Z3649,Z6016⟩⟩,⟨⟨⟨(R u7 Z316 7),Z6340,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1583,Z7461,Z1583,Z1583⟩,Z2669,Z4981⟩,⟨⟨Z635,Z6634,Z635,Z635⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R Z7746 u28 28) u116 116),(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,(R u57 (R u43 Z3032 43) 57),(R (R (R (R Z5177 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z6869,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,(R u57 (R u43 Z2086 43) 57),Z3378,(R (R Z5625 u48 48) u112 112)⟩,⟨⟨Z1341,(R Z7132 u28 28),Z1341,Z1341⟩,Z2330,Z3735,Z6092⟩⟩,⟨⟨⟨(R u65 Z415 65),Z6452,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1638,(R Z7590 u28 28),Z1638,Z1638⟩,Z2825,Z5045⟩,⟨⟨Z684,Z6690,Z684,Z684⟩,⟨Z1837,(R Z7767 u28 28),Z1837,Z1837⟩,(R (R Z3118 u116 116) u128 128),Z5246⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z6896,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,(R Z2161 u58 58),Z3488,(R (R Z5772 u48 48) u112 112)⟩,⟨⟨Z1378,Z7222,Z1378,Z1378⟩,(R (R Z2396 u102 102) u112 112),Z3833,Z6184⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6196 u28 28),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1389,Z7242,Z1389,Z1389⟩,(R u43 Z2418 43),Z3858⟩,⟨⟨(R u65 Z427 65),Z6468,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1655 u128 128),(R (R Z7595 u28 28) u116 116),(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R Z2850 u56 56),(R (R Z5060 u20 20) u84 84)⟩,⟨⟨Z693,(R Z6712 u116 116),Z693,Z693⟩,⟨Z1849,Z7781,Z1849,Z1849⟩,(R u126 (R u121 Z3156 121) 126),Z5275⟩,⟨⟨(R u18 Z1077 18),Z6905,(R u18 Z1077 18),(R u18 Z1077 18)⟩,Z2175,Z3519,(R (R Z5821 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6248,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1469 u30 30) u61 61),Z7278,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u18 Z2576 18),Z3881⟩,⟨⟨Z493,Z6532,Z493,Z493⟩,⟨(R u65 Z1703 65),(R Z7688 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2949 121),(R (R Z5102 u20 20) u84 84)⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z6762 u116 116),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),Z7822,(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117)⟩,Z3231,(R (R Z5436 u48 48) u112 112)⟩,⟨⟨(R u7 Z1137 7),(R Z6998 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u43 Z2244 43),Z3608,Z5980⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),Z6314,(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1554,Z7377,Z1554,Z1554⟩,Z2656,Z4935⟩,⟨⟨Z605,Z6592,Z605,Z605⟩,⟨(R Z1760 u102 102),(R Z7734 u28 28),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z5137 u20 20) u84 84)⟩,⟨⟨(R u65 Z854 65),(R Z6844 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u7 Z1987 7),Z3326,Z5519⟩,⟨⟨Z1235,Z7075,Z1235,Z1235⟩,Z2295,Z3689,Z6032⟩⟩,⟨⟨⟨(R u7 Z338 7),Z6408,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1592,(R Z7472 u116 116),Z1592,Z1592⟩,(R (R Z2692 u20 20) u56 56),(R (R Z5014 u48 48) u112 112)⟩,⟨⟨Z652,Z6652,Z652,Z652⟩,⟨Z1822,(R Z7753 u28 28),Z1822,Z1822⟩,(R u121 Z3048 121),Z5212⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z6884,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,(R u121 Z2115 121),Z3388,Z5646⟩,⟨⟨Z1359,Z7152,Z1359,Z1359⟩,Z2347,Z3763,Z6112⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z6204,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1393,(R Z7252 u28 28),Z1393,Z1393⟩,(R u57 Z2509 57),Z3863⟩,⟨⟨Z436,Z6484,Z436,Z436⟩,⟨Z1659,Z7618,Z1659,Z1659⟩,(R u120 Z2908 120),(R (R Z5067 u20 20) u84 84)⟩,⟨⟨Z701,Z6731,Z701,Z701⟩,⟨Z1857,(R Z7792 u116 116),Z1857,Z1857⟩,(R u126 Z3198 126),(R (R Z5296 u48 48) u112 112)⟩,⟨⟨Z1104,Z6913,Z1104,Z1104⟩,Z2185,Z3546,(R (R Z5841 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6264,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1495,Z7282,Z1495,Z1495⟩,(R (R Z2610 u82 82) u116 116),(R (R Z4906 u20 20) u84 84)⟩,⟨⟨(R u12 Z547 12),(R Z6554 u28 28),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u38 Z1723 38),(R Z7693 u28 28),(R u38 Z1723 38),(R u38 Z1723 38)⟩,(R u121 Z2953 121),(R (R Z5110 u20 20) u84 84)⟩,⟨⟨(R u12 Z770 12),(R Z6783 u28 28),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u38 Z1925 38),Z7826,(R u38 Z1925 38),(R u38 Z1925 38)⟩,(R (R Z3235 u61 61) u64 64),Z5467⟩,⟨⟨(R u7 Z1145 7),Z7021,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u43 (R u12 Z2251 12) 43),Z3613,Z5994⟩⟩,⟨⟨⟨(R Z268 u5 5),Z6324,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1568,(R Z7445 u28 28),Z1568,Z1568⟩,(R Z2660 u116 116),Z4958⟩,⟨⟨(R (R Z623 u5 5) u15 15),Z6608,(R (R Z623 u5 5) u15 15),(R (R Z623 u5 5) u15 15)⟩,⟨Z1765,(R Z7738 u28 28),Z1765,Z1765⟩,(R u57 Z3019 57),(R (R Z5155 u20 20) u84 84)⟩,⟨⟨(R u26 (R u18 Z873 18) 26),Z6857,(R u26 (R u18 Z873 18) 26),(R u26 (R u18 Z873 18) 26)⟩,(R u7 Z1995 7),Z3351,Z5561⟩,⟨⟨(R u121 Z1274 121),(R Z7097 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2306,Z3708,Z6052⟩⟩,⟨⟨⟨(R u7 Z342 7),Z6416,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1606,Z7479,Z1606,Z1606⟩,(R u53 Z2738 53),Z5031⟩,⟨⟨Z663,Z6664,Z663,Z663⟩,⟨Z1828,(R (R Z7757 u28 28) u116 116),Z1828,Z1828⟩,(R Z3069 u107 107),Z5222⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z6889,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,(R u121 Z2128 121),Z3443,(R (R Z5680 u48 48) u112 112)⟩,⟨⟨(R Z1364 u28 28),Z7159,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u62 Z2358 62),Z3800,Z6136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6216,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1443 u76 76) u90 90),Z7266,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,(R u121 Z2535 121),Z3873⟩,⟨⟨(R u26 (R u12 Z456 12) 26),Z6506,(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨(R u1 Z1678 1),Z7639,(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R Z5088 u20 20) u84 84)⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z6743,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R Z1867 u116 116),(R Z7806 u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u126 Z3206 126),Z5302⟩,⟨⟨(R Z1123 u82 82),Z6942,(R Z1123 u82 82),(R Z1123 u82 82)⟩,(R u43 Z2194 43),Z3563,(R (R Z5852 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z87 u82 82),Z6284,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1499,(R Z7288 u116 116),Z1499,Z1499⟩,Z2619,(R (R (R (R Z4914 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨(R u12 Z553 12),Z6572,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1740,Z7714,Z1740,Z1740⟩,(R u121 Z2957 121),(R (R (R (R Z5120 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u112 112),Z6789,(R (R (R Z810 u72 72) u76 76) u112 112),(R (R (R Z810 u72 72) u76 76) u112 112)⟩,⟨(R u38 Z1933 38),Z7834,(R u38 Z1933 38),(R u38 Z1933 38)⟩,(R Z3260 u128 128),Z5487⟩,⟨⟨Z1182,Z7038,Z1182,Z1182⟩,(R u12 Z2262 12),Z3620,Z6008⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z6334,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R Z1579 u15 15),(R Z7449 u28 28),(R Z1579 u15 15),(R Z1579 u15 15)⟩,(R Z2664 u116 116),Z4965⟩,⟨⟨(R u79 Z629 79),(R Z6622 u116 116),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),(R Z7743 u28 28),(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,(R u57 Z3029 57),(R (R (R (R Z5172 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨(R (R u18 Z887 18) u20 20),Z6864,(R (R u18 Z887 18) u20 20),(R (R u18 Z887 18) u20 20)⟩,(R (R Z2055 u48 48) u56 56),Z3372,Z5580⟩,⟨⟨(R u121 Z1280 121),(R Z7128 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2316 u61 61),Z3716,Z6074⟩⟩,⟨⟨⟨(R u1 Z392 1),Z6440,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7578 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u126 (R u120 Z2809 120) 126),(R (R Z5040 u48 48) u112 112)⟩,⟨⟨Z680,Z6674,Z680,Z680⟩,⟨Z1833,(R Z7763 u28 28),Z1833,Z1833⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z5239⟩,⟨⟨(R Z1044 u5 5),Z6893,(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R Z2157 u58 58),Z3458,Z5767⟩,⟨⟨Z1373,Z7198,Z1373,Z1373⟩,(R u126 Z2380 126),Z3824,Z6168⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z6228 u116 116),Z35,Z35⟩,⟨Z1447,Z7273,Z1447,Z1447⟩,(R u121 Z2548 121),Z3877⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z6518,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u65 Z1695 65),(R Z7649 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z2941 57),(R (R (R (R Z5095 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z6754 u28 28),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1871,(R Z7815 u116 116),Z1871,Z1871⟩,(R (R u126 Z3210 126) u128 128),Z5426⟩,⟨⟨(R Z1127 u82 82),(R Z6992 u28 28),(R Z1127 u82 82),(R Z1127 u82 82)⟩,(R u43 Z2207 43),Z3572,Z5964⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z6304,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨(R u126 Z1541 126),(R Z7322 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2635,Z4929⟩,⟨⟨(R u12 Z561 12),Z6580,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1753,Z7723,Z1753,Z1753⟩,(R u121 Z2961 121),(R (R Z5128 u20 20) u84 84)⟩,⟨⟨(R u1 Z823 1),(R Z6839 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R u38 Z1949 38) u54 54),Z7839,(R (R u38 Z1949 38) u54 54),(R (R u38 Z1949 38) u54 54)⟩,Z3321,Z5502⟩,⟨⟨(R (R Z1207 u20 20) u56 56),(R Z7051 u116 116),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,(R (R (R Z2291 u76 76) u107 107) u112 112),Z3674,Z6020⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15),(R Z6342 u116 116),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15)⟩,⟨(R u79 Z1585 79),Z7463,(R u79 Z1585 79),(R u79 Z1585 79)⟩,Z2674,Z4983⟩,⟨⟨(R u79 Z637 79),Z6636,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),(R Z7748 u28 28),(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,(R u57 Z3033 57),(R (R Z5178 u20 20) u84 84)⟩,⟨⟨(R (R Z941 u3 3) u20 20),(R Z6872 u116 116),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,(R u57 Z2089 57),Z3382,Z5631⟩,⟨⟨Z1352,(R Z7133 u28 28),Z1352,Z1352⟩,Z2342,Z3738,Z6100⟩⟩,⟨⟨⟨(R u65 Z418 65),(R Z6456 u28 28),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1640,(R Z7591 u28 28),Z1640,Z1640⟩,(R u53 Z2836 53),Z5046⟩,⟨⟨Z689,(R Z6694 u116 116),Z689,Z689⟩,⟨Z1838,(R (R Z7768 u28 28) u116 116),Z1838,Z1838⟩,(R (R Z3119 u116 116) u128 128),Z5269⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z6897,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,(R Z2162 u58 58),Z3498,Z5774⟩,⟨⟨Z1379,Z7223,Z1379,Z1379⟩,Z2401,Z3835,Z6188⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6198,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1390,Z7243,Z1390,Z1390⟩,(R (R Z2425 u15 15) u48 48),Z3859⟩,⟨⟨(R u65 Z428 65),Z6472,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1656 u128 128),(R Z7596 u28 28),(R Z1656 u128 128),(R Z1656 u128 128)⟩,(R u120 Z2856 120),(R (R Z5063 u20 20) u84 84)⟩,⟨⟨Z696,Z6713,Z696,Z696⟩,⟨Z1851,Z7782,Z1851,Z1851⟩,(R u126 (R u121 Z3157 121) 126),Z5276⟩,⟨⟨Z1079,Z6906,Z1079,Z1079⟩,Z2177,Z3521,(R (R Z5822 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z6252,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R Z1470 u30 30) u61 61),Z7279,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R Z2581 u54 54) u58 58),Z3882⟩,⟨⟨(R u43 (R u12 Z503 12) 43),(R Z6536 u28 28),(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,⟨(R u65 Z1704 65),(R Z7690 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2950 121),(R (R Z5107 u20 20) u84 84)⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z6771,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),Z7823,(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117)⟩,(R (R Z3232 u61 61) u64 64),Z5438⟩,⟨⟨(R u7 Z1139 7),Z7002,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u43 Z2245 43),Z3609,Z5984⟩⟩,⟨⟨⟨Z247,Z6316,Z247,Z247⟩,⟨Z1557,(R Z7390 u116 116),Z1557,Z1557⟩,Z2657,Z4936⟩,⟨⟨Z609,(R Z6596 u116 116),Z609,Z609⟩,⟨(R Z1761 u102 102),(R Z7735 u28 28),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u126 (R u121 Z2996 121) 126),(R (R (R (R Z5150 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨(R u65 Z856 65),(R Z6845 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u7 Z1990 7),Z3333,Z5520⟩,⟨⟨(R u57 (R u26 Z1239 26) 57),Z7077,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,Z2297,Z3691,Z6036⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z6410 u28 28),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u79 Z1595 79),Z7473,(R u79 Z1595 79),(R u79 Z1595 79)⟩,(R u53 Z2731 53),Z5015⟩,⟨⟨Z653,Z6654,Z653,Z653⟩,⟨Z1824,(R Z7754 u28 28),Z1824,Z1824⟩,(R u121 Z3055 121),Z5214⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z6885,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,(R u121 Z2117 121),Z3390,Z5652⟩,⟨⟨Z1360,Z7153,Z1360,Z1360⟩,Z2348,Z3776,Z6120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6208,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1427,(R Z7253 u28 28),Z1427,Z1427⟩,(R u57 (R u53 Z2512 53) 57),Z3864⟩,⟨⟨Z440,(R Z6488 u116 116),Z440,Z440⟩,⟨(R u1 Z1663 1),Z7623,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u120 Z2914 120),(R (R Z5068 u20 20) u84 84)⟩,⟨⟨Z702,Z6733,Z702,Z702⟩,⟨Z1859,Z7798,Z1859,Z1859⟩,(R u126 Z3199 126),(R (R Z5297 u48 48) u112 112)⟩,⟨⟨Z1105,Z6925,Z1105,Z1105⟩,Z2186,Z3547,(R (R Z5842 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6268,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1496,Z7283,Z1496,Z1496⟩,(R Z2611 u82 82),(R (R Z4908 u20 20) u84 84)⟩,⟨⟨(R u12 Z548 12),(R Z6556 u28 28),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u38 Z1724 38),Z7707,(R u38 Z1724 38),(R u38 Z1724 38)⟩,(R u121 Z2954 121),(R (R Z5114 u20 20) u84 84)⟩,⟨⟨(R u12 Z775 12),Z6785,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u38 Z1926 38),(R Z7830 u116 116),(R u38 Z1926 38),(R u38 Z1926 38)⟩,Z3254,Z5471⟩,⟨⟨(R u7 Z1146 7),Z7023,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u43 (R u12 Z2252 12) 43),Z3615,Z5996⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z6326,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1574 u15 15),(R Z7446 u28 28),(R Z1574 u15 15),(R Z1574 u15 15)⟩,(R Z2661 u116 116),Z4960⟩,⟨⟨(R (R Z625 u5 5) u15 15),Z6614,(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨(R u43 Z1773 43),(R (R Z7739 u28 28) u116 116),(R u43 Z1773 43),(R u43 Z1773 43)⟩,(R u57 Z3020 57),(R (R (R (R Z5165 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨(R u26 (R u18 Z881 18) 26),Z6858,(R u26 (R u18 Z881 18) 26),(R u26 (R u18 Z881 18) 26)⟩,(R u7 Z1996 7),Z3352,Z5565⟩,⟨⟨(R u121 Z1276 121),Z7107,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2308,Z3710,Z6056⟩⟩,⟨⟨⟨(R u7 Z343 7),Z6424,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1614,(R Z7481 u116 116),Z1614,Z1614⟩,(R (R (R u53 Z2740 53) u54 54) u61 61),Z5035⟩,⟨⟨(R Z675 u30 30),(R Z6668 u116 116),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1830,(R Z7758 u28 28),Z1830,Z1830⟩,Z3071,Z5227⟩,⟨⟨Z1023,Z6890,Z1023,Z1023⟩,(R Z2131 u107 107),Z3446,Z5686⟩,⟨⟨Z1369,Z7169,Z1369,Z1369⟩,(R u62 (R u38 Z2365 38) 62),Z3805,Z6144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6218,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z7267,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R u121 Z2541 121),Z3874⟩,⟨⟨(R u26 Z459 26),Z6508,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u65 Z1689 65),(R Z7643 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R Z5089 u20 20) u84 84)⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z6744,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R Z1868 u116 116),Z7809,(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u126 Z3207 126),Z5305⟩,⟨⟨(R Z1124 u82 82),(R Z6961 u28 28),(R Z1124 u82 82),(R Z1124 u82 82)⟩,(R u43 Z2196 43),Z3564,Z5956⟩⟩,⟨⟨⟨Z141,Z6292,Z141,Z141⟩,⟨(R u126 Z1530 126),Z7289,(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2620,(R (R Z4915 u20 20) u84 84)⟩,⟨⟨(R u12 Z555 12),Z6574,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1741,Z7717,Z1741,Z1741⟩,(R u121 Z2958 121),(R (R Z5121 u20 20) u84 84)⟩,⟨⟨Z811,(R Z6791 u116 116),Z811,Z811⟩,⟨(R u38 Z1937 38),(R Z7835 u116 116),(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R Z3261 u128 128),(R (R Z5488 u48 48) u112 112)⟩,⟨⟨(R Z1203 u20 20),(R Z7043 u28 28),(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2282,Z3633,Z6012⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z6336,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1580,(R Z7450 u28 28),Z1580,Z1580⟩,Z2665,Z4971⟩,⟨⟨Z631,Z6630,Z631,Z631⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z7744 u28 28),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,(R u57 (R u43 Z3030 43) 57),(R (R (R (R Z5173 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨Z917,Z6866,Z917,Z917⟩,(R (R (R (R Z2078 u72 72) u102 102) u103 103) u112 112),Z3373,Z5586⟩,⟨⟨(R Z1282 u90 90),(R Z7129 u28 28),(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R Z2318 u61 61),Z3718,Z6076⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z6444 u116 116),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7588 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u126 (R u120 Z2813 120) 126),(R (R Z5041 u48 48) u112 112)⟩,⟨⟨Z681,Z6680,Z681,Z681⟩,⟨Z1834,(R (R Z7764 u28 28) u116 116),Z1834,Z1834⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),Z5242⟩,⟨⟨Z1054,Z6894,Z1054,Z1054⟩,(R Z2159 u58 58),Z3469,(R (R Z5768 u48 48) u112 112)⟩,⟨⟨Z1375,(R Z7200 u116 116),Z1375,Z1375⟩,(R u126 Z2384 126),Z3825,Z6172⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6232,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1458,Z7274,Z1458,Z1458⟩,(R Z2556 u117 117),Z3878⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z6522,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u65 Z1698 65),Z7667,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z2945 57),(R (R Z5097 u20 20) u84 84)⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z6757,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u53 (R u38 Z1879 38) 53),Z7818,(R u53 (R u38 Z1879 38) 53),(R u53 (R u38 Z1879 38) 53)⟩,Z3211,Z5429⟩,⟨⟨(R Z1128 u82 82),(R Z6994 u28 28),(R Z1128 u82 82),(R Z1128 u82 82)⟩,(R u43 Z2212 43),Z3574,Z5968⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),Z6306,(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R u126 Z1542 126),(R Z7358 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2651,(R (R Z4930 u48 48) u112 112)⟩,⟨⟨(R u12 Z564 12),Z6584,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1754,(R Z7728 u116 116),Z1754,Z1754⟩,(R u121 Z2962 121),(R (R (R (R Z5131 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨(R u65 Z849 65),(R Z6840 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1981 7),Z7845,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3322,Z5508⟩,⟨⟨(R (R Z1208 u20 20) u56 56),Z7061,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,(R (R Z2292 u76 76) u107 107),Z3675,(R Z6024 u116 116)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z6344 u116 116),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1586,(R Z7466 u116 116),Z1586,Z1586⟩,Z2680,Z4985⟩,⟨⟨(R u79 Z641 79),Z6638,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1818,(R Z7749 u28 28),Z1818,Z1818⟩,(R u57 (R u43 Z3034 43) 57),(R (R Z5181 u20 20) u84 84)⟩,⟨⟨(R (R Z942 u3 3) u20 20),Z6875,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,(R u57 Z2091 57),Z3384,(R (R Z5632 u48 48) u112 112)⟩,⟨⟨Z1353,(R Z7134 u28 28),Z1353,Z1353⟩,Z2344,Z3739,Z6102⟩⟩,⟨⟨⟨(R u65 Z421 65),Z6460,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1643,(R Z7592 u28 28),Z1643,Z1643⟩,(R u53 Z2837 53),Z5050⟩,⟨⟨Z690,(R Z6702 u116 116),Z690,Z690⟩,⟨Z1845,Z7771,Z1845,Z1845⟩,(R Z3120 u128 128),(R (R Z5270 u48 48) u112 112)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z6898,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,Z2163,Z3501,Z5777⟩,⟨⟨Z1381,Z7227,Z1381,Z1381⟩,(R u43 Z2412 43),Z3837,Z6190⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z6200,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1391,Z7244,Z1391,Z1391⟩,(R u79 Z2443 79),Z3860⟩,⟨⟨(R u65 Z430 65),Z6476,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1657 u128 128),Z7612,(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R Z5065 u20 20) u84 84)⟩,⟨⟨Z699,Z6719,Z699,Z699⟩,⟨Z1853,Z7783,Z1853,Z1853⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u54 54) u58 58) u61 61) 62) u64 64),(R (R Z5285 u48 48) u112 112)⟩,⟨⟨(R u18 Z1082 18),Z6910,(R u18 Z1082 18),(R u18 Z1082 18)⟩,Z2180,Z3524,Z5831⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6256 u28 28),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z7280,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R Z2607 u116 116),Z3886⟩,⟨⟨(R u79 Z531 79),(R Z6544 u28 28),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1706,(R Z7691 u28 28),Z1706,Z1706⟩,(R u121 Z2951 121),(R (R (R (R Z5108 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨(R u79 Z754 79),Z6774,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),Z7824,(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,(R (R Z3233 u61 61) u64 64),Z5441⟩,⟨⟨(R u7 Z1141 7),Z7016,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u43 (R u12 Z2246 12) 43),Z3610,Z5988⟩⟩,⟨⟨⟨(R u38 Z265 38),Z6318,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1560,(R Z7393 u116 116),Z1560,Z1560⟩,Z2658,Z4952⟩,⟨⟨(R (R Z620 u5 5) u15 15),Z6600,(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨(R Z1763 u102 102),(R Z7736 u28 28),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z5151 u20 20) u84 84)⟩,⟨⟨(R Z859 u82 82),(R (R Z6846 u28 28) u116 116),(R Z859 u82 82),(R Z859 u82 82)⟩,(R u7 Z1992 7),Z3337,Z5543⟩,⟨⟨(R u57 (R u26 Z1242 26) 57),Z7078,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,Z2299,Z3696,Z6040⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z6412 u28 28),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u79 Z1598 79),Z7474,(R u79 Z1598 79),(R u79 Z1598 79)⟩,(R u53 Z2732 53),Z5016⟩,⟨⟨Z654,Z6656,Z654,Z654⟩,⟨Z1825,(R Z7755 u28 28),Z1825,Z1825⟩,(R u121 Z3057 121),(R (R Z5215 u48 48) u112 112)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6886,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R u121 Z2119 121),Z3437,(R (R Z5665 u48 48) u112 112)⟩,⟨⟨Z1361,Z7154,Z1361,Z1361⟩,(R u62 Z2354 62),Z3786,Z6124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6212,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z7254 u28 28),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R u57 (R u53 Z2518 53) 57),Z3866⟩,⟨⟨(R u26 (R u12 Z452 12) 26),Z6492,(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨(R u1 Z1672 1),(R Z7625 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u120 Z2920 120),(R (R Z5071 u20 20) u84 84)⟩,⟨⟨Z703,(R Z6738 u28 28),Z703,Z703⟩,⟨Z1862,(R Z7801 u116 116),Z1862,Z1862⟩,(R u126 Z3204 126),Z5298⟩,⟨⟨Z1116,Z6928,Z1116,Z1116⟩,Z2187,Z3548,(R (R Z5845 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6272,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1497,(R Z7285 u116 116),Z1497,Z1497⟩,(R (R Z2612 u82 82) u116 116),(R (R Z4909 u20 20) u84 84)⟩,⟨⟨(R u12 Z550 12),(R Z6560 u28 28),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u38 Z1729 38),Z7712,(R u38 Z1729 38),(R u38 Z1729 38)⟩,(R u121 Z2955 121),(R (R Z5117 u20 20) u84 84)⟩,⟨⟨(R (R Z782 u15 15) u48 48),Z6786,(R (R Z782 u15 15) u48 48),(R (R Z782 u15 15) u48 48)⟩,⟨(R u38 Z1928 38),Z7831,(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R Z3258 u128 128),(R (R Z5481 u48 48) u112 112)⟩,⟨⟨(R u7 Z1148 7),(R Z7032 u116 116),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2256,Z3616,Z6000⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z6328,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R Z1577 u15 15),(R Z7447 u28 28),(R Z1577 u15 15),(R Z1577 u15 15)⟩,(R Z2662 u116 116),Z4961⟩,⟨⟨(R u79 Z626 79),Z6618,(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R Z1788 u3 3),(R Z7740 u28 28),(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R u57 (R u43 Z3021 43) 57),(R (R Z5166 u20 20) u84 84)⟩,⟨⟨(R u26 (R u18 Z882 18) 26),Z6860,(R u26 (R u18 Z882 18) 26),(R u26 (R u18 Z882 18) 26)⟩,(R u7 Z1997 7),Z3353,(R (R Z5566 u48 48) u112 112)⟩,⟨⟨(R u121 Z1277 121),Z7114,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2310,Z3713,Z6060⟩⟩,⟨⟨⟨(R u7 Z344 7),Z6428,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1627 u28 28) u30 30),Z7485,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,(R (R (R u53 Z2741 53) u54 54) u61 61),(R (R Z5036 u48 48) u112 112)⟩,⟨⟨(R Z677 u30 30),Z6670,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1831,(R Z7759 u28 28),Z1831,Z1831⟩,(R (R Z3092 u58 58) u64 64),Z5234⟩,⟨⟨(R u53 Z1032 53),(R Z6891 u28 28),(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2136,Z3447,(R (R Z5691 u48 48) u112 112)⟩,⟨⟨Z1370,(R Z7192 u28 28),Z1370,Z1370⟩,(R u62 Z2367 62),Z3806,Z6148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6220,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z7268,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R u121 Z2542 121),Z3875⟩,⟨⟨Z473,Z6510,Z473,Z473⟩,⟨(R u65 Z1692 65),(R Z7645 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R Z5092 u20 20) u84 84)⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z6746 u116 116),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R Z1869 u116 116),(R Z7810 u116 116),(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R u126 Z3208 126),Z5418⟩,⟨⟨(R Z1125 u82 82),Z6978,(R Z1125 u82 82),(R Z1125 u82 82)⟩,(R u43 Z2198 43),Z3566,Z5960⟩⟩,⟨⟨⟨(R u12 Z152 12),Z6298,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u126 Z1535 126),Z7300,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2623,Z4923⟩,⟨⟨(R u12 Z557 12),Z6576,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1746,Z7718,Z1746,Z1746⟩,(R u121 Z2959 121),(R (R Z5122 u20 20) u84 84)⟩,⟨⟨(R u18 (R u1 Z814 1) 18),(R Z6808 u28 28),(R u18 (R u1 Z814 1) 18),(R u18 (R u1 Z814 1) 18)⟩,⟨(R (R u38 Z1945 38) u54 54),Z7836,(R (R u38 Z1945 38) u54 54),(R (R u38 Z1945 38) u54 54)⟩,Z3318,(R (R Z5493 u48 48) u112 112)⟩,⟨⟨(R (R Z1205 u20 20) u56 56),Z7048,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,(R (R Z2289 u107 107) u112 112),Z3645,Z6014⟩⟩,⟨⟨⟨(R u7 Z306 7),Z6338,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u79 Z1582 79),(R (R Z7451 u28 28) u116 116),(R u79 Z1582 79),(R u79 Z1582 79)⟩,Z2668,(R (R Z4972 u48 48) u112 112)⟩,⟨⟨Z632,Z6632,Z632,Z632⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z7745 u28 28),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R u57 Z3031 57),(R (R (R (R Z5176 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨(R (R Z938 u3 3) u20 20),(R Z6867 u116 116),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,Z2083,Z3375,Z5611⟩,⟨⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z7130 u28 28),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,(R Z2320 u61 61),Z3733,Z6080⟩⟩,⟨⟨⟨(R u1 Z404 1),Z6448,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1637,(R Z7589 u28 28),Z1637,Z1637⟩,(R u126 Z2816 126),Z5042⟩,⟨⟨Z683,(R Z6684 u116 116),Z683,Z683⟩,⟨Z1836,(R Z7765 u28 28),Z1836,Z1836⟩,Z3107,Z5245⟩,⟨⟨(R (R Z1070 u69 69) u87 87),Z6895,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,(R Z2160 u58 58),Z3472,(R (R Z5769 u48 48) u112 112)⟩,⟨⟨Z1377,(R Z7217 u28 28),Z1377,Z1377⟩,(R u126 Z2393 126),Z3830,Z6176⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6236,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1459,Z7275,Z1459,Z1459⟩,Z2560,Z3879⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z6524,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u65 Z1700 65),Z7672,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z2947 57),(R (R Z5100 u20 20) u84 84)⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z6759,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u53 Z1885 53),Z7819,(R u53 Z1885 53),(R u53 Z1885 53)⟩,Z3229,Z5430⟩,⟨⟨(R u7 Z1132 7),(R Z6996 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u43 Z2213 43),Z3589,Z5972⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),Z6308,(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R u126 Z1546 126),Z7372,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2652,Z4931⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z6586,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1758,Z7729,Z1758,Z1758⟩,(R u121 Z2963 121),(R (R Z5132 u20 20) u84 84)⟩,⟨⟨(R u65 Z851 65),(R Z6841 u28 28),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1984 7),(R Z7846 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3323,Z5513⟩,⟨⟨(R u120 Z1223 120),Z7064,(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R (R (R Z2293 u76 76) u107 107) u112 112),Z3677,Z6028⟩⟩,⟨⟨⟨(R u7 Z336 7),Z6348,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u79 Z1589 79),Z7468,(R u79 Z1589 79),(R u79 Z1589 79)⟩,(R (R Z2689 u20 20) u56 56),Z4994⟩,⟨⟨Z644,Z6644,Z644,Z644⟩,⟨Z1819,(R Z7750 u28 28),Z1819,Z1819⟩,(R u121 Z3045 121),(R (R Z5182 u20 20) u84 84)⟩,⟨⟨(R Z943 u3 3),(R Z6876 u116 116),(R Z943 u3 3),(R Z943 u3 3)⟩,(R u57 Z2093 57),Z3385,(R (R Z5633 u48 48) u112 112)⟩,⟨⟨Z1355,(R (R Z7135 u28 28) u116 116),Z1355,Z1355⟩,Z2345,Z3754,Z6104⟩⟩,⟨⟨⟨(R u65 Z422 65),Z6464,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1649,(R Z7593 u28 28),Z1649,Z1649⟩,(R u53 Z2839 53),(R (R Z5058 u20 20) u84 84)⟩,⟨⟨Z691,(R Z6704 u116 116),Z691,Z691⟩,⟨Z1846,Z7776,Z1846,Z1846⟩,(R (R Z3123 u116 116) u128 128),Z5271⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R Z6899 u116 116),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,Z2166,Z3505,Z5778⟩,⟨⟨Z1384,Z7234,Z1384,Z1384⟩,(R u43 Z2413 43),Z3840,Z6192⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21492 ok21492)
