import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s23369 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1117018059967332404) (lf 286739) (lf 286739)) (node (lf 7010591510958326464662) (lf 1130488178797658132) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 56631493189671) (lf 6493992586751244533782) (lf 56631493189671) (lf 56631493189671)) (lf 3539307)) (node (node (lf 5704458261) (lf 864793390150582330) (lf 5704458261) (lf 5704458261)) (node (lf 1597507) (lf 1130514568553513002) (lf 1597507) (lf 1597507)) (node (lf 1007667) (lf 8191327236412815376420) (lf 1007667) (lf 1007667)) (lf 15435874315)) (node (node (lf 10625612834976808763408) (lf 1144019866924957760) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 120959836651660) (lf 972859988789870600) (lf 120959836651660) (lf 120959836651660)) (lf 2089211) (lf 14630469656)) (node (node (lf 90673421184014633310388236) (lf 14630600794) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 52232909840411) (lf 738667307118886924) (lf 52232909840411) (lf 52232909840411)) (lf 3309873) (lf 126455380754476))) (node (node (node (lf 10000375941) (lf 9150422830154240180278) (lf 10000375941) (lf 10000375941)) (node (lf 11585104751532957909034) (lf 1130493676758532122) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 66527500755045) (lf 891813891624452122) (lf 66527500755045) (lf 66527500755045)) (lf 3539321)) (node (node (lf 12215050386) (lf 1035930175722405946) (lf 12215050386) (lf 12215050386)) (node (lf 55531042054213) (lf 134704671424600) (lf 55531042054213) (lf 55531042054213)) (node (lf 2056371) (lf 7305793449980110340134) (lf 2056371) (lf 2056371)) (lf 4832264216)) (node (node (lf 6778363941) (lf 15301640264) (lf 6778363941) (lf 6778363941)) (node (lf 981901281160872082) (lf 855774093314916360) (lf 981901281160872082) (lf 981901281160872082)) (lf 14093884496544902398014) (lf 94562832252972)) (node (node (lf 1450151) (lf 136354877866086) (lf 1450151) (lf 1450151)) (node (lf 6241869909) (lf 1071957875780075532) (lf 6241869909) (lf 6241869909)) (lf 3522875) (lf 100062672109620))) (node (node (node (lf 106507) (lf 1116992771199664182) (lf 106507) (lf 106507)) (node (lf 105565801365676) (lf 138001460477984) (lf 105565801365676) (lf 105565801365676)) (node (lf 61030211084331) (lf 891820483057057824) (lf 61030211084331) (lf 61030211084331)) (lf 5771558923)) (node (node (lf 120409073868947) (lf 1035930175990972474) (lf 120409073868947) (lf 120409073868947)) (node (lf 1630402) (lf 1130525565549002822) (lf 1630402) (lf 1630402)) (node (lf 8121147447) (lf 7969885249331675054128) (lf 8121147447) (lf 8121147447)) (lf 864793387331960856)) (node (node (lf 12282290339) (lf 1117009263874195540) (lf 12282290339) (lf 12282290339)) (node (lf 9002984002601856041108) (lf 891809487940616200) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3211529) (lf 9371765739143089799212)) (node (node (lf 12953460909) (lf 137998775795720) (lf 12953460909) (lf 12953460909)) (node (lf 6913040483) (lf 1044916484389994516) (lf 6913040483) (lf 6913040483)) (lf 3293515) (lf 116553870278708))) (node (node (node (lf 1812111379) (lf 136351656640566) (lf 1812111379) (lf 1812111379)) (node (lf 140200551866551) (lf 134702523793446) (lf 140200551866551) (lf 140200551866551)) (node (lf 1648386740300103758) (lf 7305703376888051138596) (lf 1648386740300103758) (lf 1648386740300103758)) (lf 837769590141796363)) (node (node (lf 1279039888104259596) (lf 12885606464) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 58829979607107) (lf 81366008102920) (lf 58829979607107) (lf 58829979607107)) (node (lf 1693419988264583272) (lf 999907981276201030) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 125351037042712)) (node (node (lf 1333122667527831560) (lf 14630469718) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 48934106505241) (lf 1044943972181000200) (lf 48934106505241) (lf 48934106505241)) (lf 3490077) (lf 1144008871808401452)) (node (node (lf 34638307680279) (lf 138003205521416) (lf 34638307680279) (lf 34638307680279)) (node (lf 107598678058756990325784612) (lf 8560081965106489327636) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3514795) (lf 1144030862041055284)))) (node (node (node (node (lf 1204357) (lf 1144040757645852724) (lf 1204357) (lf 1204357)) (node (lf 9076653869361651826838) (lf 1130507970007253012) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 108203214755541699262988326) (lf 828753600967917590) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3482023)) (node (node (lf 14228299922) (lf 981886979388538938) (lf 14228299922) (lf 14228299922)) (node (lf 5570617411) (lf 138001058758704) (lf 5570617411) (lf 5570617411)) (node (lf 111830139851395718072385586) (lf 828759099599880230) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1144040757645852683)) (node (node (lf 11476967587) (lf 116555346772040) (lf 11476967587) (lf 11476967587)) (node (lf 6375989319) (lf 972862187813158920) (lf 6375989319) (lf 6375989319)) (lf 893021) (lf 15435874328)) (node (node (lf 103915728511147) (lf 1026940568922259546) (lf 103915728511147) (lf 103915728511147)) (node (lf 104576584816600607743361050) (lf 828752500785184780) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3473717) (lf 8486529189186280128556))) (node (node (node (lf 13221666949) (lf 105565330604086) (lf 13221666949) (lf 13221666949)) (node (lf 105016045559979) (lf 138001058578458) (lf 105016045559979) (lf 105016045559979)) (node (lf 8121032807) (lf 891802890870751264) (lf 8121032807) (lf 8121032807)) (lf 3391869)) (node (node (lf 18143619768329) (lf 8412697184591615311930) (lf 18143619768329) (lf 18143619768329)) (node (lf 15369543875) (lf 1130522266477199422) (lf 15369543875) (lf 15369543875)) (node (lf 9224480056518695862450) (lf 8191327237512327004198) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 126450682724376)) (node (node (lf 55528894275589) (lf 17046683720) (lf 55528894275589) (lf 55528894275589)) (node (lf 102762974726248130400632852) (lf 1044925280483049480) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1148555359906676926) (lf 1035922479140732972)) (node (node (lf 1564843) (lf 139654620758136) (lf 1564843) (lf 1564843)) (node (lf 1810651) (lf 828744804740546580) (lf 1810651) (lf 1810651)) (lf 3375425) (lf 12482723892))) (node (node (node (lf 1155085) (lf 9150539923744552026166) (lf 1155085) (lf 1155085)) (node (lf 69823350956087) (lf 138003608223776) (lf 69823350956087) (lf 69823350956087)) (node (lf 109412288176133265261609002) (lf 1044946171204288544) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 837764092583575563)) (node (node (lf 119859250946194) (lf 1144016568390074426) (lf 119859250946194) (lf 119859250946194)) (node (lf 48933166964805) (lf 1103500669518282826) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986798679) (lf 891817192172601406) (lf 7986798679) (lf 7986798679)) (lf 102261695397912)) (node (node (lf 3288653861) (lf 125358553464916) (lf 3288653861) (lf 3288653861)) (node (lf 52232775720983) (lf 107764488110088) (lf 52232775720983) (lf 52232775720983)) (lf 3244303) (lf 837764095804915756)) (node (node (lf 3959873587) (lf 137999715434504) (lf 3959873587) (lf 3959873587)) (node (lf 15369789635) (lf 7231862348601457147924) (lf 15369789635) (lf 15369789635)) (lf 3424597) (lf 125351037042740))) (node (node (node (lf 5570256915) (lf 9150611981338590085174) (lf 5570256915) (lf 5570256915)) (node (lf 1581121) (lf 1130512369261789222) (lf 1581121) (lf 1581121)) (node (lf 2089199) (lf 882806693040783396) (lf 2089199) (lf 2089199)) (lf 1144014369366392843)) (node (node (lf 2214846491) (lf 981890278997311552) (lf 2214846491) (lf 2214846491)) (node (lf 99740291233317385788735498) (lf 101165002031112) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136905775456441) (lf 1071975470918910040) (lf 136905775456441) (lf 136905775456441)) (lf 14227767320)) (node (node (lf 10994736873683535806474) (lf 868438) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 66526426865689) (lf 1071975465952673800) (lf 66526426865689) (lf 66526426865689)) (lf 3408169) (lf 954857686116761644)) (node (node (lf 11437260579116744491030) (lf 138004682096648) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 128108474425509) (lf 7231979442191768993812) (lf 128108474425509) (lf 128108474425509)) (lf 3457381) (lf 7114244148)))) (node (node (node (node (lf 1597587) (lf 837769591081353270) (lf 1597587) (lf 1597587)) (node (lf 136352328261814) (lf 1130494776001740822) (lf 136352328261814) (lf 136352328261814)) (node (lf 128108608413863) (lf 738675003700281370) (lf 128108608413863) (lf 128108608413863)) (lf 3539315)) (node (node (lf 1237015) (lf 102261695512634) (lf 1237015) (lf 1237015)) (node (lf 15235326147) (lf 1103490772168654896) (lf 15235326147) (lf 15235326147)) (node (lf 2007251) (lf 855785095410728998) (lf 2007251) (lf 2007251)) (lf 954857684640038936)) (node (node (lf 15235080355) (lf 125351037157448) (lf 15235080355) (lf 15235080355)) (node (lf 5839167571) (lf 104457765650440) (lf 5839167571) (lf 5839167571)) (lf 2007261) (lf 1035953265466703896)) (node (node (lf 97318390243469) (lf 9371981937213971415130) (lf 97318390243469) (lf 97318390243469)) (node (lf 122610245066907) (lf 7453232280287582666764) (lf 122610245066907) (lf 122610245066907)) (lf 3408183) (lf 1116987273641803820))) (node (node (node (lf 188423) (lf 9150449851752004452406) (lf 188423) (lf 188423)) (node (lf 102816351084699) (lf 1130514567479771162) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047258185) (lf 1071946878649925664) (lf 7047258185) (lf 7047258185)) (lf 3506557)) (node (node (lf 48930482233365) (lf 125356808634426) (lf 48930482233365) (lf 48930482233365)) (node (lf 15369543813) (lf 1103490773510832196) (lf 15369543813) (lf 15369543813)) (node (lf 958517) (lf 855785095679164458) (lf 958517) (lf 958517)) (lf 837769590141796376)) (node (node (lf 125355869642914) (lf 126450951569480) (lf 125355869642914) (lf 125355869642914)) (node (lf 119311307530437) (lf 882796790993436680) (lf 119311307530437) (lf 119311307530437)) (lf 3252619) (lf 6863008545114027376684)) (node (node (lf 1958079) (lf 1117019159479009382) (lf 1958079) (lf 1958079)) (node (lf 12913288357382577569822) (lf 7305604288900155785236) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3547567) (lf 1144016568389681204))) (node (node (node (lf 9961593097067841011718) (lf 1116992771199778870) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 11732696719070832541726) (lf 1103478676735262756) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 7315742821) (lf 6494001601647080685604) (lf 7315742821) (lf 7315742821)) (lf 100059182432267)) (node (node (lf 6241394715) (lf 981890277923422272) (lf 6241394715) (lf 6241394715)) (node (lf 48933166964745) (lf 1103509466550960216) (lf 48933166964745) (lf 48933166964745)) (node (lf 16712130791) (lf 1071961177267748926) (lf 16712130791) (lf 16712130791)) (lf 105558888153112)) (node (node (lf 7046832167) (lf 139652204838996) (lf 7046832167) (lf 7046832167)) (node (lf 103367511432038939215151174) (lf 122058139484168) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3227927) (lf 864785693569187884)) (node (node (lf 12550824099) (lf 134701985955848) (lf 12550824099) (lf 12550824099)) (node (lf 1876069) (lf 6494001592850987663380) (lf 1876069) (lf 1876069)) (lf 3359063) (lf 139646433034292))) (node (node (node (lf 14161191059) (lf 1144014369366818870) (lf 14161191059) (lf 14161191059)) (node (lf 175926222913568) (lf 1130531060959739942) (lf 175926222913568) (lf 175926222913568)) (node (lf 1908913) (lf 999900283352629284) (lf 1908913) (lf 1908913)) (lf 12885426187)) (node (node (lf 2080595991) (lf 12885770304) (lf 2080595991) (lf 2080595991)) (node (lf 1810635) (lf 1044916484389896200) (lf 1810635) (lf 1810635)) (node (lf 1121531563521933496) (lf 8560289157077627813956) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 1117009263874179096)) (node (node (lf 102266125508770) (lf 125351439925334) (lf 102266125508770) (lf 102266125508770)) (node (lf 1777876) (lf 7305577262904345001996) (lf 1777876) (lf 1777876)) (lf 3260715) (lf 1026915279752052780)) (node (node (lf 11437512784544503480342) (lf 1130496974353940492) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1099005867797004452) (lf 8560262109091584475156) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3408231) (lf 119853881704500)))) (node (node (node (node (lf 4630585349) (lf 102266795671606) (lf 4630585349) (lf 4630585349)) (node (lf 1531963) (lf 1130514567211335702) (lf 1531963) (lf 1531963)) (node (lf 9076843046387410583718) (lf 828752501724708890) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424633)) (node (node (lf 12215050386) (lf 954865382698156090) (lf 12215050386) (lf 12215050386)) (node (lf 14161633475) (lf 1130525564072607792) (lf 14161633475) (lf 14161633475)) (node (lf 2023635) (lf 972878685722574886) (lf 2023635) (lf 2023635)) (lf 1035922479140667416)) (node (node (lf 1351717) (lf 1035947767908483144) (lf 1351717) (lf 1351717)) (node (lf 14295916739) (lf 127550328406024) (lf 14295916739) (lf 14295916739)) (lf 69826975096895) (lf 136347495776280)) (node (node (lf 846773498580123788) (lf 15301689444) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 9224371956933029675162) (lf 7969759128750899150860) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3391803) (lf 100061329932340))) (node (node (node (lf 1677860873) (lf 12214403126) (lf 1677860873) (lf 1677860873)) (node (lf 9224227823600260169882) (lf 1130534358689366042) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16712016103) (lf 107764488110112) (lf 16712016103) (lf 16712016103)) (lf 3408255)) (node (node (lf 10330573015638421438472) (lf 139650460008506) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 47833655337027) (lf 1130531062973005892) (lf 47833655337027) (lf 47833655337027)) (node (lf 2023543) (lf 972878686393663536) (lf 2023543) (lf 2023543)) (lf 1026920777309929496)) (node (node (lf 125355869642884) (lf 139646433312840) (lf 125355869642884) (lf 125355869642884)) (node (lf 119311307415701) (lf 1071947978161569800) (lf 119311307415701) (lf 119311307415701)) (lf 3449251) (lf 8412535047308448284716)) (node (node (lf 3288702993) (lf 138002266234954) (lf 3288702993) (lf 3288702993)) (node (lf 17047478490) (lf 101165002129428) (lf 17047478490) (lf 17047478490)) (lf 3227975) (lf 12885426228))) (node (node (node (lf 3288473609) (lf 9371927874227233570870) (lf 3288473609) (lf 3288473609)) (node (lf 12953575607) (lf 1103509463061299236) (lf 12953575607) (lf 12953575607)) (node (lf 69826438324327) (lf 8560036937906308562980) (lf 69826438324327) (lf 69826438324327)) (lf 119852807651339)) (node (node (lf 2214764557) (lf 1116998268757803072) (lf 2214764557) (lf 2214764557)) (node (lf 57729259970569) (lf 693631310173929480) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781943) (lf 999906881764573252) (lf 16577781943) (lf 16577781943)) (lf 1116998268757737496)) (node (node (lf 7046733833) (lf 9371981933915436531796) (lf 7046733833) (lf 7046733833)) (node (lf 48934106603593) (lf 891820483057057800) (lf 48934106603593) (lf 48934106603593)) (lf 3195163) (lf 11543314476)) (node (node (lf 11363716796102272647188) (lf 138001863180296) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 57731139018789) (lf 8191102047635353419796) (lf 57731139018789) (lf 57731139018789)) (lf 3391835) (lf 1026937269984591924))) (node (node (node (lf 12013756563) (lf 8043645209526441345082) (lf 12013756563) (lf 12013756563)) (node (lf 106115624304824) (lf 1130507971483648042) (lf 106115624304824) (lf 106115624304824)) (node (lf 974931) (lf 8191237164420267802660) (lf 974931) (lf 974931)) (lf 14630469643)) (node (node (lf 6375596055) (lf 9371972915721065496640) (lf 6375596055) (lf 6375596055)) (node (lf 1810629) (lf 738672804676943880) (lf 1810629) (lf 1810629)) (lf 1040507) (lf 126450683002904)) (node (node (lf 24741897609229) (lf 139646433312854) (lf 24741897609229) (lf 24741897609229)) (node (lf 1794139) (lf 6272586616372495335436) (lf 1794139) (lf 1794139)) (lf 3440941) (lf 1144008871808516140)) (node (node (lf 105015777091735) (lf 1103500665357533196) (lf 105015777091735) (lf 105015777091735)) (node (lf 57731273482311) (lf 101165136347158) (lf 57731273482311) (lf 57731273482311)) (lf 3359083) (lf 16643981364))))) (node (node (node (node (node (lf 548883) (lf 1144039658134208564) (lf 548883) (lf 548883)) (node (lf 9076653869361651925158) (lf 137998641659924) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 61029808136231) (lf 828752501456273430) (lf 61029808136231) (lf 61029808136231)) (lf 3285391)) (node (node (lf 46732801155093) (lf 9150449853951027707962) (lf 46732801155093) (lf 46732801155093)) (node (lf 4765294659) (lf 1130525563669954602) (lf 4765294659) (lf 4765294659)) (node (lf 811091) (lf 8560262117887677497380) (lf 811091) (lf 811091)) (lf 868363)) (node (node (lf 2886000675) (lf 9372062987713613070400) (lf 2886000675) (lf 2886000675)) (node (lf 5302214727) (lf 1044917583901540360) (lf 5302214727) (lf 5302214727)) (lf 2056411) (lf 119853881704472)) (node (node (lf 11068532857727317475340) (lf 136354072559706) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 50033349713947) (lf 891789696731185164) (lf 50033349713947) (lf 50033349713947)) (lf 3375413) (lf 11543593004))) (node (node (node (lf 11074117765) (lf 864791188845625398) (lf 11074117765) (lf 11074117765)) (node (lf 11585104751532957909018) (lf 1130494776270176282) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 57731273498697) (lf 8191327230915257237530) (lf 57731273498697) (lf 57731273498697)) (lf 3187075)) (node (node (lf 18143619768341) (lf 102261695627322) (lf 18143619768341) (lf 18143619768341)) (node (lf 11953868501719538221060) (lf 1130511271360757822) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1859795) (lf 7969876236634862157862) (lf 1859795) (lf 1859795)) (lf 5771788312)) (node (node (lf 3557072901) (lf 15435874376) (lf 3557072901) (lf 3557072901)) (node (lf 1744981) (lf 891802890870751240) (lf 1744981) (lf 1744981)) (lf 1148555360443678942) (lf 954857684640104492)) (node (node (lf 1564849) (lf 139653412798566) (lf 1564849) (lf 1564849)) (node (lf 761947) (lf 8560199054298754662412) (lf 761947) (lf 761947)) (lf 3277119) (lf 1116992771199516724))) (node (node (node (lf 221195) (lf 1144014369366540342) (lf 221195) (lf 221195)) (node (lf 1564735) (lf 138001997414432) (lf 1564735) (lf 1564735)) (node (lf 61030076801067) (lf 1044942872669356064) (lf 61030076801067) (lf 61030076801067)) (lf 196619)) (node (node (lf 12483518610) (lf 9150620990736868098106) (lf 12483518610) (lf 12483518610)) (node (lf 15436669122) (lf 1103509465343000646) (lf 15436669122) (lf 15436669122)) (node (lf 8523800679) (lf 8560181059691454447664) (lf 8523800679) (lf 8523800679)) (lf 102259413696536)) (node (node (lf 127005875298467) (lf 119860995244116) (lf 127005875298467) (lf 127005875298467)) (node (lf 9003002017000365523092) (lf 972874282441244680) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178765) (lf 7822257251347178405932)) (node (node (lf 3691421747) (lf 137999044263944) (lf 3691421747) (lf 3691421747)) (node (lf 7181475939) (lf 6125057704176870785044) (lf 7181475939) (lf 7181475939)) (lf 3342667) (lf 5771952180))) (node (node (node (lf 1812127763) (lf 139650191573046) (lf 1812127763) (lf 1812127763)) (node (lf 17114325179) (lf 138001058676774) (lf 17114325179) (lf 17114325179)) (node (lf 1648386740300070990) (lf 7969786163542802956324) (lf 1648386740300070990) (lf 1648386740300070990)) (lf 954863182198259723)) (node (node (lf 1279072873855795220) (lf 1116998268757917760) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 12175256455500754599946) (lf 738671705165299720) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1693419988264583256) (lf 1044943977549987910) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 136347495497752)) (node (node (lf 1400875) (lf 1144034160575987798) (lf 1400875) (lf 1400875)) (node (lf 66526426882073) (lf 1071965570347876360) (lf 66526426882073) (lf 66526426882073)) (lf 3522845) (lf 8043735273822407524396)) (node (node (lf 34638307581975) (lf 138003608223752) (lf 34638307581975) (lf 34638307581975)) (node (lf 107598678076771388835266596) (lf 855785094202769428) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375461) (lf 704564)))) (node (node (node (node (lf 1335429) (lf 136347495776308) (lf 1335429) (lf 1335429)) (node (lf 9076653868811560468630) (lf 1130534358286712852) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 108203214782563297027211302) (lf 7969741119849947774998) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3359091)) (node (node (lf 116558232961156) (lf 12482838586) (lf 116558232961156) (lf 116558232961156)) (node (lf 13356277955) (lf 1130507971886301232) (lf 13356277955) (lf 13356277955)) (node (lf 2023669) (lf 7305703377987562766374) (lf 2023669) (lf 2023669)) (lf 94561490010136)) (node (node (lf 12013838499) (lf 1117009263874179144) (lf 12013838499) (lf 12013838499)) (node (lf 7449731143) (lf 90162369658888) (lf 7449731143) (lf 7449731143)) (lf 1711434936395595868) (lf 868376)) (node (node (lf 103915460059301) (lf 9150612001129799385178) (lf 103915460059301) (lf 103915460059301)) (node (lf 104576584825607806998102042) (lf 7969732107153134878732) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3506485) (lf 1026915280154820652))) (node (node (node (lf 13221798021) (lf 8412580088802280210486) (lf 13221798021) (lf 13221798021)) (node (lf 105016045559963) (lf 1130507970409906202) (lf 105016045559963) (lf 105016045559963)) (node (lf 7047274569) (lf 909817289648668704) (lf 7047274569) (lf 7047274569)) (lf 3416479)) (node (node (lf 48930482233367) (lf 8486484160886587736122) (lf 48930482233367) (lf 48930482233367)) (node (lf 125908377182403) (lf 1130525565012131902) (lf 125908377182403) (lf 125908377182403)) (node (lf 991349) (lf 8560262118987189125158) (lf 991349) (lf 991349)) (lf 7113965592)) (node (node (lf 125905692565667) (lf 1035953265466703944) (lf 125905692565667) (lf 125905692565667)) (node (lf 102762974726246480931749908) (lf 765703198936973320) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3187075) (lf 94565113954348)) (node (node (lf 1958059) (lf 9150621013826612281444) (lf 1958059) (lf 1958059)) (node (lf 1810645) (lf 7969669061156398088212) (lf 1810645) (lf 1810645)) (lf 3408193) (lf 1035930175722176564))) (node (node (node (lf 9887652990688889487364) (lf 12214517814) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 69823216705591) (lf 138004682096672) (lf 69823216705591) (lf 69823216705591)) (node (lf 109412288176133265261412394) (lf 999917870841004064) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 11543085063)) (node (node (lf 119859250946194) (lf 9372062984415078187066) (lf 119859250946194) (lf 119859250946194)) (node (lf 57729259987013) (lf 1130525565817438282) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798647) (lf 909831590682116158) (lf 7986798647) (lf 7986798647)) (lf 1144016568389681176)) (node (node (lf 2617548809) (lf 126458065109076) (lf 2617548809) (lf 2617548809)) (node (lf 48934106488855) (lf 108863999754248) (lf 48934106488855) (lf 48934106488855)) (lf 3260687) (lf 9150422824656682041388)) (node (node (lf 12550856883) (lf 137999849668616) (lf 12550856883) (lf 12550856883)) (node (lf 15369789603) (lf 7969732111551181389844) (lf 15369789603) (lf 15369789603)) (lf 3473749) (lf 126450682888244))) (node (node (node (lf 10134659219) (lf 9371972910223507357750) (lf 10134659219) (lf 10134659219)) (node (lf 35738356162593) (lf 1130514568285077542) (lf 35738356162593) (lf 35738356162593)) (node (lf 1958121) (lf 891813892295540772) (lf 1958121) (lf 1958121)) (lf 954865381221548043)) (node (node (lf 2214846487) (lf 9371927879724791709760) (lf 2214846487) (lf 2214846487)) (node (lf 14698504387) (lf 891794094777597960) (lf 14698504387) (lf 14698504387)) (node (lf 136905775325369) (lf 7969885260326791331908) (lf 136905775325369) (lf 136905775325369)) (lf 1026937269984591896)) (node (node (lf 10994736881380117200906) (lf 16643981398) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 66526426767385) (lf 1044957166320730120) (lf 66526426767385) (lf 66526426767385)) (lf 3457321) (lf 9150539918246993887276)) (node (node (lf 11437512784544503578662) (lf 1130488178260787212) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 125909316706469) (lf 7969876226739257507860) (lf 125909316706469) (lf 125909316706469)) (lf 3506533) (lf 136347495612468)))) (node (node (node (node (lf 1597603) (lf 7822257256844736544822) (lf 1597603) (lf 1597603)) (node (lf 16644513974) (lf 1130496975025029142) (lf 16644513974) (lf 16644513974)) (node (lf 9076870068535266394310) (lf 891797393312579610) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3252619)) (node (node (lf 47832447000599) (lf 1116994970222919738) (lf 47832447000599) (lf 47832447000599)) (node (lf 13624729795) (lf 1130512369932877872) (lf 13624729795) (lf 13624729795)) (node (lf 2007219) (lf 882806693175001126) (lf 2007219) (lf 2007219)) (lf 94563771711512)) (node (node (lf 12013887651) (lf 139646433149000) (lf 12013887651) (lf 12013887651)) (node (lf 6107603027) (lf 107756703186952) (lf 6107603027) (lf 6107603027)) (lf 2007229) (lf 125351439925272)) (node (node (lf 103915460010125) (lf 1117012562409242714) (lf 103915460010125) (lf 103915460010125)) (node (lf 122610245001371) (lf 7969741114352389636108) (lf 122610245001371) (lf 122610245001371)) (lf 3424567) (lf 837769590141796404))) (node (node (node (lf 319495) (lf 954863182198407222) (lf 319495) (lf 319495)) (node (lf 9224227824150620029098) (lf 1130522264061280282) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8121032777) (lf 101166210138144) (lf 8121032777) (lf 8121032777)) (lf 3539325)) (node (node (lf 48929945329673) (lf 126456320278586) (lf 48929945329673) (lf 48929945329673)) (node (lf 125908377182341) (lf 1130512371275055172) (lf 125908377182341) (lf 125908377182341)) (node (lf 2040053) (lf 8560181056392919564330) (lf 2040053) (lf 2040053)) (lf 864791188308672536)) (node (node (lf 1026915284114751620) (lf 1117019159478976584) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119311307530389) (lf 891803990382395400) (lf 119311307530389) (lf 119311307530389)) (lf 3260675) (lf 819749695013699628)) (node (node (lf 1071961176731369638) (lf 1144050653250650218) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 105785658223678075989245982) (lf 7969687075554907602964) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3178821) (lf 105557948629044))) (node (node (node (lf 1140957193) (lf 1144014369366655030) (lf 1140957193) (lf 1140957193)) (node (lf 106115691405495) (lf 134702523777060) (lf 106115691405495) (lf 106115691405495)) (node (lf 7315742765) (lf 828753601907441700) (lf 7315742765) (lf 7315742765)) (lf 102258474123275)) (node (node (lf 1812111373) (lf 12885491776) (lf 1812111373) (lf 1812111373)) (node (lf 57729259986953) (lf 1130531064717836382) (lf 57729259986953) (lf 57729259986953)) (node (lf 16712130743) (lf 891820490707484740) (lf 16712130743) (lf 16712130743)) (lf 12885426200)) (node (node (lf 7046750217) (lf 1026937270387376212) (lf 7046750217) (lf 7046750217)) (node (lf 103367511432038939215151126) (lf 127555697704968) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3277079) (lf 9150449846254446313516)) (node (node (lf 12550824083) (lf 138000520839176) (lf 12550824083) (lf 12550824083)) (node (lf 55531981545509) (lf 828753600833699860) (lf 55531981545509) (lf 55531981545509)) (lf 3408215) (lf 116554004594740))) (node (node (node (lf 10403111059) (lf 9372062982216054931510) (lf 10403111059) (lf 10403111059)) (node (lf 106115691389105) (lf 1130534359494672422) (lf 106115691389105) (lf 106115691389105)) (node (lf 15973810352) (lf 1044936279626416164) (lf 15973810352) (lf 15973810352)) (lf 1026937269984591883)) (node (node (lf 4228112411) (lf 136352327729216) (lf 4228112411) (lf 4228112411)) (node (lf 1663117) (lf 1071938082556772360) (lf 1663117) (lf 1663117)) (node (lf 1121531563521802424) (lf 8560262136579375169606) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1144030862041055256)) (node (node (lf 1417261) (lf 1144039658134208598) (lf 1417261) (lf 1417261)) (node (lf 16644776148) (lf 7969660049559096819724) (lf 16644776148) (lf 16644776148)) (lf 3326251) (lf 1035922479141011500)) (node (node (lf 105015777091763) (lf 1130500272888872972) (lf 105015777091763) (lf 105015777091763)) (node (lf 1099004218327990436) (lf 8560289130689348747284) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3424615) (lf 15301640244)))) (node (node (node (node (lf 1409392645) (lf 8412553067204515938358) (lf 1409392645) (lf 1409392645)) (node (lf 34638576115755) (lf 1130522263792844822) (lf 34638576115755) (lf 34638576115755)) (node (lf 9076870068535266164902) (lf 828753601236353050) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3449251)) (node (node (lf 1237138) (lf 9371900854828492554298) (lf 1237138) (lf 1237138)) (node (lf 15235375299) (lf 1103509463866605616) (lf 15235375299) (lf 15235375299)) (node (lf 2023603) (lf 999900283486847014) (lf 2023603) (lf 2023603)) (lf 94565113888792)) (node (node (lf 3557072931) (lf 119853881704520) (lf 3557072931) (lf 3557072931)) (node (lf 14295916691) (lf 747687700647411720) (lf 14295916691) (lf 14295916691)) (lf 69826438225983) (lf 139646433312792)) (node (node (lf 846771849111306380) (lf 136354743648356) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 9224371956933029609626) (lf 828759097855049740) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3440955) (lf 12214255668))) (node (node (node (lf 4899086345) (lf 1026920777310076982) (lf 4899086345) (lf 4899086345)) (node (lf 12953559227) (lf 137999849668640) (lf 12953559227) (lf 12953559227)) (node (lf 16712016101) (lf 108863999754272) (lf 16712016101) (lf 16712016101)) (lf 3441023)) (node (node (lf 1269787) (lf 1026922976736215098) (lf 1269787) (lf 1269787)) (node (lf 56630687899719) (lf 1130534361507938372) (lf 56630687899719) (lf 56630687899719)) (node (lf 8523817079) (lf 1071957878195994672) (lf 8523817079) (lf 8523817079)) (lf 1035927976698888216)) (node (node (lf 1368103) (lf 14227783764) (lf 1368103) (lf 1368103)) (node (lf 121510330671253) (lf 101166478606344) (lf 121510330671253) (lf 121510330671253)) (lf 3514795) (lf 8486322023603420708908)) (node (node (lf 1369129474381414416) (lf 138004682154094) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 2080991) (lf 891794094777696276) (lf 2080991) (lf 2080991)) (lf 3457353) (lf 1026926274868150324))) (node (node (node (lf 3288604689) (lf 125356540198966) (lf 3288604689) (lf 3288604689)) (node (lf 140200686117047) (lf 1130534359360454692) (lf 140200686117047) (lf 140200686117047)) (node (lf 61030076833871) (lf 828755800930730020) (lf 61030076833871) (lf 61030076833871)) (lf 425995)) (node (node (lf 6241394709) (lf 1144019866924679232) (lf 6241394709) (lf 6241394709)) (node (lf 57730333745161) (lf 76967961526280) (lf 57730333745161) (lf 57730333745161)) (node (lf 2039929) (lf 1044942878038360132) (lf 2039929) (lf 2039929)) (lf 1144019866924613656)) (node (node (lf 7046832137) (lf 1117009263874359380) (lf 7046832137) (lf 7046832137)) (node (lf 66526426882133) (lf 972885277557686280) (lf 66526426882133) (lf 66526426882133)) (lf 3375389) (lf 1035922479140896812)) (node (node (lf 1387172460461588500) (lf 138001997414408) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 59930162274341) (lf 8560036929110215540756) (lf 59930162274341) (lf 59930162274341)) (lf 3490139) (lf 1035944469373550644))) (node (node (node (lf 14161240211) (lf 105565599039546) (lf 14161240211) (lf 14161240211)) (node (lf 106115624304816) (lf 1130511270018580522) (lf 106115624304816) (lf 106115624304816)) (node (lf 974899) (lf 7969885242734605287460) (lf 974899) (lf 974899)) (lf 1026940568519524363)) (node (node (lf 6375858207) (lf 1035933474525855808) (lf 6375858207) (lf 6375858207)) (node (lf 1613965) (lf 747680004065902600) (lf 1613965) (lf 1613965)) (lf 1007723) (lf 7114244120)) (node (node (lf 26941055082509) (lf 1144050653250650198) (lf 26941055082509) (lf 26941055082509)) (node (lf 52233044189211) (lf 7305604284502109274124) (lf 52233044189211) (lf 52233044189211)) (lf 3457325) (lf 119858310889516)) (node (node (lf 101717107859607) (lf 1130525561656688652) (lf 101717107859607) (lf 101717107859607)) (node (lf 61029942616135) (lf 972859988789952534) (lf 61029942616135) (lf 61029942616135)) (lf 3391851) (lf 17046683700))))) (node (node (node (node (node (lf 548899) (lf 126450951569460) (lf 548899) (lf 548899)) (node (lf 9076653869361651925142) (lf 738671711003901972) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 108203214782563847118798918) (lf 7969732112650693017622) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309935)) (node (node (lf 5704687637) (lf 9371810782835944980538) (lf 5704687637) (lf 5704687637)) (node (lf 5033730115) (lf 1103509463463952426) (lf 5033730115) (lf 5033730115)) (node (lf 811059) (lf 828755801064947750) (lf 811059) (lf 811059)) (lf 16643981323)) (node (node (lf 3422904355) (lf 14227767368) (lf 3422904355) (lf 3422904355)) (node (lf 6375989323) (lf 84664543035400) (lf 6375989323) (lf 6375989323)) (lf 2056379) (lf 1144034160575987736)) (node (node (lf 11068532859376786243596) (lf 139652607492186) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 104576584825608357357961290) (lf 972854491231813644) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3391797) (lf 136350985551916))) (node (node (node (lf 13221601413) (lf 864791189785149494) (lf 13221601413) (lf 13221601413)) (node (lf 11585104751532957843482) (lf 1130496975293464602) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7047274597) (lf 765702099425329184) (lf 7047274597) (lf 7047274597)) (lf 3219847)) (node (node (lf 13745439023113) (lf 1116994970223034426) (lf 13745439023113) (lf 13745439023113)) (node (lf 11953940559313576148996) (lf 1130512370872401982) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1859763) (lf 7969885243834116915238) (lf 1859763) (lf 1859763)) (lf 426008)) (node (node (lf 6778429477) (lf 868424) (lf 6778429477) (lf 6778429477)) (node (lf 48933972254741) (lf 972867685371379720) (lf 48933972254741) (lf 48933972254741)) (lf 1148555360443678910) (lf 11543150636)) (node (node (lf 1958065) (lf 16643981418) (lf 1958065) (lf 1958065)) (node (lf 761941) (lf 8560289126291302236172) (lf 761941) (lf 761941)) (lf 3326271) (lf 102259413696564))) (node (node (node (lf 352267) (lf 116560447045686) (lf 352267) (lf 352267)) (node (lf 35738356244535) (lf 138002265882656) (lf 35738356244535) (lf 35738356244535)) (node (lf 61030076604459) (lf 972886377069330464) (lf 61030076604459) (lf 61030076604459)) (lf 125351036649483)) (node (node (lf 14631002258) (lf 9371981919621785370682) (lf 14631002258) (lf 14631002258)) (node (lf 1884359) (lf 1130531063107223622) (lf 1884359) (lf 1884359)) (node (lf 8523800663) (lf 8191327243009885143088) (lf 8523800663) (lf 8523800663)) (lf 981886979388424216)) (node (node (lf 15503646887) (lf 8412697198885266473044) (lf 15503646887) (lf 15503646887)) (node (lf 9003002018649834291348) (lf 1044931877552914440) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3162383) (lf 102266124582956)) (node (node (lf 3959857203) (lf 16844587016) (lf 3959857203) (lf 3959857203)) (node (lf 7181492323) (lf 6493992585651732906004) (lf 7181492323) (lf 7181492323)) (lf 3375445) (lf 119852807815220))) (node (node (node (lf 5570224147) (lf 8486529194683838267446) (lf 5570224147) (lf 5570224147)) (node (lf 17114325175) (lf 1130507971215212582) (lf 17114325175) (lf 17114325175)) (node (lf 17114718439) (lf 8560081973902582349860) (lf 17114718439) (lf 17114718439)) (lf 12214255627)) (node (node (lf 1279072873855795212) (lf 1144019866924793920) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 12175328513094792527882) (lf 747678904554258440) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1693419988130267224) (lf 999917876880851032) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 139646433034264)) (node (node (lf 58827831877675) (lf 15301640278) (lf 58827831877675) (lf 58827831877675)) (node (lf 66526426865737) (lf 999917870841004040) (lf 66526426865737) (lf 66526426865737)) (lf 3178785) (lf 116559775957036)) (node (node (lf 65425170161703) (lf 134705744510984) (lf 65425170161703) (lf 65425170161703)) (node (lf 107598678076773038304034852) (lf 972878684514615316) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3391845) (lf 125351037157428)))) (node (node (node (node (lf 1597573) (lf 139646433312820) (lf 1597573) (lf 1597573)) (node (lf 136902151184567) (lf 1130488178931875862) (lf 136902151184567) (lf 136902151184567)) (node (lf 128108608643271) (lf 7969786155846221561878) (lf 128108608643271) (lf 128108608643271)) (lf 3391859)) (node (node (lf 116558232961156) (lf 1026922976333332538) (lf 116558232961156) (lf 116558232961156)) (node (lf 13624713411) (lf 1103489672657010736) (lf 13624713411) (lf 13624713411)) (node (lf 2056437) (lf 7969786164642314584102) (lf 2056437) (lf 2056437)) (lf 819749693805658136)) (node (node (lf 15235063971) (lf 1144030862041055304) (lf 15235063971) (lf 15235063971)) (node (lf 7449862223) (lf 91262015504392) (lf 7449862223) (lf 7449862223)) (lf 2056413) (lf 16643981336)) (node (node (lf 95119232770189) (lf 9371972930014716657754) (lf 95119232770189) (lf 95119232770189)) (node (lf 122610379350171) (lf 8560027917512914272268) (lf 122610379350171) (lf 122610379350171)) (lf 3522869) (lf 9150611975841031946284))) (node (node (node (lf 882795696851353733) (lf 8486367065097252634678) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 103916399648923) (lf 1130511268944838682) (lf 103916399648923) (lf 103916399648923)) (node (lf 66527500738633) (lf 972867685371379744) (lf 66527500738633) (lf 66527500738633)) (lf 3441021)) (node (node (lf 48929945346057) (lf 981886980462428218) (lf 48929945346057) (lf 48929945346057)) (node (lf 15369674949) (lf 1130531062570352702) (lf 15369674949) (lf 15369674949)) (node (lf 958565) (lf 828759099868315690) (lf 958565) (lf 958565)) (lf 136347495333912)) (node (node (lf 125905692565637) (lf 1117018059967332424) (lf 125905692565637) (lf 125905692565637)) (node (lf 102762974726248130400518164) (lf 792724797103849480) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3219847) (lf 1116987273641361452)) (node (node (lf 1564839) (lf 1117018059967381604) (lf 1564839) (lf 1564839)) (node (lf 1826911) (lf 8559964871516177481748) (lf 1826911) (lf 1826911)) (lf 3440961) (lf 102261695397940))) (node (node (node (lf 11610988677) (lf 1026920777310191670) (lf 11610988677) (lf 11610988677)) (node (lf 69823216705567) (lf 1130494776941264932) (lf 69823216705567) (lf 69823216705567)) (node (lf 109412288167125515646877738) (lf 1044953867785797664) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 11543085067)) (node (node (lf 2214813717) (lf 954868679756546112) (lf 2214813717) (lf 2214813717)) (node (lf 40136939708425) (lf 1130534361910591562) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986667575) (lf 972881985465417790) (lf 7986667575) (lf 7986667575)) (lf 105557948629016)) (node (node (lf 7046750245) (lf 14227947604) (lf 7046750245) (lf 7046750245)) (node (lf 47834326425623) (lf 111063023042568) (lf 47834326425623) (lf 47834326425623)) (lf 3293455) (lf 105564659515436)) (node (node (lf 12282388643) (lf 134701583253512) (lf 12282388643) (lf 12282388643)) (node (lf 15504007363) (lf 8191093040436098662420) (lf 15504007363) (lf 15504007363)) (lf 3490133) (lf 7114129460))) (node (node (node (lf 10403094675) (lf 9371981917422762115126) (lf 10403094675) (lf 10403094675)) (node (lf 175926223028272) (lf 1103500667102363686) (lf 175926223028272) (lf 175926223028272)) (node (lf 16040927409) (lf 909828290805055524) (lf 16040927409) (lf 16040927409)) (lf 1026922976333217803)) (node (node (lf 4228128799) (lf 125357211287616) (lf 4228128799) (lf 4228128799)) (node (lf 14631395522) (lf 972858889278226440) (lf 14631395522) (lf 14631395522)) (node (lf 136904835801273) (lf 8560181070686570725444) (lf 136904835801273) (lf 136904835801273)) (lf 1035944469373550616)) (node (node (lf 12550774955) (lf 17046683734) (lf 12550774955) (lf 12550774955)) (node (lf 12691760790363645214744) (lf 1071984262045827080) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3195179) (lf 9371900847131911159852)) (node (node (lf 11437512784544503578646) (lf 1130493675819008012) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 128108474179749) (lf 7969885233938512265236) (lf 128108474179749) (lf 128108474179749)) (lf 3539301) (lf 14630469684)))) (node (node (node (node (lf 106663500726404) (lf 837769592020877366) (lf 106663500726404) (lf 106663500726404)) (node (lf 136352328261814) (lf 1130500273559961622) (lf 136352328261814) (lf 136352328261814)) (node (lf 9076870068535266394278) (lf 972862187813208090) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3375481)) (node (node (lf 84022336846697872777953286) (lf 1144016568389795898) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 14161600707) (lf 1130514568956166192) (lf 14161600707) (lf 14161600707)) (node (lf 2056439) (lf 891813892429758502) (lf 2056439) (lf 2056439)) (lf 11543085080)) (node (node (lf 15235113123) (lf 14630469704) (lf 15235113123) (lf 15235113123)) (node (lf 6107619411) (lf 108856349032456) (lf 6107619411) (lf 6107619411)) (lf 1810621) (lf 1144039658134208536)) (node (node (lf 846773498580123812) (lf 1144034160576118874) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 120410684874907) (lf 828755799320117260) (lf 120410684874907) (lf 120410684874907)) (lf 3522871) (lf 100060390408244))) (node (node (node (lf 581639) (lf 100061330079798) (lf 581639) (lf 581639)) (node (lf 9224227824150620029082) (lf 1130525562596212762) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15638257893) (lf 972868784883023904) (lf 15638257893) (lf 15638257893)) (lf 3359103)) (node (node (lf 48930482233353) (lf 12483117114) (lf 48930482233353) (lf 48930482233353)) (node (lf 1026937276495052932) (lf 1103500669115629636) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2007269) (lf 855785096081817648) (lf 2007269) (lf 2007269)) (lf 954863182198259736)) (node (node (lf 125355399856260) (lf 1144040757645852744) (lf 125355399856260) (lf 125355399856260)) (node (lf 121510599237829) (lf 972868784883023880) (lf 121510599237829) (lf 121510599237829)) (lf 3318163) (lf 819749695953223724)) (node (node (lf 1450033) (lf 137999045009434) (lf 1450033) (lf 1450033)) (node (lf 17047478490) (lf 8559982885914686996500) (lf 17047478490) (lf 17047478490)) (lf 3195205) (lf 954868679756480564))) (node (node (node (lf 3288473613) (lf 119858981978166) (lf 3288473613) (lf 3288473613)) (node (lf 12953575611) (lf 1103489671851704356) (lf 12953575611) (lf 12953575611)) (node (lf 7315693613) (lf 7305658340891777351716) (lf 7315693613) (lf 7315693613)) (lf 105557411659787)) (node (node (lf 6241345557) (lf 1035933474257174592) (lf 6241345557) (lf 6241345557)) (node (lf 57730333745221) (lf 1130534363252768862) (lf 57730333745221) (lf 57730333745221)) (node (lf 17114783975) (lf 909834889216999492) (lf 17114783975) (lf 17114783975)) (lf 1026926274868150296)) (node (node (lf 3288637449) (lf 9150611997831264501844) (lf 3288637449) (lf 3288637449)) (node (lf 103367511432038389123694614) (lf 130854232637448) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3408153) (lf 954857684640268332)) (node (node (lf 1387172460461703204) (lf 16845832200) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 59930430971973) (lf 7305658332095684329492) (lf 59930430971973) (lf 59930430971973)) (lf 3178841) (lf 981901273039798324))) (node (node (node (lf 12013723795) (lf 864793387868880954) (lf 12013723795) (lf 12013723795)) (node (lf 106115557171377) (lf 1130500274902138922) (lf 106115557171377) (lf 106115557171377)) (node (lf 1007735) (lf 1071957877390688292) (lf 1007735) (lf 1007735)) (lf 116555346771979)) (node (node (lf 6375596059) (lf 139650862661696) (lf 6375596059) (lf 6375596059)) (node (lf 13624713357) (lf 693636807732150280) (lf 13624713357) (lf 13624713357)) (node (lf 1121530463204868280) (lf 8560289158177139441734) (lf 1121530463204868280) (lf 1121530463204868280)) (lf 704536)) (node (node (lf 26941055131685) (lf 126450951569494) (lf 26941055131685) (lf 26941055131685)) (node (lf 2031833) (lf 8559955859918876213260) (lf 2031833) (lf 2031833)) (lf 3375405) (lf 94565114232876)) (node (node (lf 101717107957927) (lf 1130507969470382092) (lf 101717107957927) (lf 101717107957927)) (node (lf 1099005867796758692) (lf 7969687076654419230742) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3457383) (lf 15435874356)))) (node (node (node (node (lf 4630618117) (lf 8486340043499488362550) (lf 4630618117) (lf 4630618117)) (node (lf 34638576050203) (lf 1130525562327777302) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076870067985174806694) (lf 7453250302382673575962) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473785)) (node (node (lf 12215050386) (lf 12482953274) (lf 12215050386) (lf 12215050386)) (node (lf 1613893) (lf 1130534360165761072) (lf 1613893) (lf 1613893)) (node (lf 2056419) (lf 1044936279760633894) (lf 2056419) (lf 2056419)) (lf 100059182432280)) (node (node (lf 55528894275619) (lf 1117012562409111624) (lf 55528894275619) (lf 55528894275619)) (node (lf 14698569923) (lf 792723697592205320) (lf 14698569923) (lf 14698569923)) (lf 14093884496544902529118) (lf 819749693805723692)) (node (node (lf 846773498580074636) (lf 139653278580836) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 9224362949183415074970) (lf 7969786150348663422988) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3473723) (lf 1026920777309929524))) (node (node (node (lf 4899151881) (lf 1035927976699035702) (lf 4899151881) (lf 4899151881)) (node (lf 12685107373) (lf 138000118136864) (lf 12685107373) (lf 12685107373)) (node (lf 136355080093924) (lf 118759604551712) (lf 136355080093924) (lf 136355080093924)) (lf 3473791)) (node (node (lf 6107389979) (lf 9150611983537613340730) (lf 6107389979) (lf 6107389979)) (node (lf 98530627489893313900199942) (lf 1130514570432561222) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121147495) (lf 7305793455477668479024) (lf 8121147495) (lf 8121147495)) (lf 100062672109592)) (node (node (lf 6912663591) (lf 1035944469373567060) (lf 6912663591) (lf 6912663591)) (node (lf 9003002018649834406084) (lf 1044928579017981960) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3547567) (lf 819749697295401004)) (node (node (lf 1450157) (lf 137998104625160) (lf 1450157) (lf 1450157)) (node (lf 17047478490) (lf 972858889278324756) (lf 17047478490) (lf 17047478490)) (lf 3162443) (lf 105560230330420))) (node (node (node (lf 1204243) (lf 126456051843126) (lf 1204243) (lf 1204243)) (node (lf 17114341567) (lf 1130496976098770982) (lf 17114341567) (lf 17114341567)) (node (lf 69826438324303) (lf 7969759141945038684196) (lf 69826438324303) (lf 69826438324303)) (lf 125351036878859)) (node (node (lf 6241394701) (lf 954868679890862144) (lf 6241394701) (lf 6241394701)) (node (lf 12101532535098123534344) (lf 675621309442588680) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 66528440295513) (lf 909835988728627270) (lf 66528440295513) (lf 66528440295513)) (lf 116553870278680)) (node (node (lf 1333122667527847972) (lf 1144030862041235540) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 48934106603545) (lf 1044942872669356040) (lf 48934106603545) (lf 48934106603545)) (lf 3391773) (lf 94565114118188)) (node (node (lf 1499191) (lf 138002265882632) (lf 1499191) (lf 1499191)) (node (lf 107598678076773038304280644) (lf 828759098391920660) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277151) (lf 116555346772020))) (node (node (node (lf 1220629) (lf 8412580091001303466042) (lf 1220629) (lf 1220629)) (node (lf 106115624272048) (lf 1103490771766001706) (lf 106115624272048) (lf 106115624272048)) (node (lf 1007715) (lf 8191246171619522560036) (lf 1007715) (lf 1007715)) (lf 119853881704459)) (node (node (lf 4362346521) (lf 9371981922920320254016) (lf 4362346521) (lf 4362346521)) (node (lf 1810573) (lf 792716001010696200) (lf 1810573) (lf 1810573)) (lf 1007707) (lf 136347495612440)) (node (node (lf 11068262641749675245580) (lf 125358956118106) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 52232909905995) (lf 7969687071156861091852) (lf 52232909905995) (lf 52232909905995)) (lf 3506477) (lf 8486484153190006341676)) (node (node (lf 100617327796375) (lf 1103509461450686476) (lf 100617327796375) (lf 100617327796375)) (node (lf 61029942616103) (lf 1044917583901622294) (lf 61029942616103) (lf 61029942616103)) (lf 3441003) (lf 1035953265466703924))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1117019159478976564) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 9076626847213796245654) (lf 1130494775867523092) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 108203214782563847118798886) (lf 6494001593950499291158) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342703)) (node (node (lf 10000416900) (lf 954865381221662778) (lf 10000416900) (lf 10000416900)) (node (lf 5033746499) (lf 1130534359763107882) (lf 5033746499) (lf 5033746499)) (node (lf 679987) (lf 8560054953404329705510) (lf 679987) (lf 679987)) (lf 17046683659)) (node (node (lf 11208532131) (lf 1026937269984591944) (lf 11208532131) (lf 11208532131)) (node (lf 7449731147) (lf 101165404733448) (lf 7449731147) (lf 7449731147)) (lf 1007725) (lf 15301640216)) (node (node (lf 97318390292645) (lf 8486529214475047567450) (lf 97318390292645) (lf 97318390292645)) (node (lf 104576584825608357357961242) (lf 1044912086343483404) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3424565) (lf 139649520484396))) (node (node (node (lf 11074183301) (lf 8043645207327418089526) (lf 11074183301) (lf 11074183301)) (node (lf 11585104749883086422042) (lf 1130500273828397082) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 66527500755017) (lf 101166075904032) (lf 66527500755017) (lf 66527500755017)) (lf 3375485)) (node (node (lf 48929945346069) (lf 1144016568389910586) (lf 48929945346069) (lf 48929945346069)) (node (lf 14295802051) (lf 1130514569895690302) (lf 14295802051) (lf 14295802051)) (node (lf 1728691) (lf 8560181054193896308774) (lf 1728691) (lf 1728691)) (lf 125351036878872)) (node (node (lf 55528894341157) (lf 16643981384) (lf 55528894341157) (lf 55528894341157)) (node (lf 102762974726248130400632900) (lf 999889283538255880) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1148555360443547838) (lf 1026915279751774252)) (node (node (lf 1400999) (lf 17046683754) (lf 1400999) (lf 1400999)) (node (lf 14832853205) (lf 675621310113693716) (lf 14832853205) (lf 14832853205)) (lf 3350935) (lf 954865381221548084))) (node (node (node (lf 614411) (lf 8412670160794827784246) (lf 614411) (lf 614411)) (node (lf 69823350956091) (lf 138003205521440) (lf 69823350956091) (lf 69823350956091)) (node (lf 109412288176133265261609034) (lf 1044943972181000224) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 7113736203)) (node (node (lf 14631256219) (lf 1116994970223198266) (lf 14631256219) (lf 14631256219)) (node (lf 15436669122) (lf 1130534361642156102) (lf 15436669122) (lf 15436669122)) (node (lf 8523800631) (lf 882809992917844030) (lf 8523800631) (lf 8523800631)) (lf 12482723864)) (node (node (lf 126456052375714) (lf 981901274113589332) (lf 126456052375714) (lf 126456052375714)) (node (lf 52232775721031) (lf 104465953177608) (lf 52232775721031) (lf 52232775721031)) (lf 3211535) (lf 8412553061706957799468)) (node (node (lf 3557187603) (lf 134701180551176) (lf 3557187603) (lf 3557187603)) (node (lf 15504023779) (lf 828752501322055700) (lf 15504023779) (lf 15504023779)) (lf 3391829) (lf 589876))) (node (node (node (lf 3422773267) (lf 1026920777712959542) (lf 3422773267) (lf 3422773267)) (node (lf 1144019871287689398) (lf 1130511269750145062) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1958119) (lf 855785095276511268) (lf 1958119) (lf 1958119)) (lf 1026920777309929483)) (node (node (lf 1279072873453092876) (lf 119859653066816) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 12175328519692063694858) (lf 792714901499052040) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 136905775456473) (lf 1044953873154637912) (lf 136905775456473) (lf 136905775456473)) (lf 116554004594712)) (node (node (lf 10994520700901422022666) (lf 15435874390) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 48933972287513) (lf 1044953867785797640) (lf 48933972287513) (lf 48933972287513)) (lf 3227943) (lf 8412670155297269645356)) (node (node (lf 65425170161687) (lf 138004279394312) (lf 65425170161687) (lf 65425170161687)) (node (lf 128108474425541) (lf 999900282278887444) (lf 128108474425541) (lf 128108474425541)) (lf 3424613) (lf 126450683002932)))) (node (node (node (node (lf 1335443) (lf 1144050653250650164) (lf 1335443) (lf 1335443)) (node (lf 12886417590) (lf 137998775877654) (lf 12886417590) (lf 12886417590)) (node (lf 135805324288199) (lf 8560262110191096102934) (lf 135805324288199) (lf 135805324288199)) (lf 3424627)) (node (node (lf 14228299908) (lf 1035930175722291258) (lf 14228299908) (lf 14228299908)) (node (lf 14161584323) (lf 1130511270421233712) (lf 14161584323) (lf 14161584323)) (node (lf 2007267) (lf 8560081975002093977638) (lf 2007267) (lf 2007267)) (lf 864785690750451736)) (node (node (lf 12013854883) (lf 704584) (lf 12013854883) (lf 12013854883)) (node (lf 1728595) (lf 12348293128) (lf 1728595) (lf 1728595)) (lf 2056381) (lf 17046683672)) (node (node (lf 103915728511141) (lf 1035947768177016922) (lf 103915728511141) (lf 103915728511141)) (node (lf 122610245066955) (lf 828753600296828940) (lf 122610245066955) (lf 122610245066955)) (lf 3359031) (lf 9371972904725949218860))) (node (node (node (lf 73735) (lf 864791191127326774) (lf 73735) (lf 73735)) (node (lf 103916399583387) (lf 1130512368456482842) (lf 103916399583387) (lf 103916399583387)) (node (lf 8121032805) (lf 1044925280483049504) (lf 8121032805) (lf 8121032805)) (lf 3473789)) (node (node (lf 18143619751945) (lf 9371927876426256826426) (lf 18143619751945) (lf 18143619751945)) (node (lf 14295801989) (lf 1130534361105285182) (lf 14295801989) (lf 14295801989)) (node (lf 958549) (lf 7969786166841337839658) (lf 958549) (lf 958549)) (lf 139646432870424)) (node (node (lf 94569074278532) (lf 1144039658134208584) (lf 94569074278532) (lf 94569074278532)) (node (lf 121510599237843) (lf 101166210138120) (lf 121510599237843) (lf 121510599237843)) (lf 3227907) (lf 1144008871808237612)) (node (node (lf 1958055) (lf 1144039658134257764) (lf 1958055) (lf 1958055)) (node (lf 69825364451415) (lf 6051225691885624573972) (lf 69825364451415) (lf 69825364451415)) (lf 3522881) (lf 1116994970222805044))) (node (node (node (lf 11543879812) (lf 1035927976699150390) (lf 11543879812) (lf 11543879812)) (node (lf 11732417495893935570974) (lf 1130496975964553252) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 109412288176132714901618730) (lf 1044957166320730144) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 94565113888779)) (node (node (lf 2214813709) (lf 105558888218688) (lf 2214813709) (lf 2214813709)) (node (lf 57730333745223) (lf 1103503968992739416) (lf 57730333745223) (lf 57730333745223)) (node (lf 17114800375) (lf 1044939579503476798) (lf 17114800375) (lf 17114800375)) (lf 954868679756480536)) (node (node (lf 3288653833) (lf 136353669906516) (lf 3288653833) (lf 3288653833)) (node (lf 52232641372183) (lf 118759604551688) (lf 52232641372183) (lf 52232641372183)) (lf 3326223) (lf 8412580083304722071596)) (node (node (lf 12282388627) (lf 138000118136840) (lf 12282388627) (lf 12282388627)) (node (lf 1035953273856082082) (lf 8560027921910960783380) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3539285) (lf 136347495497780))) (node (node (node (lf 12013707411) (lf 1116992771199942710) (lf 12013707411) (lf 12013707411)) (node (lf 175926223028256) (lf 1130525563401519142) (lf 175926223028256) (lf 175926223028256)) (node (lf 1958065) (lf 972878685588357156) (lf 1958065) (lf 1958065)) (lf 102261695397899)) (node (node (lf 6375612447) (lf 126456722931776) (lf 6375612447) (lf 6375612447)) (node (lf 1663173) (lf 999880487445102600) (lf 1663173) (lf 1663173)) (node (lf 1121531563521933528) (lf 8560262135479863541828) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 116555346771992)) (node (node (lf 102815948431523) (lf 1035953265466703958) (lf 102815948431523) (lf 102815948431523)) (node (lf 16644776148) (lf 6051198665889813790732) (lf 16644776148) (lf 16644776148)) (lf 3244331) (lf 11543429164)) (node (node (lf 11437512780695877238806) (lf 1130494775330652172) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1099005867797004484) (lf 8191327227616722354196) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3359079) (lf 1026940568519524404)))) (node (node (node (node (lf 872488965) (lf 8043618185729653817398) (lf 872488965) (lf 872488965)) (node (lf 16644571321) (lf 1130507970141470742) (lf 16644571321) (lf 16644571321)) (node (lf 8781695141208057757862) (lf 1044919782924877850) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3408249)) (node (node (lf 84023517438318590189256710) (lf 116560715481146) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 15235342531) (lf 1103500667773452336) (lf 15235342531) (lf 15235342531)) (node (lf 2023651) (lf 909828290939273254) (lf 2023651) (lf 2023651)) (lf 1026915279751708696)) (node (node (lf 8338730055520019054755) (lf 1026940568519524424) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698586323) (lf 118753161641992) (lf 14698586323) (lf 14698586323)) (lf 137455329837244) (lf 126450951569432)) (node (node (lf 792728653582860428) (lf 126459138850916) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9224371956933029675210) (lf 7453250294686092181516) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3359035) (lf 954863182198259764))) (node (node (node (lf 4899020805) (lf 981884780365283382) (lf 4899020805) (lf 4899020805)) (node (lf 9224218816401005428890) (lf 1130531060154433562) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 136904835916005) (lf 104465953177632) (lf 136904835916005) (lf 136904835916005)) (lf 3383707)) (node (node (lf 10330573011789929414664) (lf 136351925076026) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1630279) (lf 1103509465208782916) (lf 1630279) (lf 1630279)) (node (lf 2007253) (lf 909828291610361904) (lf 2007253) (lf 2007253)) (lf 100061329932312)) (node (node (lf 1026915284114751620) (lf 136347495776328) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121510599237781) (lf 1044926379994693640) (lf 121510599237781) (lf 121510599237781)) (lf 3416479) (lf 100067101294636)) (node (node (lf 4362477613) (lf 138001460928574) (lf 4362477613) (lf 4362477613)) (node (lf 1827034) (lf 738671705165398036) (lf 1827034) (lf 1827034)) (lf 3162439) (lf 105558888153140))) (node (node (node (lf 2214731785) (lf 981884781439172662) (lf 2214731785) (lf 2214731785)) (node (lf 140200686117051) (lf 1103490771363348516) (lf 140200686117051) (lf 140200686117051)) (node (lf 1957999) (lf 7969741127546529169444) (lf 1957999) (lf 1957999)) (lf 116553870114827)) (node (node (lf 6241345549) (lf 105560230395968) (lf 6241345549) (lf 6241345549)) (node (lf 48933166948361) (lf 666609712007053320) (lf 48933166948361) (lf 48933166948361)) (node (lf 17114783927) (lf 972885284000301124) (lf 17114783927) (lf 17114783927)) (lf 105560230330392)) (node (node (lf 7046832165) (lf 9150621005030519259220) (lf 7046832165) (lf 7046832165)) (node (lf 1777753) (lf 1044939574134423560) (lf 1777753) (lf 1777753)) (lf 3490073) (lf 981879282807144492)) (node (node (lf 1387172460461703188) (lf 138001460477960) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 59930430971941) (lf 7969741118750436147220) (lf 59930430971941) (lf 59930430971941)) (lf 3359067) (lf 14227767348))) (node (node (node (lf 14161207443) (lf 864793388808405050) (lf 14161207443) (lf 14161207443)) (node (lf 869299194305118384) (lf 138001058709546) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 974947) (lf 7969876235535350530084) (lf 974947) (lf 974947)) (lf 704523)) (node (node (lf 4228112407) (lf 1026926275271098432) (lf 4228112407) (lf 4228112407)) (node (lf 14832722061) (lf 82465519747080) (lf 14832722061) (lf 14832722061)) (lf 2056315) (lf 125351037157400)) (node (node (lf 26941055131661) (lf 136347495776342) (lf 26941055131661) (lf 26941055131661)) (node (lf 16644776148) (lf 6051225687487578062860) (lf 16644776148) (lf 16644776148)) (lf 3391789) (lf 1116987273641639980)) (node (node (lf 105015777091751) (lf 1130512367516958732) (lf 105015777091751) (lf 105015777091751)) (node (lf 1892455) (lf 738672804677025814) (lf 1892455) (lf 1892455)) (lf 3539303) (lf 868404)))) (node (node (node (node (lf 4630683653) (lf 837769593363054646) (lf 4630683653) (lf 4630683653)) (node (lf 32439015923739) (lf 137999044313114) (lf 32439015923739) (lf 32439015923739)) (node (lf 1908841) (lf 882806692369694746) (lf 1908841) (lf 1908841)) (lf 3506553)) (node (node (lf 1491095) (lf 1026922976333447226) (lf 1491095) (lf 1491095)) (node (lf 55530236715075) (lf 138001461477438) (lf 55530236715075) (lf 55530236715075)) (node (lf 2056403) (lf 1071957877524906022) (lf 2056403) (lf 2056403)) (lf 105557411659800)) (node (node (lf 3557138469) (lf 1144034160575987784) (lf 3557138469) (lf 3557138469)) (node (lf 14698569875) (lf 101166075904008) (lf 14698569875) (lf 14698569875)) (lf 14093884496544902529086) (lf 837764092583641132)) (node (node (lf 1450155) (lf 15435907174) (lf 1450155) (lf 1450155)) (node (lf 1810525) (lf 855785093665898508) (lf 1810525) (lf 1810525)) (lf 3506491) (lf 1035927976698888244))) (node (node (node (lf 79791760533807327459983364) (lf 100062672257078) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12953559213) (lf 138000520839200) (lf 12953559213) (lf 12953559213)) (node (lf 61030211084363) (lf 972881979022753824) (lf 61030211084363) (lf 61030211084363)) (lf 3539327)) (node (node (lf 85232590957989897410068490) (lf 9371972912422530613306) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 98531217785703672605851654) (lf 1103500669249847366) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121147479) (lf 7969876242132420296752) (lf 8121147479) (lf 8121147479)) (lf 1144014369366392856)) (node (node (lf 10847144912192639614982) (lf 116555346788436) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 9003002018649834406036) (lf 101166881308680) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3383707) (lf 9150404810258172526636)) (node (node (lf 1581233) (lf 137998641561608) (lf 1581233) (lf 1581233)) (node (lf 1859683) (lf 999880487445200916) (lf 1859683) (lf 1859683)) (lf 3195211) (lf 1116998268757737524))) (node (node (node (lf 1543675923) (lf 12214681654) (lf 1543675923) (lf 1543675923)) (node (lf 12819325111) (lf 1130500274633703462) (lf 12819325111) (lf 12819325111)) (node (lf 1648378493627318350) (lf 828759099465662500) (lf 1648378493627318350) (lf 1648378493627318350)) (lf 139646432870411)) (node (node (lf 6241296397) (lf 116561118134336) (lf 6241296397) (lf 6241296397)) (node (lf 1663051) (lf 693635708220506120) (lf 1663051) (lf 1663051)) (node (lf 13872496543863466164312) (lf 972886383511928902) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 589848)) (node (node (lf 1333122666856742920) (lf 9372062998708729348180) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 66526426882121) (lf 972886377069330440) (lf 66526426882121) (lf 66526426882121)) (lf 3440925) (lf 1116987273641525292)) (node (node (lf 34638307680295) (lf 134704670638088) (lf 34638307680295) (lf 34638307680295)) (node (lf 107598678076773038304280612) (lf 7969786154746709934100) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3318163) (lf 1117009263874179124))) (node (node (node (lf 3556974613) (lf 8486367067296275890234) (lf 3556974613) (lf 3556974613)) (node (lf 106115490054320) (lf 1130512369530224682) (lf 106115490054320) (lf 106115490054320)) (node (lf 1007699) (lf 8560181053094384680996) (lf 1007699) (lf 1007699)) (lf 15301640203)) (node (node (lf 35736342700049) (lf 1116998268758081600) (lf 35736342700049) (lf 35736342700049)) (node (lf 14832672909) (lf 101165136265224) (lf 14832672909) (lf 14832672909)) (lf 1007675) (lf 139646433148952)) (node (node (lf 11068532859376786292772) (lf 126458467762266) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 52232909905947) (lf 8559982881516640485388) (lf 52232909905947) (lf 52232909905947)) (lf 3522861) (lf 125355869110316)) (node (node (lf 105015642742935) (lf 1130534357749841932) (lf 105015642742935) (lf 105015642742935)) (node (lf 57731273252903) (lf 6125057705276382412822) (lf 57731273252903) (lf 57731273252903)) (lf 3457387) (lf 125351439925300))))))
set_option maxRecDepth 524288 in
private def p23369 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x373c6e985209b9f13dc6a8848d093a37446e78503131e0ebc4ba4dd18a0626241d789709b9f10dc1f84d53951213dc6e78d511aa618e26e7c5030fe22ab61d787e88a6f131c27b84ab0a6e2ab427086171aa718ac2cc8daa955b123424e841f085e0fc43ff45378956072429b4a89839213dc2808a89136612ac260853710192a260e48501101a12c428084f70446165c31b8583155a2a7c0d681a3101a298c544814903a92ab6286848d093a140424f880d0e3607540eb8119024a01f404189af12ba0fc4276833e8b53123424e84f70a0214141348267136e373c0e482230b2e166c2d086370c3616c42c185a90c2a164c31f8dd11baa2ab440681d5023204944d7843b07e12ab627b81c90446166c30d85930b2e18dc2c189b71aa634ac0a48151027a075455684391009375627b8501136635446e9c5011366140c4c983af12ed374626084e103d605441364dcf8a0a140413482671456285c28186bd019601b45048dcd814a275a6e5c45708e5186630d86189b9315340284a17945604e450b45c78c56171a6e3c4b10146075a6dfc4b1038a075a68ac2ed154d24061348505120236fc68a4dc58a0a24044404dc3944628ac25084950a0a283410581e31202207a6e0c273145124062808dc1048a092c4804dc18a0221c4123882e9aa736ac1368d530b2d36fe124881e9b7b07140ea4dbb954e0c1c5574db78842342a6d7c06d019136ae0e4824b044518d631b86351ac1360e25581c50446165c31b861509c1344e5128445146106ee0d681bb14c6053c4ea4a119a26270a0ddc1bb036204024f6c309060a36da2b2c06d1ad114d62588534837706c40dd4535838a36d20ddc1bb0a6a15946b4800f001204bc50345659b5628340748a0e8a6b06ec2818501027214c407a80e9077a2922298c14f1385025604a806300be2802296c16900a2360c2b642c38aca27b44f841bb9ae204040a781bb060e0c2c29541bb9ae20404508814f00b600cc0d489cf008a01442a3854d0a5a14d42df8605037605dc16189bc837700cc6b8804500a2152429885670a8e14b42b681030a0a14040b484450a56100c09f81dd037609a413342c3808a0bcc4ee844508be0fdc20189db05860a041724a4f8a062a046928a7e942304040a789c4940f05240a789c88acb05ec0bb8a4e8a57140c4ee8d2513b504060d6810103f2026409c8a23147601ac0668a06820306b42b2852b142204040758a3a8acb01140d48a5c8a5701644e54101835a28440188d711b7201442a285490a5614c42b28551147636ec6d780310a0a140404a81dd04ce09a40804dbb8152272a6dcc503060e0c2c6dbca6b1a4a29a26d7c05d00c636ba6dac1d51a8e088a6d9c6370b2d36c602c805505e626f26d7cd69144527de2818d2505e627da6d6c4b103aa357c2704dab81d603c450f49ed82ea27b255eca6b08062af26d4c2f313dd369e2818a231462100c6928a2e9a1b12242858d0d0c1535f61ef84891afa178a6d2c5450c46150a6d1c30706162af26d0c5311b3f15240284d9d8c2616e26cdc033006a29a26ccc5030a020ef26cbc503060e0c2c6caca951a4a2a4a6c9cd25158136466bd8a289b1f033c51e45818aa2184c2a441bb80a215340dd85350b01363602180451449362e22c87289b1304944b24d878a0a140413981f704cd361628781a9033116de31185b69b0718942a34d818a1e14142808267034609fa6bfc023009d35f631b860a9af318e42fdc62b0bf504e628285031af104c6098800b027135ee2828503018d35e603980ca9aef00840274d758a060c241828ac71a4a2b326b8c1ad034629cc6b88a9c9ae7107c2394d71829e27a26b7c14f153935b625d851f1a0a137a6b5c00d002604ba29fc51f0c6a14fc313c6270a1535a628285030195341e25d8d068b2b1194292453d8a7a165229bc2230b2e166429f85370b0618542c881d509c205340f54d479a8e165a6b3c10f022212a26b2c4bd084e137a6b1c0bd01c5358625d8d4a9a6f34dc2cb4d5f8c2e357631585848a73186429c85ad04d9356e0da826c9ab3132415d83509aaf134c259820d09e534d62598d349aab043400a4d538a7e16a26a8c4c70a41353e2d4858f8c6e163a6a6c2630775352e27c85208b0f161c13785390b59352631a8d478c6e160a68dc50b1a36161a271c4ab09c5351604981ec9a87070c09e81ea8c1f183c24445c98c3617222ebc5d70c6e156a2abc501099e149229dc53b0aad35061b08b5e9a7f00f41b08b009a7b00f45a54d3b8bb617842cf4d398c6e175a69bc6370c2934d621c84ee8ba318dc2e84d339a5a12a2698c55f1a5f186c2c34d2d801e00441e7435381260d4a1f7c4b507dd34ae263824903d534a6257835906220c9a693c235035208da692c29305d9348e03580869a43021c0078134846f141411b4d1f8a02154e11f8516881f180c2a9440d881a103c2544d1d8a16179c68dc61b0c590436085810d09513466038832089eb12cc27a4d178966133c2794d158a0214144644d1393ba0e044f14d1185160b0a687c50b04da18a431585aa9a1b18dc3134d0b895613841ef8d098c2e179631585e49a0f138428f8d058c2a340e31b86349a0312ac25f836309c533fe03d80c499fb12ac26084e299f70c6418d801499f312ac271847b03a933de27f81c9048a088226fc4ab09bd) (q (ReplayFast.packedGroup 6 0x77c16683af057904060808a62858729a40a78a9283bf140428288c5027a0942099c13303be069c0d68a7883bf04cc0ef81a9033e29940a78a8a83c335c455741df826629e40d18d92826700140d2885901ea010c017850f0a060bb4009800d05020a340ef81a70342354c53d8a7500320b3402c8a2100a201242a281990c46150c2d9804b054a0b0c1e8813283bf077c0cf81e086f70bcc4f941e1834a140428281e10a3602f445c41e19ade29ca0efc1a5150e077c0298a20802f005c02541df8a36069442c804301ea00bc028854d0bbe18146a98a5d0806118a002c381000a2a9c0d681a31b0d00161c08ab91502069456689b906f60dfc42c80f5008600bc27b85010a0a087428d88c90882110c0ef81a1152a0164028854b0c06168c12881dd03c200120efc1a507022b3428d8ab91502087442c80f5008600bc0ef8a6b00a1001604f800494d7140428280390d95077e1c08a6b0a02146c282821d1192110c22089b906f60dfc07a84f70a96180c2d181df04a12ae60d28859008603d40178381033e2a5402c81a7159a06a4553851b15660fdc1628abc956701442a685df0c0a118a547c14f14dd06960d2846f08d62a640ad8ad2834b0e0405e8503034a3494177846b1b022a3c55982d915892a3e16982cd1571299e01783091b42299a4f9c05900a627ca533c02f0b720afc1668a67029e2a3a6c9ca751b23053c52e41a5835e06946c3ca95029e29aa6c0c5051115284e235841892c7140c2808a7914262a0c543834f0a36258a54fc2f313f5293617989fe948f2aac4fa83811499288654189f107022882521ca43148e2a7a50ccd2503ca2a9a2a7c54f00a1001650e83811431000e00180049aeb140c5528aab1a4a0e045534d53949e0e045414d138a360942174c43502690b8604a8d131471079e22282e8800b11141724003843a000c00280bf05c205aa0f0c1e703c2343268acd2515952aa62228d14953f368c5638303159929361798aa6948f033c4fb4a3b9a4a2a9250fcd9315951056162847108290b9e2018a1e83cb111417341df83ca077c6864a33888a22b2306c62b0c1a122240bc5030a02141440b8245049222ba413c5030a02141441388eb049621e24f7c17302ee05d44f78d7f149928a60e0827a8e372a1c38d8a5a94430bcc54049ed8a0627b250fc2cd057d21661868d74902f140c280850510b2091c40b4a1b8c06168a38dc1090e35285e098813502120662500c19f14b927066d28050936f042409749b58a8e0142438ca75043a2a2a38dc505030e05c238cc9c1136d1c5e02281668d5712ac6a94599836e09c22a8c24704d902566bd8094894318ac2cc409593861284513815b146e28a404a848d89da0dd204ac4a1144e0554510815b146e02545008027029e288c083813507da1434246849f067a023a250c9c30aa237042a88095140226d429084a1092a14042828717141a0814105820d143e02a438d86c90e321aac0e281d70b1a16c43108d5302b228840138107038204ba38bc095140201ac50b8a2302961c5a2a8c5210aa2068c4388a17094212541018a2302a628dc2768216942f14840fd8a2890e3068c0d08dc28f7b0a2c16045518aa211c451b47179442161601380868aa3123424a841f09de085c5144191832235fa04aca29012a270a126c6190b59025612680950a42140428287ad101a1ef43558247014a28ac0fc8a0c849b28a44e1824d012a148410b8551014a02cc5068a3303f613b45118153146d154627b85010a0a1c6c36486d7048e14d2126c0950a4214042828a29138605540a58a271446361c0fd8a2b141a029438d86c9048e1b5a04ac9c30a4228a4106807d136a14042828a170e361b2432386ab0e32025431586171aa610a40ad815902a61c5c5138a211446050c0e08871025d02560e2802f136a14840ee84f70b0a16640ea8223044e046c08f814b049a05a4511856f03f6184c50685510129285e0578a1e9203288c0a78a2690e301f4286848d093e00ac1a185a98a621aac04087dc8a6301fc04286ee8a4314844808d7b10e2280429885a9015e270a507c4e11407142c30b862b0c5115ae2c486090ad5240629089011b8a090c2878a0304f6287c09c8a0f03c6068451d4a0390e2287c5018139141e271405286bc90e3140c2828daf10e12826301854a9383282450780b51381282605680ab138926de50d8a4701522782438c5310a42159450685a9138602a450f45a98a021af4125871a8acb01ac04e45318a6235ec04f8a0c8a63141440f86c90126228a290c5050a4214c450b8a2b0aca28246e686c88a63141429087ad0a6235ec2828a0100fe1b22298c565145215942cb8a27035a14c451145978a02141413982668a4313dc2908597023214d43d045978b2e16a42908d91035220bc139850f09ee06543d0873d0962071408f8db48b2f2a7c29087a1136e285c290850110e2123424e84f7038a088c2cb86370b0618540ea81d70232049443383f1083e354c43784ed0d7a029c5544d5389761382290c5a909ee140428281c90a4204646a98267136e36d43de4d539aa6360454f4d53951209cc0d681b1020235ec2988a26951335ec51541018202297a2ecc6390a6f18ac2ec45219512131c0e484f70a6e354c25882230b2e166c2d086370c3616c42c185930c7e07540f58125027a) (ReplayFast.packedGroup 6 0x11bc6bd819f000b0004170400381ee03ec50e813914690006000805700b228fc0d1800500ba00e40f080030002014c4fa82f3154e1114281803b12350016002805d8002016402b8a3f0002015c0ef403988de000402c805d1516001610e80010006140c28280390d8900060338001000a01a46b881ad00c2053c6dc40058002019c001850f0a061404282800500d2018405f821d115a22bc22e827b1496035e1358878817f000403485031b760784692830b148501a60d78d99017e2a3c03440bf800201a40a789ec80d3019c000806906fe0c140f340698002019c18481e6800b0004033800510b20184034830b060e36642818a1e80d32a1c0d3814f14e501866cb8a9c800b00040d58005149e0c146cc8a82800b05ac002405d835629d2000c06700ba000403081ad020101860d8800180ba000c021802f0a0610540f281a700a2151c31285590ada16fc1bd840101ae01a420a8043043a02fc000806102ce05cc0bb8175088604fc09940d788020dec20a8043005e017402885470c4a16fc2a286230a86000c07a81e101ae2a9c17982c313e903d6200837b082a010c017805d03ca069c02885470c4a16fc2b685590006140c280821d017e0004030816702e605dc0ba8443027e03d2221ca0b13fe296c013804e88030dec03381e5034e29dc2008a7f08e6104620882c4880307940d38a7906f6019c001850f0802205c13d88268803069c281850103f60ef44b1437b835e079602e846306f61054021802f080201442a685df0c0a110c5398a691b320794537437b80ba118c0018401092a127415b841d082a010c01780510a96180c2ee85030a02110c5398d9906f629ba221c14f00b9100620a805d0802110a231c14f14c9110e02e81ab1b21105607980e9148110060018043005e01442a386250ab215b40a78a65043a02fc00089ef02cd017603380030a0601742008a9d082a0dfc0d48a75088a246c01e8702882b06b452f8a9d0a1e140c24e84950a0a0adc201841d131e22ac20a8163088a059454a877d08830bcc0cc4415835229d2200c1b100bb019c021802f151603cc20080510a9a177c302805d15262a2c54e8d991532079628d846307ee0b1202ec067151603cc200800300ba36640f2405d834e0172200c067151603cc0d5805d80ba29d21bfc5031b2904060a7810083cf366454c41e5856e125424e841d0a0614045458a5f153a2a6428d840313210176021802f00ce01442a386250ab2058c0018871017e0174031809b1429019e0d08066827f140c2808505043a146c45741338a0614041de85030a0a2b045418ad51a4a08745198aca81eb0ef4001804315aa2a0c09f8acb01af0a1c0f34069954a28640f040678346000c281806701ae11bc6dd80691475035e03385030a02035c1de8aaa81af019c0018043005e140c07a846f03c201442a386250b7e01a45528d25154e067c0f2406983c22994281849d092a141415b8403083a263c455819f14f206f40b2877c80cf000c281850100ce0ef4281846f10b22b5418583071a2a0dfa033cd990006140c280850508de019c5378a730a3622bc10e8a0080cf03cc021802f08de0144033846f093a125420a40678006140c24e84950a02141420e837f00ce100c4558991043a146c0cf8a8280cf151c312856d0ab203cc00180430a0613dc280850515aa26ec099821d020622b445780bf02ce22ac28c806100d2019c0b984530802343450580d71aee27fa1bdc51b06f6264415d891e876718942df437f8a0614042828ac1158e146c457821d033e29fa0f2c1e514f10dee28d83b285cf067c53c425180a2160404b41e38a060bb20efc19f14790696135888082d70bcc6c789f0800736640014133950e069c539814b0e35001618181ab1501000e0d28005000605ac09f8aab0266094209fc1df008603cc09f41df80a62a7a09fcad50a063494560830b005e01442a286230a8604fc54c82f3058627ea09fc5031a4a2b54560830b005e01442a486130ace068456a8ac1005e29bc0818403027e07740f1809f143905ae0028a83034e077a001c0050006015c5244003800a2b2c0018aab02d609460d68a6e82d70014099c1a30265000e0d2800515aa0c1c021802f01e601442a386250ab215b42df816b034e000c541416b834a001456a8307008603cc01780510a8e18942b68a6f04a22a0c222821d020605aa128c00503bf29bc0cf8133829e2a62002c1a5000a04cc0ef825105ce014c0d68a4685cf04cc0d2800503be094442c80f5008600bc02885450c46150c17381ad15160b0c52342e78342077a128c0f5008608740d0837b0a060bb400981a110b200bc02882e70a96153428d86030bbe168c302825108c607741fb814685cf216401780510a8a188c2a18a9d149a0b0e0bb801683bf04cc00281a503be0b0c0298a4703460dea161c1a5000a04cc0ef81e10a060bb414682811a4a216407a8043005e01442a486130b720b9c0d182c314ce100c08042e7834a07840178d7514ca0b9c55141df8a060bb41468281092a349424e841d02c6216407a8043005e14042828243043a06cc0ef805100a627dc526851b118a100c6d441df892a127420e80f50a0214142a586030b46077c28d8251118a04f453483fb08e229c20efc54b0c06168c2a486130b72125424e841d10b200bc5398ac71576))) (q (ReplayFast.packedGroup 6 0x27de4de832693eb2e240678c1893e7188427049f181a62e124f7cdb30441044e0898115095127b6031825093d7130c28f46358c6a18524f4cd0909c1279e1e183e28bb317641c341f1841e0b0a0f4c1e908f607c24f1c0270115278622282e484a300c412849dd805600521e6c3cd13b7136425440a180e602824ecc44913af090c0b1823293ab34bc2d649d384a6072c11949cf849633f46828d4a93970f041ef49c9878235f2047c06d0185022604780090111271625183ee93870c5c182429385260b1a4e0c57f0bf926fe0e1856303a926f62a5851893770e9c18b833e93731144314438b875e0e2a4c8c31705cd258e123822492370c5c480c2ad05cd18ce25d863291d713c42a3844c8aeb14ac2ba48af855a0d0a455c59b110b34bc6df487986b6205c1944871848608d2413c3cb0029205e2a5861f09c51df62e483288e3712ec27147058c2e138a381c3cb07920052344c31706f518de11e85168c230e84308424d849a09ba319c35709c518c604280e68c5f08ac28b462d8a8e13c2315c1c5044d18a602380450c25189609081828c47280c271461b8b361864271461387861132308c3130711183e004812e8c170ea41bf4609804e04d2303c60719820b5c65e4607859a0b4465f460580e6030a301c0c3018e01ec1bd45ff86f20eda14bc297052a12a22fcc5cd044117d60108d228be7003c04345ef84ea145a2f4c43b042d179e6a7826c8bc30a3c15a45df838a08822eec3ab067d103e0ea8d5d0b5609b2003c40f000d176e25985168b9b159c24445c38756145a2dfc10d026d16f623185828b7706c41d845b985fa145a2dac28b05690a46285856d04dd0a3e148828f095115c60f582098b1e160a035c06b01350806100849b0411093e2b88a1b049d012e020804a8b6713046c145b189f2341a2d7c0271a41169e2828d26802f010400b453589fe14d22d1c4ff1b5500060008a108b4313e46b6459589f2354201fc02f007d113e27d844e889713ec225444d89f61132224c4fb0891111e27d8446871713f41c5438589fa0e121f0c4ad07c10f8e25683e282d301140b442e5808e0b9215ec0350579025e018809685c7011c17141d9896207620ebc4b103ad076e25881da865b12bc196432b895e0caa194c4af0651075625881d489c312ac270451d89f21472110c4ff04410e2627e8388870f13f41c3422789fe089a112c4ff0449088e27f822289cb12ac2724327895e0c9a28fc4f90a3d0f9625683e487bb12b41ee43df895a0f7a2c9c61b0c1d163630d85f28b03186c2c9457f8c36179a279c62b09e515de31585768abb18ac2ae445d8c2611722bdc6230b7915b62d885ae8acf16c42d045638b6216322b0c5b10afd15662d885628a9b17842ed454b8bc217322a4c5e10ac1151e30485fe8a8b18242fa45338c1216ea297c6090bd1118e31b84628a5718dc2fc45298c6e17ba293c5a70c0d14962ef86048a4718942da450b8c66142a28cc6310a1513ce314850a89e318bc28544ef8c5a142a244c6110911118e3058488800f14cc003445d8a5e001a221c4b11b791006280859487e312d41f843f58a0214a21f9c5010a4908d6282823487631404291439d8a02149a1cdc4b309dd0cfe25b833e8733140c1cc43978a060e6a1bfc50307390dee2818396868b12d41fa4343896a0fca1a0c4b706890cf625b8340860b12dc19e42e7896e0d0a170c4b309e10b0e25984f28473141411c42338a0a08ca15fc2df00c10ade000852a84d7134469a41e785260b020f2c00113d1078e00089e283c300044f041df800227720d2c00113b505ae00089d882cf00044e9413f8002272a09cc001139104ce00089c4820300044df40ff800226f207ac00113cd03ce2c480d78c1215ea05fc23f0329025629887ac80d3169c2e14061834600166bd800480bb00044ea4051824a342a002c0590002275c00089dd00a20014287827b034e00044e981af00d1014602880598002270a028c0390a1e001413d80590a0614040288a95148a09ac02e8acd0a061404282851b11d602f44424051800a01640288d990a1e001413d80590002140c28089e9138a28444f1826b0a3623aa028c50f04f6297c51f8061153a00cc0f380f30086140c28083810a3623ac38280ff0762014450485dc80d3000428289e9139e2714222821d034901660d5805880cf000450389ca80b3140c28083bd0a1e001413d80010a0614144e789d3138a284410e80d6800b067c002404b9382012a01cc00113ad0016001846f05c20004281850513ae27744f4821d088a22b46cc8a108007273c000c001035a35ec03481a30003000454480390002140c2808005012a069c0d780030a063494000850500ce02fc6bd8001005e140c2808a27141a363451c8059061601442a486130b72078c140828d145a0b3415e834f077a28d205fc1e30022026a001c3bd000501761de8aca800b017404a81a71af6001204ac0391af601a6000890080bb35ec01c8001144e00040ad846b146d00e600080950a061414237803914560784065801115520b9c01cc1a10002140c282805d00723494033c2ed145e0044065405d8a0614041de849508de127415b841d000200bc2818501000600e416f82ed00220a041468d69145a28e451a8da7059a0c2c28d82bf0d1216e4309854900a2014c17989ea8073) (q (ReplayFast.packedGroup 6 0x17e26c1c3a907321244281863690f312fc43c4b05960a33f2693c24d19f933de1588beb825a0d0a5f4c48503ad2bfe69781d68f5b12ac25787de8c3713cc30b86aa872b13ec2588d4f09de23ac4a48d2f090a2fa2112c2f301760ea4281816302da18146c881a7035236341ca84b50a2e08fc0c4818b044a186c1778343094a125c1e3820b04220dbc3d6862b0b3618645f58aff1b521ba25f5cd270dbe1c346b2870897d302140eb47ad912e1b1c6d48d26844b058c3d487ad0fae1fdc3dc861b0ff22fa43fd84bb048e08942b3863f0a3e115c22c8473086a1fd25f4c4af073a12e426b84d50f361fd43f181c919ee0f1418885cc8c3710ec1778344872b36446c681a902c60b7c5bd839517d60bbc0b180bb16f636446c68d8317d236544588949133a266c490862b09760d9430d4be9929a269c4cc88b5124a23c404282a1048e2fa25f5cd911b1a0b7c0b180bb03522dec1ca84b1073a135c26a8d8305de0dbc6d38beb0b6712c46a785b31336364e4908c77884e265a2d9c4b11a9e22c44cd885b0b6623b21cac4b11b2218140b182df1b4e140c1d4839505d60bbc2598517031606246c98371035611cc2748da91a4e1b7c38382a1024a31da6d4caff0dbe0d6437a4beb933224944b4808505420d645f54da79292353c4a648eb89f623aa6d2c4f909e6185c5274da3810a076a698cd3103b536861968d998b9e076a6cbc4ad1a9d36562588d4e9b2712cc28b8d93031210e40d584729b0707046c14d9382260f3c25480790029360e11f8d829b2300240614d8f899e0e726c6c06d011916ce12285b29b0706740848134941328242274b7b8fe61eb45bd87f69afb1f643ee87ad16f712b45bd4d4f89f62dee2288b7a9a8b0ca45c1c48703ad2dee1e188ea9407280c27247ad89fe13ec3d64aa184222a8252dc4f909f620322e0c3070b81273e26389ce8b6713fc2d945d78842175a51cc4a51a9d28c65bd8b82945f114452d438b862a0e2a2d8c4ab0b61043e0878d4493cf11444f34a2580e6026a029c2490b29005e02980169447010c2818047146234945178045144a069c51181ab1472127424a8d7c8c53360c02080450c9a19fc31486829b0f0a341734d838c9a049c33f4d81808601143154d7d880610743404d759a62075a0c1c127030518a60c185750c5135c60e58202941b020c5064d6f84b60e426b6c2430721358e212812108aa272a6a9c15f139617942b44d51801e002409a4d4f835608e26a2c1f5028d34d60838146982b129420c4b7d894e081a4f8cb7d13e23052693ca95169d2bfe54a8aff152a02ac58740cb80f6032a690c3170731327e1d18d6295532aa40a78c9e8baf12f41e085d709c134360e18d0c9a2b0eac1734d1387420c4c193425181d6016c1284d07825e0d0a677c4b719db12cc1b74ceb85e2145a660c3a901892df606c80cd16f932fe24c84a7041532f61b78abe993f052c6304c8582922d0262ac3ef1827128c1734bff855a2f825fcc2ef05cd2f861e383ee977718742724af395ca100c5794bb18ac6076a5d4cba916960b5c6694ba985a20b245a44b95857632925c2c4e11abe075a5acc2cf05aa2d625c1cb8319d60b6c6764b8385ae0b646794b7b859a0b4c1688cee87cb115409381db145a0f925aecb6105922d725b8c4cf07352dbe4f98a26942b0e8450a4b4588f6075a582c6171aba289a56fcbb11776033c5b84adb878611441ef4ad9878e0fc2544ca89166d18261f68608883735740ed44178836125c20b4ad795ae304c0698b8295af03640668b7a92030eac48049ed89761472078c0f113d92b5630b8ad39aba0752566c12508852b2e5638ae115ae033c56f4ac7958e2b6c0698b04958f03640668ad8958b049c22a83e49583161c6df4abd807a10ac15d8b609577133c1704a4188aa290213fc23f038209fa55cc4d3041a0b82557c311064d103e0e1840e95570d2c5ff4aa998aa05546454aa78b7a0752552c14902962d0a551ca2d03a92a7e2388cc4953b148c1514a9981462bfa54aca95015202bc5d44a95977202945fc4a938a0a08f41cf8516951f09242ca826d151715b431f4a8982922d12543c2ad06e12a0e1218556950308ec13d4a7f97c22b9c0a98bd094f7053c0a58c5e94f30f1c20c41178946129c08b4a77847a08d253ac00d002633ec19e439189ae0fca065c39101951706172845f0a4a1702539c0fb1a2503e601880f91b9129c60b485730a4e117a537c2b3004e0d0a535c4f10a8e111a534c52b0b05299e04d820a93a708ec4e946eb94ce01fc04286ea94cf1a9c04087d88baf185c2f283dc81cb175c0724a658a0a08ec28b4a5f88ca13541d84a5d897a137a52dc2a114170f0c1ee447988f211ec5054a4f8976137a526c455024206dc0c24a4b849209ba50fc4b1143d29265978c93059a3252523cc85192e111464f4a458486100626a8400948705ec5ca4a4182420f9251fc46b076128f62a583269477115c28f4a3783ae158c31084e2946b115c1f94a3387be28b629785889457070c03f81d6944f070c0eb4a21976e033c5b74a1f9a36110a50ec4b50a2d286e30b8d5d088528661e183de942b0c4c1944a11899a3512506c31106ba0ca2505c32903ae173e2b185ce9413151c2ce4a078a8e1122500c62d089127fe27f84f293e7158c4f949fb8a7a18823bec77d09dd) (ReplayFast.packedGroup 6 0x370e0428da2888305b42204d7d874a006a535c1c31af924fe535893e9b57108452e4da388f236aa6cbc35b0fc5360e1248d829b2311644a34d4584d60d5c6a24d8785360f3a6bec11903a9357e1e3843507e134ee18f80c1073134de09289ca96f71084270447f8b16158c2a5850b08fe0caa56ac26109ae0e72535c35f1211284e21c8a12947712c431149bd937a0cb24f7c3110ef9265628281cb0799263e22b8946930f06f44c3812b0329263627d83c308a2262e68e83de9313070c56a401b8036110611e81bd0881261e0de8015009a06624a3c4fb07861144535494587560bbc1828319062e0bb2474c0fd0e0d23061d584b70c6f141431b47dd9abe13923e9c015010e361a2e2c9210aa70dac383418b81fa22120c4c23f0bb50456173811380da021a084c31707560e64084806d17f1042618b83ab073222a46c882eb096e140c00a81130972042408a88af0aa6062c05d816305be145c0c485c516f612c43e98d97133626743ee88b1048e251c315841f0ace11cc31f8a3a8fa7269449288b50c56166c30c88e88b8b0eac0d5847309ce16ce177830483170c5c1d58399115206a46c784b71a3e02ec281816305be297c2fc83f503160e7422b84970972135c45787d30b8a16cc49288c111d31384271842d06be25c2460c6170c3a12842a2862b114622ec4608423078217322e2c4b1134a17146a7862b13de26aa3e9c7f909561f4c3fb48a98a0622461d584b70c6d22161248d2690f301f40eb48598386076242bc35b12c9184e2288612844b131c124851e82df0044006808a803708940b7801b10b10f6e27d83c5097a18346be401b8962058c16f801b07b6353c4a4801b1b920f6c16f81630962353c42b82df02c612c46a788e91161215e0d581a71a4a058c16f8945115226340428857131636fc43c8589083e151c20b87ab130d215e454816305be22b421c89870f5622142fe43db9b92006c0b182df10ae0f6c44c895d017a18ac2cf854d1b850f6e00d8dc910ae06ac0d3816311220f6a4a3c2470d5634dc2ef43db85be0214474831309fa349446488c711760f6c30b86ab083e108420b88c087b712c46ae85c709e60f6c6d1489182c60b7c4568313010a2244474c0bd0c2234ec3154891912222ea456c1ab033e11ca448c41f08722304448812507820a841f0832b0a9617aa42bc1ab034e34940b188ad128e26244ca808510ae264c43c841f0842105c4c748799b7e357c3554857838a075c2c18db30bbe090c123824b11d2215c11f81c1041a09da42cc16f044a21e400dc4b5034e34940b981a9033e06ac06382ed0022003414d828d011a0d0c0c6818b05e2145c02c810103c6366c0b380ff1b62216420a801b009537260d481ab07e9371608a810907e121e616f88789b870e2c49f4dc1810a36aa6dec35b12d136ee1248db9944e36d66a4851e9b5f01cc0624dab89c636a630b8d5d0b8e35126d3c487065136562e783289b1b2b542724d838b0e289a30dc4f90c3535f630b84e09a8f10dc1e38a1297c310dc5f04d3f937a0caa675c4ed161d284e2688412941317f469781da92f3160c0ea4973827a07ba4b3c0931a7d230e20d8616917b0ebc4b3416f837a05ba450c42f00a11f766a788ec82df08940b7823d0a0a0bcc0ce87dd096a33aa44fc45111d91f763d382ec8fa7353c3f947a7801a04d22fcc39d0916145a2e2c4b11a9e22f22d0c62b1a8e110a112c3a9044a0e64248849909460c7c6c185c507520bac28182df0aa617e43d385a08c6b18d427147a7929a12c428183a902c60b7c28b818b12f2353c4a445a182c60b7c3d387dd0fc21f4c3da82471afa33dc00a810907e2107c21a843b0f821f6c3ef845906be16822fcc16314be145c1ce83b10316090c22b894d0bf2225c2ef859d0a8e113c1e2894a8bf31f4c3ed83c5099235f422783f10bfa107c2c687c10b9b0aec20245cb88760fc22e2c2251b060ea41cc831f09461264248830f0bf217142e685ca8f570f1422c844e8b9b0bac2e68cf7002a04244bc45cd8a060ea42a981a705d6058c16f82c1035610742578d4f11da1eac45885cd048e26723d5c89f12e625bc12384591411172e1d4850302c60b7c28b818b12f22dea2e2cd8307520e64251849909220c3c28182df0f56058c52f8517073a0ec40c5824308ae284c1a183f1053a107c21d88a10b8a0d6c1ac89268b8b0c9c2e585c50a96151c6d9861f089e177c23b83c509be230a450c8a1010a0caa450c5cb0b8a151c6d9844f0bbe0f144504a13895e353c50485cd89f622c42e689969413227c4b785df13df0f1450445cd838a177c1e284c90b991eae16f850307520e6424884990946360c0b18a5f0a2e0e741d8818b0486115c43c8343053a1eac3f18d290f8d1eae2e585c50a8e36cc2278485078a08843d5487982c62dea2fcc2251b060ea41cc88790fee128c24c8491061e0ea42818517047e062c47882eb0bf225e617783428bf3069c2fc82c1142610722fcc163095e25e42fc88b5048e269a4bcc8a312f2091c6c648798fee128c24c8491061e0ea428181630a2e0e741d8818b048611946ca834307e210ec14e8969010a21e419588c70b8a07144f74d95895e36342fcc8b5133e17e44cc4d8d895e25c4451808509fe0714110859b0ace34bc2e4850b03b20f6e1ed832a8bf313fc0e284c90782)))) (q (q (ReplayFast.packedGroup 6 0x13ec1d284af1a4a0b7c6fa84ef0c4e15fc69c8df30fde251c22b82ed0536362c50987f89be313ec1d284af1be21144277857f1bde1f1a6f8c4fb074a12bc16a82df003637d43138d391be61fbe1d287ef10060c4c6f883849beb18046f9cd0705d937c61d787e48ffb115c3fe4de98576109c1af8de885ab0b541d484691b2937a66f484e29bdb0d643af4de98c3a15142024de5836e103a6dbc3c1097a36da6edc4fb1bb61e2439c8583078a37660e184cb08c5374e4a387e89b2b14141fa83b10932122c31783989a1f098c6c748698242342a403c6010ffb251c3fe460188a2114c39345cd95aa297c1d285cd095e13ec1d2845309e6185c30088690f9e2004211880690d312bc27986171bd118063fc84e1097a1fd22e6c4fb0e5a1c9c394871d08a23772225c37104d511061e284590b990b5622583a905aa12d453284411a7621a446f894d05be1f5c3b2895105d610ec413811908a60bbc5f0894b1b9e36ec300486985aa112c4a8894f08821d944a682df08a6343c17783ef078e36544344dbb836e2552434c4bb10d2138a6d3c433120925562b685610ac609c44aa8184904f0d141f882b1104d36564828d7386be24ea687c4bb083e10d427088698c2e17ec6e7894a85ab112c1d4844105be254416a84b314ca21a446f495581b2076a434c7d70ab214244a689490eca049c1e18869120a255421883de92ab14242f185ed0a5615b42b0844708ae11cc0da818501ba09c2434c3c3083e10e41ef8869129515664a684b10eca2524093898d0862241216ac441089625443eb8d0f0ab20b5449f895a85ab12c42ac876509f2114c278852f1ae62554093898d13ce0b544854d73896213e422984ef0c3212ec270877d8efa25222acc5591a1f14244a68949129e1d9409383c30976342c3bec42d1209156627c877d1a1e254c4ad84550ab1343e3be8453129e27de27c85588efb13e43b387690ed611442acc4bb1475112e22083a908960e9425a8a65095e0b7c6878d73010a156447a84f90e9a23c447984530a3213c42a585471b9e23bc1358be106ae0a7419645599ae602142208d0f08960e9425782df0ab213e46ca89f70876356c6b8877d10720d64425477d9ae21df26adc4c70492289c6dd8d5d08ae16ac6ad84728efb12bc425885f0622114c3be49f789f20b7c4d2845309e2151c6e789f7134136563c287591b2a0d643b74d95810a0e946b8876f0e6e0c446ca8a268ab302141d284af134e1e1c27d84530a16158c5138863039615626b9ca5b0a0a11041d48d0f1a76112c1d284b5095e0bac16f87fb0e4a1fe43fb84530a3213c42a585471b9e1fd46af826b09a22f841ab829d05620c9c00a830f021935c621d8d4f89a635161b8839a9a1f343c694c085074a368c68dc35b06ca243a687c441074a12bc3fd87250fee1f1c2298365086636924fbc3c7086a0bbc1f74989895e27da434c5e30a56373a42bc1270e77262467e444b8882112c39d8085074a12bc4cc8783024e115409881db0ac6142c0448a048f9b069c6b847419a5e17246d381d88e7713ec220844b010a0e9425782df0f9a215c434845109de13c469785c90a8e374404283a50f0a289c22887410e66373c150873b1bb20cb2434c85709f602141d284af05be1dfc22984ef09e234bc2e48547144e21a44358dcf1a8a219242bc85713af13ec25783a508a213bc6978085024a076a42bc4fb010a0e9425783a910ae374c22984ef1a5e047c0ed485783960b7c3bf855989f612bc1d284530a1615642778d2f010a076c0eb848511d6058c0bc81750c62343c05d824304711f36220844b09f602141d284af0f9a0f6622884ef1a5e18642e481db03ae121c23d832b07b213823e6c4410f9a112a3f4c4fb010a0e94257885b0efe289c2298d1a8f9b02141d288571b45112e1d284af14b6112c39587ff08aa13bc2e487cd054234a43f4444b94b60b7c6a78de5089611441d284af0752141416f89d7128e13bc22b857f0b9237b411d85db0f9e28bc0df8d729bdb0e943d982a11a521eda6cbc4b314c9275e1d28d9688970b7c6f283a5095e0ea428288030e4e1e743dd8453098e08ec53285db0926200427984f1037e18e42a38ded08ae112c4eb851e9bdb12bc239841f0f920d946d24de58fe611441d284af128e13bc30c8de9095e0e9422884571bce1fe421c8473036a37946874de98f8e1e6c1b28cfc9bcb1e6c12487fa9a9f296c1d283a905be37946f68451095e353c27781630afe274c6f484310f6537be2168a2e9bdb296c1d284af0a0a200c39387bb08a608ec2ed88010976188c1b486a69bcb0b7c6f28451074a12bc4a384ef0a16115c2bf856d1bd2107c23981b504e237ae07e86a49bd312bc4c68a2f02421c826c5cd8b1bd211643e58431145d37a66b188089b17362c3974d978ff6365c21687c69b2f11442578d971b49379e3fd84590fe937961d284af0e4e114c285856d0d4e03f42cc4de3853a1f1c2168a0a9bc3133c1d84ddf824e132c6db4ddd899612b42108a0e9bb7289c39c47fd89f61ff440083c509e2133c2a383b108ae111a5bdc4bd16f537661ab826a9baf070c0ea4bb19762142a6eac1191abd374e282874f0f1a08ec2ed4dd1824e076a683c013001a341a6e7c3c508b2111a6e6c4910a2d26fe4df850a9b9308ec0e582530469341e14d828d1a0d) (q (ReplayFast.packedGroup 6 0x12dc1d5863707ba14646f987e5084d15be1ab84e4884f12ac27d84ef0c32297c4cb8921097a109c270451987ba37cc4ce87e509f612ec490855314750f761d18df312f9042600d84b7074e299408440e7838601fc6ba80e6838f13141e184591b9e0aec21185fd0b1a1012094cd0909bd047603e8a26821304243fc801b074e0bac084811d1a7615bc0e383a7055a0b7c258829f09f61e14229862d0251071e1d382eb1a7615bc1d382ad062e0b9c284807d053e0b7c3c2811f141204a64d083c5088e14643ea4109823a006c1d38d3b05be042417581c70ade0e9c156831705ce01f418283570a120e6425b83dd08ba0a7c317861709c612ec094462f853e35742fd81db0c52373c08f87808c53047c3c341c7862e0e9c156830506ae0a7c28482df0fea071c1e286170bf6373c22387fb0a33115c6ca4109823a13ec08485188adf08f40b689868a33006c18b83a7055a0b9c03e830506ae12ac28c8a3b09de11ec57f451980360ab414f8317074e0c141ab84ab09de18640e3c7f51aca1f1a084c01b062e0e9c1cc811d055a0a7c173807d060a0d5c25b81090fe20f740e3845d8a0a18bc1ce43dd892e12e445784e30232230a0e3c4530f0e12ec27186171aba075c3c08759090a11646f4876e821304240e3429f878e10d41f741c788a61c92084c01b074e0bac69d823d0212261a094c4bd1345047600d87f1023a1fe40e3899b0f0a23cc09381290b56166409380db01ba076c2c480d71499071e00d87f1023a1fe40e38785024e114425883a7062e13ec2778d2f0afe1ffa0e3c99b023b006c3f885190c66142410c82df038e047447641c78a32006c3f886330a12086416f880d023b25141ab8629023a049c094861709ca138c6d584bb085a248c52f892882530e9c18b8806823b0f0c1d383170c961d6421684e50c2e17946ae85fb07be0f74309811d02520a7414f82e70e2e01f42b781d7038e1172406c01b0fe21464319894506ae1dfc490811f074e0c5c4068427132e297c4ce84bb09c6185c6ae81db00fa2fe2406c50909ca36ec31048078bca35743ffc9e70ffe076a319c01b0a121fcc3198945003518ce1e183a70e4a1f1c21686330ff6297c6ca87f508ae12f46f487e28c670d5c1e18a4f0c2e179409083de8a331fc400d85190c651d862288df08a3312ac18b83a709f60b7c40284ef1a5e18642bf8519128e115c6ca876106ae0c1414e8a0b13ce10b409387588ec327dc67c84e5024e10b43b04519895613ec2778619062e0e9c1cc80bb0a3201f419f8357147633f440384bd14be2b54432451989f614642a484ef1a5e039c0ed81d70efe12140bc88ea900f27dc4ce480588a21f96229877e8c671fc4300801b09560e9c27d82df09de18642bf87e5128e115c6ca83a7062e1fec3198de306091f963538d010fc91ffe14e807d05cd1ff60e5825f04651fc6454801a8fab26a46e789a08ab30e9c18b82d58056009c17340519ac202ec438401b803601444a6429b896226fa028c2d500a237cc14d805100360b543f7855880a32034028429b8036014416a87d507461f642568d2505be0bb414d87f1131e284a3f8c01b00a20b543ea83a30fb2114425684db05be1f6c3f887fd0b991fc625682df1b221f822fcc9491ac61d9229cc4591b9e35e44f5408d896614140e584d30951014602882d50bf20234028801b05aa0b7c2e684570a721fbe1d189428a7312c44a38948826f14e4270405185aa014425a82f105da18dc68340518036023409b8051129d1df60e5823880a30f0c22889510efa12ec028472b8492103a1d0c45113d2282a09bc01b129102363eb801b85aa02342fc808d1a1e0b540468a5f15aa006c09b83a10e5612bc4cc87ef136221bc4c987910782132c27e831308aa34323f7c2d5011a006c52f8ad5026e0e843958a5f0fde12f425f89748fdf0e846de8dc08f431154279472b8fe21ffc395880b100a1e8427e84551bb917ae1508a2f147a17aa00dc08d05aa006c2fcc1371be5006e0468ad514be0b7c09b801b099e0ec422b85f9074a12bc4a383a509f612bc04287ef08a6189c285852b0ac6111c51383c510c91fbe04284af0ee20c446ed45f9899e0ec422b83a509b6297c25782df100d006e00d808d026e2b5425782df0b9a115c1d28dd28b9b098c1fa41378a0a08f43f782630bf1006e16a808d026e006c2e64a5b9a3a282a4ebc08306510e861d08980901b12cc31b87ef873e006a2d6c57f0b591fa601582b48e0b1164261851c87b3070c3068704872b0ebc4b2413787421fb2046c2d51afa37cc1ca82d51afa0f6404282ed00260044006828d026e02344cc8783024e2f24150892487b30e9425782df0fe2296c40687ff0e560c4c22a86271a722ab41c24395874a006c16a8df3072a0e9400d87ef05aa0f6404284fb074a12bc16f87e908a2251c277845708b234bc6e88d250f0a0bb414d8a130f011fa627d84af1a4a0b7c4cd82ed05361dfc22984ef0c4e34bc2958dcf0fd2115c5f484468fd3284c4cb43d98fde275c4ce439585aa0e943f7808500360f646f9839487b313ec25783d8872b13ec1d284af05be1fa4176899d0efe004414c84530c4e0e5429581631b9e37d42898995132d37d60e580c5046d37c6229874e872b0e941ca46af81021aba3f7c3a505aa37c400d87ee9b17122c24784128fdf) (ReplayFast.packedGroup 6 0x2e2c0bb8c5c9beb091c1114df182ce06ec0024ded87760e5a5cfccb5173e05ec6334a038852248a085c4a50216280a6f4cbab1911379e0b285a08c1f003c3074de5851a00526d2c88b06ca225a5fdc4ab1b492eae5fd8bbd15da02a45d545a5827a252a230c4610a4e16926f1c1c103392fee6ef8b01015e2fea6efc0a3014a2c5a405c80b0e5905a622281689bb7192c4c145878b0e07526e9cb4f1972053c64c47ad89621eb2439c8cb048a21ca6e8c24704dd37065b28cc5029e32a26dec2cb16bd33a66668ce50a3633a26c3c4d9039a12a2441cd87110536ee3e8873b108534761238810926b10a449a4cf9823e33e253dca7b1a39057608f815c9b57047c2214d9180ee12a2405c7af02ca202a0e6c1cd1b550f6e25583da94f7364453d4dab839e00526cacb03069e2d82271c4bb09c5220e441824b106136460aa8149165d2056123824910291b2e12286ca99131c0459fc3af0de929ee6448a7b167d022e014808a9b0f092412388209b07160431d4d7d80de01c42544d79838a070c40c4d7594361aaa541ca830449237609e8d2a9153085c454480989c21aac404440f848a103a467c56b03a91b3646786cd06ce0d6436848cf91ba23341b086ce86d3237c1ad88df06d21b42366c6cd06ba233a49fcdbd127d296e1508a5a9acb1dac6f687769ab7233c41180930d990f3609383cc9a93316c63a844518d9111e1e184469a3b2c7c629814f18bd0d4e1d7835297f32fe42004353862a0d4a687c20f05c1276e4ed8626949b29340c24d0d84c6342623483f29a0b098c4038232822b04541ef4051875e0142680c2a705cd0e1e243838680a3185c30a85371a0601441c34869878611444344635897618d25ddcbbb07bd0f8e2bf8d2f03b6075403e848507c60b9a67cc03d163d28662288a1890d310bc4344c0d88aa11443c84bf988ca2fa60d18472977714bc5dd43d989820f625e4c45508a21da250cc4df1a1228625c1c5fb05be184a5b8c4d108720b82553c1c3154d17662628315075e17646a54b4586e22dc255dc20f15751cbe092872e95ff029460643e3853a0f8a556c053150735246eb4a678786112251ec1251479296e27d8a5a949b15842f64a3d9bae28b450c4a3b824e28be5518a18940f13c41e18a06942727540eb4407827a101a504c297058d2636256898c94070fbc015812e93b32764487835d0dbd138e2718d050a3d27de1b387c693db01dc04e49e988ae2a0a4f3c5ab0b31276e69c838693b30d641b386f4937f0dc427a49b3834e07dc11949b189e618e428e499989f213ec4d94995896a0f1c4ed4993838613040f54809897a20224c7c1b704d9261e3fc89558f8e0d943eb435f86be346c4aa435f9276253c1af890492eb0b0420b4955924e0d644b548eb8976130425e886c9153026c10048a1898212fc3cc48798d4a0d8c3f148718956280a0e9c1d306c60dac48741d38dbe0d7c37a41d183a2074c00a480d85da0c02403c1ab07e520160d582328fff2e0c1c347f1878a11644ec89ea8edf0c3c243876e8fcb1264198839a8fab094c0e58a668fa7047c0ea47cd875e27b23c0c2c108311dbe43c82e68c5f043409746298396098411a4559839609841194539823e375a23dc9d304a61f3222ec07f03b50f3635583859a16185c2428ad2822b11ec551410980fa0d5c46184e48037006c08a81090fee0e1400d83a7062e0e6408483cd0a320e9c18b83990a0a176c1158d8f096e18dc47889a713321e0c492812708ba217c1248de488bb049c22a808d077e06dc21889550bda0f7a1eeca2d13950a6e22a829a870b006c1ba89448213006c0848114838f0c541c2411587560bb40098011001a0a643e941098212006c25b8317074e0e6408a84cf08b9045600d83a702120c5c1cc84b70c6e0f344028109022a079c316411585de006c08483170a32071c1d38399079a0b7c08a800b1b0e02343fd87b90f360f743fa41c78036042418b83a707320bbc0e344e780fe03f46c143dd849214e20e3c3cd096e14141d38517045a18dc28c831705be045417383050016156403e81e70c5a361c1ee808d0952139c275862911de238446981c711e918a63148d5b10ba212c0e388388c531c3c31480fd184d18b621c8467082e17360d0847287bb14146c3808d0952139c4ce88ed1ab6216a1e6c3a7062e10ec15683450ab20452084c3dd0ff204241ee801b079a12dc1d586371be60b7c319899b0962173214dc12705350f3600d83dd021218bc3168633096213ec22884ef1a5e0f3417783ab05ce01f45138860879b12c422881cb0a0a18cc27d84f10a8e12dc16f82ed079a1f52317c01b118218ba325c3af12d518ce1d189828c5f0f740848df313350f761ee84ab0212006c25b82df075618bc31b8df30c4617343f9462f803623041ee810909f637cc300862f003637cc3f984ab0c4613bc30c8623095625141ab87fb1b4a10b467e87948c5f0b7c00d83dd0212188c6f987f30956251c25b82ed053226546f3462387461fb228cc4b707562992213c4ab0c450f7600d83ab07ba0f0c2288109096e109c52f8ad50c6e146425582df0b9b251c22b85cc8a330e8c3bd88551bbe25fa213c42708a213ec1d5862d05de1462316c31905d9146625584ef1a5e0c14173835700fa2d1451d4427878611441d18985097622821eec1090036))) (q (q (ReplayFast.packedGroup 6 0x5be19c816e8a5b01142964207840a06b41034dc5986630240548b2e9b5b1304507c4ab141d364609288c49ac313fc0e4860c918b12c4278850b0a5e158c4624a5b88aa049c2f28d5d118b38dc1ef47db94361c6a244c3c109921222376c45114b50e1e21084bd1b59088e6b08639094214dc1c382228d530c1c462416f805205bc15a4177809205dc52145b78b6e020404286a88b6f1bb403f87da86db10ec6e242bd86120d1c15e85b706d916ee2dd839c9ae7091412588da9a3b06ac0d882329a3708fc7034825902a2092685cddb13512e9e0928ba703b533f626a84cf0879293652683de884f13fc2134c538756176a503c451140d11f623e8d0a97b712fc4b04ba7945a0f825c0c1a71c592d8e008800d010d29fe24c84a7040927860e0827693bb134c512820482530c5c25d89bb05ce0d5c14e812880a30c5402848f98a721f5a1a4c1ed06921652365c16504411b061d2894e8407129424b82028d7f1afc365824904961b02462c28513c10e4e083888286430e4c17641fd80ae02d401f407783fa12a4147807719f60c8203ac0751b2122fe14b82c091070a3c4ee487d91563842436c98f13aa1f4a435cd1b1ae520b641688c5048a21b2415c86b11f2091445f481d903a20ac125887c903b0924123881a8db720b4124824710391b2e35f86cb0db51afe53f86be90e7220c4394b2d99fa21aa391c0ad016602d45d346f38d5e1bca348c69100fe020439146918d2202143454b1d80260b1a542c47115092a862598aa095132a246398c9d02962d4a544ca8902a6053458f4a8998a6056459740c7871a031a53fcdf50d651abe04286ae91cb29fc4728af1029e2f6a03cc079018523965c0815115c9055e544815716c6393c544815716c62c72453c2491a39214e4538853048a23920abca8902ae05640a68b2c9c9f054458d4c11862a0d425d7c0fd04e12dce3e38dbf11152a9e2608aa694970c441ad832893e327c45b940539496014a5c0c15302b62f424a3c4ad128d284e0e28a12944328845d740d3970230440698bb698a303f403f8bb696c7054c0ad815918a12b7e1ff8b628ad715ac2214ad795ae2b7a60ac49b18292c860928b20918710bc09288c30d5539361ba89c298270eac1568c12947b114451e4e4b874a225a724c011063a391e061860a825304a45054bbd885a2ef2722c5091c4710bc7114beb85662faa721c3cb025622ba720c69d1c7f021435a4ad395a612141f04a5188e2294271ec4b3096e0d7a54eca9d0a8127ce26089f31bad38ee3f981210e4938e6092811f0efd38de24281d48bab04543b245b78b6e175271ac4b5096e252409287d6822b115408a4e33810a2412718c7a5017a1f12126c4c10499359625984b7130e12d46b28127133538be1b289488d471a8c04286e6991332243874e2d89b2082a715c1251ae9101e26584069c5310ec6f78472900b06bc2e6415d8ad60572118c23110090e3e0908ada85330a641c782ec9c4f023c3054115824e0452712c43917f1388e09281149c1f084c13f4c8f87560ab418249fb849613042148c6513f61aaa632c13d1c1d2a266328a8916513196647814f02963192647cc5902aa323a6f8c50f032a37c21e6c4bb08aa0f32703c4b70a060e9c28b4def8346155a38fc747024a1c7a5decdef06ca04a247ec0290609088612581c9044121fe0368071073120b647e887f049620b25dac4cb027a381a545c3ab0681292e5458a4a976712bc1d284f296e72dcc5d980cf17792dd65e08b75019e2ed2710c0d901a6305a400c11f024220023cece210f3a047c39c4e21824a048438e4c059c4202d46024e21964a02ac57c4e1f96520b4463f4bf59afa021a584c37901892bd657a8b0901522fd270ecd7b00b12bd605a80ab15e9386e16f837a9b4707241114b79808a010c5bc4385878e10dc1f8409793da359a018c8f501fa1c3a003c1ef012e00c40034115870a11dc08a4385870a138238bc0850c7b0e946d143d989620f6228ec143025d03de25e84590a39025e0f581ef01ee025a127c5450c79086e2b18442820b086c082824f0e2d28a611f8a28940f12b45034e0386b6380c38d4d679ace051a70bc303050e0af2205c40b1c2e07ba690c3a71a4130160548c049c33136c1ba4e17869a118a70ac3a90731384e0428a269c2307141114e0f839207aa196c3a50659028e05280a31631383627f81c508c5382e6ae84ff038a118c279839f0edd382659784031695381e0e4824503d5272e22885e50bf6272c533811902c60652702c1c108e5380e30b85c7155d304e6098342888f11442234a6788a2299a700c50114391fbe1d287ee9417114450548c989f223224e1c3a7138503c602180f08f4312b43d049bd895e26f26ffc4cf076206c46c74dfd88ca100421a8be89bf702146df424d849a13826fcc5010a2d36f60e28a3780fe28da509ca131ba12d6e5188b5b1b7a2d9a6fbc3c905560fba46bc2470f49235646a845911ad37d612386b09b6b0f2c09583f090e721cc4814cab99062d9c0a58caa995f1f5c68987ec98bb06f40ce4a99848e36d4221417f82ca05fa54aca95161e2a645744a6982ca36ac5348448837706ec0b34c5b838a37d2464c4ff09f623225cec2ab06320b9a5ccc2ad053d290e6568a4318b52e2e5c58caf173a05e46314b8b971605d40bd8b989717) (ReplayFast.packedGroup 6 0x166c2b385810c7e0d244874635817602f4690891483db1c6c36186170c2a12844118da3031702f448a40d1853624a2031c35f10720a6c26083e310ae1c6c31a84e30c2e1854310830d0942171c2c7856d0d8607242d181ed0086018c6ad88850aa2062c36e825101a2033452546c390ea062c361485791b6349c37247db84961c6c30b84a10f8a1f6c42b85df023222543ab48a794121f1244ac163017d1d7614d884310761d744084889922a0ebc48748238496340c6d98595075a368c05d8d208dc302f41d186e08ebb28243ca46e18c4e36cc2d145d7817a245a1f1c3e310460f8c6b9887487c7225412288a710850a6e14d84cf1a1a0f8a2ddc1cb047a39e453b8e07034e12266d7820a882f22fc20b43e385362484712888b0f8e071449184250eb90e1e1db85ba8463095c11d82311add0a6e14d8926846308c44e9429b97b60a6c11d8c0485371b8414d8455125a1d6214dcbdb143e0a6c3708bdb0912175c4458759122a20e43e38387024e0c5c1d380bb07c60dfc2fe82df17ee24922ebc489096e2f4468d8d1f111220dc1cf87c51b5a175c6e1429b97b60a6c50fc4691add0a6e51b86e109562f4449680bd0746287c3138db31b46090c2008ddd17a21f2c14d875a870f07243ac87c7024e0e1c5228534943f2f443ca8a1f0e650e1e3ac8923070e1f1a51bce8b0dc124b62808489111a2f6a488c501111b08fc73946e18f92223448884bf038a1b844968a36980b30142444e218482145a2ebc3c1097a12ac2eb4bdb97b61b7a602c5011ce52f6e46980fd1cd60dd45ed40e581ca0e22533c375187914ae2f1852b14cd2fde0b2861293df301449b8c2d015a2fda49bcc05161524b649686e106c62442483c29d07b31dbc1ec475d9cca24922e4c4a3094e3882244c90513b224dc2598489120e24842e483a90c6e1d744f745c98b9238ce22889248b930e945e884ef0b921f1c48a8e33142936667478926941b17c420346a19b3228321efc08501021a8210dc3c1024a0f7c10d85ec89132414490888b1d12241c712890f0f8e0c442444e89920a24de483835f1d120e9449b845113dd2b0607e807f158127be1d28bd10f8e243c04289ee9423163c5084e8f9c8a1f1a746cab908d635ba4bcc1250782070c6ec8978891307145e88923121e2b342b184889d17388c3d24e8986be24b438b87c89d0f06ac0d483f29b87107c5fc89188ebb1154228875c926f1fdc6e189369cf739ec56d4e859ac604840db8e7b9cf617b248dc3a712352f4627d8924854f0a9c6ed407580ea026a141c28305452f166408b65029632a2573cbd115ce052c5e24991874e264257fcaff17bd301e0a58c069a4f03f46934b8583862e12741c3c1174d3a061b98c3c99ff33fc6354e7f89a20b0a67fc40318e926ae1d189fe8fab055459a4605862e33fa039c60500e61f5405049339cfe26ac21889329cff10ac212892c9a7f07240e2879a98ab317c2768c6289030ab41d58c5488ff11fc0eb8481090e34fa71dc457150538e61d280811495082610481ee93830f2c08383f0888f27042234a219c7238ea069c0d3144132de2228cb681a7034c06c80cd16ed39d673a87ec9cfb12dc1af8ad09cf715840bf417582ea2e22196c32d010a07622ecc0bd0bb139e611e82329cef33ec17344a98a0612a418ec31f063a0052045c9e301160d0a6cacd9516d537d61e081251be939d63fd83af0fc50e561ca899c9437286c26f4e73896e170a738c2571cdf08ec1194e6d80361a2250fc127143d1cbe090872e9cd7074c4934387824e0e1a606c455036e048452640cb8196023c063833e935b30343c6845313590f760928acd084a0f72710c8bf083937d621283e0970f323c25188ae8b9f173c50a49f78d4a27dc3eb45e7848a179c5da4b8589822e1244ac8a711292dfe7108b87019a2dfa69cc4bd085213825edc21718792df603f86c695bb01fc3614a7f85f637d244dc0ab15b91f860d381a1032d1bce0d18e6a8d5f1abc379807f0fc1204e5ed8b84844702f41d182228f6329fc0d68b7c8f271e4c04288128de31ec4042889a8b6b00ac1f685b48ab70e8c071855f0ab634bc69c87fe8d5b1ab4040807f0fbd1ab637880850d59392603f8e489cd706a40cb4e69848a368a699cbc101462ff203cc0791a66030a733c1c51ccb04945174e63874a237a724c0fd142523c64a484511299015602a804a913f227c4784dd191e203f4385482b819a37420ecc5cf03b1207640e882a9b7302141258db886a30c541d783509c570bac724417f88a605fa504c42f1c5518c61d28630891f123c5044d01875634020ddcd85037502fe0e080be8d130e9c3444b7980822de2517c451145d11fe257847e86a713141a94a3b88a628ea0c1c4550305377e0538dde9bc708fc6f14e6185160a541734d55804e355272fc087011200a44e14b7d89322df2559c0fb0a362aca504c497094a12745044a17942e067272ec3ab06e131962658c649cb710ec55c4e5988e606843de84169caf11946b74e5589a2351c0d78a789ca7358c2d685989423072450849db874602f44ed461b8956186a728c3c1080d393e215813d194d278611f89e096f710dc55c432d810a0cb22ebc5d7053a2dec30b8e0b0c2938de22884550ea1241e25684af120d37d60d5819693b3276448286e906c224ea6edc3ab0609)) (q (ReplayFast.packedGroup 6 0xf4c26d821501fa299a320c15501710f4e003882885130f0c2288125177504de2608dd7026e05244c9400787a6041c00341238232304a08dc08500fe1b3a088c13d05761022003c4db042a044408d86d10982137c310856d0c2e357426d82151bae04646af800704e20554587411b8982137c30b8d5d0f7214e4347411189b608540888119023627cc368411b8222046426084df0c2e35746eb87b88223136c10a8d5f0f6e02241bb8be50b6e04f464c8147034e0684088819700cb0bec1a140078982137c30b8d5d1bae046c09181c30c2a163c30e854509f601ec41983c5027a219420481ef00ca0a241a68641000d23a613881b5029206540d38c329067070c03d8dc712e51ede26d87b586ea2e1a34fc14f19690f4e26d821507a6136c46d8a6687a7041c34f83d309b6085408384c109be185c2f28adb024a37ac74043d38982137c30b85e5141611446ae84fb07a6136c10a86d19bd6299a34fc1070982137c30b8d5d0d3e1edc36a469f820e130426f86171aba1b442e385e515b620cc092869f1c721ed2419c10711d20e7c41987b891d3041c22884fb10e110a621487fa8d1f289c03f868e8f770b345a947b794561eea368c6d114561eda1e9cdad073e0f4a39dc11900fa304a1ecca2b0fed0f4e39d829d07a60f6246dc8e911d90a5614a83048ebb12c4706406389b6018a23ec75d12650d46262835088eb11d423e48278792209a466c3191a0122f62588e0a914f13fc4ed489f89f62802446c20d13b9221e22a8a4c910b12ac5534875886e3952433c4fb140d11f6283847c82ef06d40bb48658962376241acdd108a223a444f483389ca185c6ae85e509f60f0c4838a0a905b01fc35c45c98932172240fccf119ea0b345b547c3814a303a3c9c26308011d9e1d2894a8ec312fc260884c8e7b1c5435c82490da91ce626084bd10c91cc600d83968db71b6c4164581917a25fa26ec3a510890da61868ab286c70d8c39c84510e790d8e229845510cd0d6e71b876111ed0cb622989ae864f22741b186c6825f2f243b3845312a5042e1d28948820f10cc501841f020e2ffc2c041078b0201dc6fe8d5f0232041c0858433119a243441987c1065a070c097872a8217160420f81071abe046414f8dfd00ee042c1b2835b1cb20da441a89131c761f0a097c1510b06163c695410b8b02357c08c829f053a37f403b8433069236ec25d871b064e185c2438d5d03aa1f1a083c5811abe04646fe84b500ee12ac219810b020e243441989090eaa04bc196c8331bae1f02097c45317a2160c2b18db30a161b2c1cf8a65110d042e20f84671c09041e2c08d5f083e042c21985811abe0a7c0158dfd00ee107c6b5812f020e25d422b832d09ba24a43e388391b72222a196c41f0b02357c6b5829f005604bc083897508ae10cc08c829d1bfa01dc1a4832d0e761f0c70187d08e3b06d46e5410b896a299411d860f021633042d3432d919212ac38e881f065a1fda38ec71d08a61e4a38ec71d0e611e4e3c988750e3b1c74196c1c5065921d60b28989090628023c9c7931379215e1568344904f0aa41f74635834e18d240bc3c714f20a2c3c0407784ca01da159c3a50fad0996132846907210aae15582b28e130ab41f743ad9b9e0eb470d463583420652159c3c7056618d2300ca7f068910a63d482470f710c9e40b832680f703f4384407783a6386403b84db00f6085c20f8581037e10a212ccb4f17ca02bc61e407b883e160470c81bf03a601ec51282590112180417d89f08c030d141f783cb0c0228a409746018012026a0dfc2ad138a323a03dc07700f6074c70c8581096a107c30082590112209c15482b1039a07840df8857041612643ed860f136e274c0f082ef05f2391c2f783b51bd2370242bc9c1035e381409741bf883e0fc424b820b035e06fc239482787de129424b88050415180613f841f0c020aa415881cd040e125c1f8812f138209641004601868a0fbc0858497040d10a60448be5085216da0a1c3450552209a03dc433126901de26d8581053e357c01583c709b212d420f82ad05520dbc1af8781039a050c254801503c20ed46be899500ee01ec3008c4b17de033461147db847e0be450e47a5885a31da3d0c39512f91d762178d928eaf0c5c71346e586ea2a2a370c1cb04a637244e98daf17011b0e03081ba8c7f175c00a4635896e33ec6c346019a322eac64445d98c021fda2ebc8fd067d1606219842f124115461d185d88a7f110c4ea855089c72894105442789f214fa111c4f909f626ba0ecc311010a0764194422181ba06120f6c3a30ead062e08c8a8281a3249c031c0630eba03440c581ed06ae222c4908221104626ec2c185808443229c2558bd1017a1b8422884550a4222343ac41ed8e36185c30a84a11116092c6d18823017a1f6c2eb418b86be03443ae84c10e36185c30a84a10b1e07b412581c9139e138c0f585a3044202ec490818b04460d261d289048447040c18683ad098212ac5e884270f42114453883c11ac20c3c70a418b8e36185c250818b0b4507b63ae80d10e36185c6ae88871c261e92068c75d01a20a6c489829b06c61b92068c29b125e130437280d11aba28ac3e840d18c2e10bc26f406385360f8c031883901a207b4445835709820d241d682231a96245431c89bb1aba160603e8b728693072426086350b46) (ReplayFast.packedGroup 6 0xd2c57d4a0196460d2c57c489b955205540a78aaa8e472eac391889b1bbe02c457b489b8e46226c570481594020d2c6008c0715f91f0e62082d31625169e282850104ce001416f8039102a0ada059c46f1bdd029e47285a70f86029c0598afd02a22bea3e1c0a5166a05445a145a78f86029c0598b02818b03142d34a01925e31824eec1ad035e155a4edc0fd11a524b644982c6805f00bc01a8b4a8f4f1c5c1ba87a704b21c323d3c71706ea1b645b182c719bd1b6638b8375187a1b644b580fd125a01ea010c0210f4d16c603b85b08a5b00cc081852c93ab069c0d68232805b00b41a149cf9b6a00540968142826f0f2c09b49cb89462fac67d49c996c629d24e2c503075206224e0c11f03b126f622c8453122926de22c87fa902f1dc422989708a3b136414f84351abe205c015851c8e07123c68883ee805b00b438149b185520ac40e645df87760dea1c7c38f02ca178c2958db308ae35b42ef497584a625d24c5c1251319233611f825a8e53049439448bd874a1d92450c1250fed1a2e09081250d15224e5b18e6080eb01d4696809a911b072c129888d1b9121de5b188cc90c7079c3de830090bf02f444947a7809e23a23c1c4ad13911dbe6a889e28e6f262c55f461380261e9a2f5c4550bd510be21780068bab136c21e442f885e175442f84b70756184c68f87370982218a39bc61310be0eac25b8d1f0baa1e0c39b83c309f60e8414e84e10c2e35741d584ad0ede18340e188628e6f184c42f83ab096e347c4d8461390be1464309811510ee130439b48778f06184c08a885f10ee1d12309c85f0a3222843c1885f117a114427d8a0f09c20e843118617053a0c5c2fd8d150c260b7c71348bd917a1c9243bc3c308a221dc270485f90be1e0c49fc4511c45217e3c1845109f60acc6d6879a8f0717543c1885f075612dc68f89a690bf24fc42f8616927f24fc272485f90be1fda4d8c5d50ff51e0e3fb81150f0517562ea89af89b6383a4a0c16d017d217e6ae828910bd208e10989e08bab1aac30b8d5d104617541e889b1136e26bc4a0861a90471aac30b8d5d1046175628c89bd0d56185c27c84ad176613cc2ea82b2937b0f442ec83631c262f22411c6ab0c2e357430a84f9136226dc4de8bb30e6e208c3b249bd87a217641b18e1310462f224dbc6ab0c2e12841e687f70d961e6a4d8c745079a1ea24d7c3a30ef5254e15089528d77185c3108d5d094215b435d46a181061a824d1c4251ca123f615688fc854f0c6415340799af601e2072c3a301c904a61d38128846308c46e441d9874a07624bcc4b112f1264e2598e7c93170b3455a498986ca11e245ec1650f5121de1d086170c2a0a7445e406780ce059a23ac47510ee283a11ac1cb09c608d24bfc3110eb925d64e98dc9034e36bc1004073834e01cc7164279823e35d212dc25b04f125ce0e4822688f3021423c8da909bd16f61e285bc92af31bc5a7815519711f763ee8e12902b20541f182bb0db51cce3998e130e4112262448a7692a70d9468949418f0611443bf493588d61da2499c3a91bf124be5548c85166514ae2958ada8bd704842f5491b80fa008a362c4250786272c50640239236008a27fc4fd09fe1b12496c2bb0dc5242e4a089570576242a48bc4ff09f6231a47fcd77101921de23b85ea90a70e944a840e381fa038a36cc9130db102a647f824910dd028e05480a315e120961b08cde902b214c412824b102a21da48ac4f91361244e07e88f28bd712b44c545818b02268a189c3130bd509361268a468f872fc43e18b66921b0b4456b40a99a6602bc0548bac8ed32d6c5188b590ed12426571814915c9241e218878c8147028c58147178e2e39aa47eccfb1bb51c5e0e9871691d30eac1804865876a2192367cba90d9d222659982c916610ff61fe8b3307f62ce2432c82919c920ce6268b670152303a3eac7d5154a2c940a78c628fab32343ea8c56805300a415a40a5814a053c57f40a597ae0294605482f83ce01821fec3fd15bd0936417814f049920be6568cb7197520ae4158b348c0f181c0a7882b99460b346524829911224a2223c44715b51da65188b5c8e2f1c341b0896a8d9f1b3c66b46ed898a1102368c4ad0dd91b3e5a782cd19bd1b262b481608d7b2c646758b168047304c15683ab173a20340118e771c86013a110c5090b3206dc08f82208d77316c4158dbe8d6b02143b446b3874a2532195c48306551ac660982ad1c8604b473b469d878a1164203468f85520ac400a43db874625f2126cb4d16aa111459d41238982138430b8d5d144e01f409189f2848b091473480cd04990f662a28408842b0e94374400783a6001a09bc12b0685001e0838007026e1af441784e50c4215b430f853b0c2e357407e8baf0c821fda09bc007020e130426f86171aba0f6409b83d30d3504de00383d90dae041c26084df0c2a163c30b8d5d042a1b2412281370fed085611e81070982137c30b8d5d09b6085400383d90dae1fdc6eb81190c4215b46e888e887b3001c08384c109be185c6ae83d887a714e43fb4289824a375a003c10709f6001c1e986b309ca185c31085770ada0a243468453036e166443880dd030a047c34e4289820e001c1e984e50c2e357414486b9096a1a7438b86b507560ab414f876f0d760f6c0e286370d610a26144869c8c8301fc32081da87a7))))) (q (q (q (ReplayFast.packedGroup 6 0x306c07fca25181103de2d68d62800b0acc00280f702160d2426e8431147a1aca07bc0ff096a0e7c09986c114ca392c3f785030566062445e80f710a6001426e86b30d96166c6978538826703fc1cf87ef0a06287411f88bd056612d45328e4b01ee214c083827881ff001407f80070d8103fe07b8853000a137473182490566070c099843b10da22f411e8e4b01fe06d4239845703161802099c39f0fde140c2ed40ff800a137420785e702320e143b340f7873e1fbc28180f7021628746fe876705660d2400284dd027a10ac07f823d047622f40ae8e6281ff03dc0858dfd0ece0e7c3f78503143a0d24215800509ba04f415986b3078a132c7258133057610242f885f71aba14f429c8bb5117a08fc73140f78566001421786c11c4a1d9c3f78503073e176c28480f7117a08f41ee8e4a81ef001426e81c3085e1b0471287670d66109451d40db873e14241d680f6800b1fbc06d810b0a060e7c00285db0d82391415940db8fde140c1cf8a1d000b0acc002841f00ee353c360400581fe1d9c0b088bd0266132411e8e4b02ce042c1a486b305760f1400284430b12158c2a28621080a110469c845710a638a4360400581fe1d9c0b3810b0d660f140b088bd02660d2415d80db099204640a4800508121b042a2861d1a71059e07f876702c222f411e8e4b0a12086a099c3a51275036e0b088bd047a392c09981911b7e059c2b680db04e1059e0b38125021604640b088bd01fe06343b3419182ce0494085811902c222f407f87670ac606363108d390d82001621d800482cf058445e823d1c9604cc221853f1aba214c2d584d704da090c6844161826603fc3b381b7023e058408583c1084a358c44385ed0ac6059c0ed416181fe1d9c099811f036e0d24215818d0ad2058401e8214831b03fc3b38133023e06dc28485771aba06140ed81670c4234e46b886c082cf15b4506413381fe398c11f823b0566392c0e288bd0ece1f4c2c485630a5e18846b18d390216396c36040ff81fe398c11f823b056604cc72b88528267392c45e813302162dec360807704f104ce72581c5117a0f343608ab9083e28ec35940ff8d6604cc3f780ff117a0acc11e8e4b038a059c0858125145e10c41a4416789b2144c1e38be1070a26c467b812b095104ce07f88bd056608f472581c50d82391403b810b06be37546c640ff94060acc08f817302620224628821480cb13441cd406187be1b7403f87c0800b000c25a834501fe00140e0885700c20fc424b806481ff215c1f8849700c208fc032c37113b20e6c10b86ad020e339a030c85701120fc424b834515b2209c00187db058e0dc44ec839b17e22fb410b81070db10156305801d822e0c72002c51705fe0672001c49d00060fbc17d82ef0d860012001c50d0a0605cc00181a700c2061c1f6818d035206ac18082df1a4a0adc6cd816b1c3a059c07f81e50616007420a805480c3143c24e834305f60674177806080071274287800300ca066a001c50f069605cc0c882f3000a387400181670266077c23580e900b607940d68445060e14b409f434b88e20662196c4af08fd0cae0b68198857f152c195421f9aba14dc3ff421d86961f520ddc00b0be505ee1bc83b482d3022467486af17c9040e63a8cbb02f62e82068c30d14e6146c23040698262018c52c4059824a0162031c05910020494396405990021e3201cc32d0f1d004e009805900c604fc01c800503be01840d480031be2040c3098d6b036205cc00181e508e605a41f6857302d601a43544039827e143c281849d092a1404282800d0022004c16f8d251bca0adc0b582cb05e603d4238846b0376079420e8039080609ec36d40638a0614040d38147035a068400183f7007200140b381af008a0b7c6d881e5056e00d41dc836903c5016602e8059083e1414402813f01a2018c2ca40d180b2107c402813f0a06127424a85010a0a03442cb819f00c20afc01c80031a4a0adc1f1821d08320ffc0e0852102ca1d6a068c05902a2059a031c41f093a125409d8151083220bc0b3405980c6140c27b85010a0a004400984c701a203d421c8147027e16543e5883b107e210c41e845108b2130c0f2846d0356059c6b480030292016410f8783088e0e0c41b47cb8026051c09f813d125624c451e87ca8b2b204409e888e898f140c28284c7123a217c70e44c7887603d2031c5030a0a38747188505020e018c4088add1709018e05e81070a0a018c2818501106e247c6ba89fb0232357c48c41eb898e07ac6c185948413070c09e82090a7128c66b58781878e10dc2688781035e0b046a3415d8a7206dc0ae49d79aba171c4eb4a2988a629a24ebc1d7090e275a50fc1b701e5283606c8598846b072c4d98234941308f421d84d3100a08d2503c1cb1cf10f3603b83cc940705cc28e48d7820e186a209c4d9078e0a7c21a87bd082505fe1d485da81e7047c0bf80f31b551f2625684b10f911ece46b87b294030aec0ad492f841e134c10b48ef968e32440a98cce83a3074411c415b91de056c5b081511665056e0ad814f194d23be6618b4102a6322a44dc035008e0c0c6cf407b80f623ba40ac4d11a1d00ae015802518b911d65a68b5107022c1a056c07708e902ae05580ad16311da616387688f871f0c16582d916291a3e2588bb0805b1a3c016434b902a226c5008149125e) (q (ReplayFast.packedGroup 6 0x8560f78215093606b411c42158342359c0d7843908e508160b68a2083f71cbc3c7811f100506ce12f877c81a3077c054801b05d60c84068846b08e235340d94145842227d461340d181a208e424d8d0d077503460d88be88153077c0b683a901a207ec3c9823b0a26119c2818ded045a08ac054814509b206cc23884168153119c054862d09a222fa054c0070422018c6338d49015226a20fdc1df0a060ea40b685db0a2e1ff410a82550422001c0318a5281a3077c28183a902da086c6f680d1092608b428b40d1875205b40ef8503043608a46f68237046611ac238843d0966176c11581b301a2051c6b3800b062e013c2f0830081a30ea46f685030bb608ac235841f02da077c060821901a208142768e5f0e4626ec002801903f637444c688da80331a2c00c41fb98562edc6128c31088a16a2068c1fb077628840ee8c7518ce35240688c70846705b40ef82370752086c1148ded0466097c40284e2846f0954737423383be0ea40b6821b0452001c1198d0f08f908ce119820f18e508ce6878062845312642ef421b84ca343424d8cfd099e39c4108847d000e018c63942158a2e124c11941fd854e18fa0f7c513092608da0efc1df003622b41dd8cfd1a1907961d2847883bf0ea40ef85030a2e08bc11481ab0c1612641d4839707e60eea0efc49107520dec24584930a2634141dd416d875208f4281851703be05b42498d4d1cf1077e00d83a90a0608f46e6837a836b020403f879683371fdc08383a0832309742ab418d827a00320c5c3c707de1ef443a416782ce0aec37180fd11b1059e37e80fd11c5033e5e68bd902962bba056c4a307d60b9a01fce0916a9007e3eb803f003e225c37481611582237a01fc03f015a033c21d8948807f007c44b816111be091c4a88b450159007e0678949015a00fc00f87651412097c01f4161819e252401f8e5b0159033e4828431024a00144c6894c8187201462c403f8fae1ba449d803f129621140e184cb0b4a024c06781ee807f007c3b280ad007e25343eb890502c225240618be082c32114085c431147900fe056803f01c3134421c8d0e807f03844a488450fae252c212803e81c3042c07080ad08762052085c0ad0876172c24b8d0e81c3211469a85a5041e0032067c5911aba28aa056c0ad129e369c01a88450982138430e8545000a254430d894d000e038434e894a815b253c01a88450982007c3b287d7019e252425a80ad112e369c4f98b6f09c2046430b84a1048a237c68f83a9128602f444a862a819f253c01a842e815b1f5c01a8845129e02b408c80ce815b00d44a7801f0eca25040034035929e001403b894d09f602b444b810b12a200d400f876504c2135c0e588f1096a18dc1c883a9035e1222085c0ad112e25344a78077000a12ec355861b0c3a23c42a2810b129624ec2208904821712d403b86ab0396007c3b2823d0a0a001426c8d5f053e26540958883063e24ec028894281ff091c2d840ad929e01dc1328951015a1aaa070c01f0eca23c414f80c380061f6a056c6170fae35746df807f0dd100d650784bf1275007e002801f129211540908035129e02b42174035803e00d446f81730fae030c4228ab9111a10e444b894b1b5628b42fc40c3803e252448284310fae00fe51e894c803f1f5c01f817300ae00d446f803f1cb6211400f894a80af28c46af403f81862544002894f00ae01dc01f861a80af253c42280571abe04643eb80cf820e27ca02bc94f108a252c02b8d3881872534061894f020e1f5c08f80cf038a28bc4a48dfd129612f41af8a1a819f030c4a78107129a13ec01a88df112e08ec12b840112960f14067884504b6135c11a40cf929e00d446f82570802252c25e87d7023e14e42d28209110a162449d8545069a1022061c94d006a237c26787d7023e2d1420f843b129228f4422820d08f60e3c44b40578c2e357447c403f88a6253201ac94d08a613ec00281b70dd22ebc2d584f309621f5a00fc93b099a082404986e880331a5c08f86a680232f1c5ee815515d10036619803f17a603fc085800d192a2924008400d801a030a008c01901de058464b80571136367400f8e16801b2984160800d00220bf401a40c3807e033a01ac0c30c6e013a00fc019007e038200cc0351932058464b803f17a6042c649801f064a0a1459782d7153a006201ac0351936059c524810b807e042c5e94035993600fc5e9803502170bec07f4035806a015e02b8b2e806b058464b8167192a0c0c1438c93031600d4023810b1369062e29183b3007e2f4c00f8161192e0b8c152837907a20a6c1da4167807e0b0416283b7075239845b8836e82c300fc5e98c3305e603fa070c0e1019d05761bc82ec81ff03645c740e1869e03fa00cc01903f900fe01f8088810f34c4070403f807e021c64a87bd14c2298c6ed8499094e22fa057cd0b085e1e82043c03f054e32640438c93138602ba043c03f19320c8c04382ef055a325c1438b2f05a20a6c15e83bb193500fe191833919262cbc619803f05b2292464e837508720b12057c2c1192a0b244878347076e326a01fc0570032021c01f85410a460a0c1518c9505020b02043c0af186501c6044808700e20c12099c555017102be0578b2e819f306c0668bd2815f37140578b8f144a033a057c0af17a617d46e240cf819e306a085c0e901d6) (ReplayFast.packedGroup 6 0x2c62094c0ff08961fd207fc0ff08561f1a07fc1410ff2001c1fb814102521fe440486151a061fec3dc87f708b21c1407f81df002a39d20b8c243140d050609487fb09861f1c0a084d302e210ec3f987f708b2066c0e889eb0c76163422087e283a3015c12185bb0851066e3e380050da2007a0b8c7c707ee1ee43f182c51bd60aec62341418f361ee409487fb02821fda094c1d10ff2044613280068153390c15689cb06ea376a02bc0a90fea00443fc843900ae1f1c35287f3144204c401e8431165102a61fb80110ff21fdc39287c7085602a421d812903be05940888df7058e1f8c15d8cb306da05c2088c7f7078a1c942298005003e12bc08889b7113d04a600887f908761f1c21587f707ee1c9400a81d1104e188c3fd82c7098604a400f84af1cea26f2094c2ad076a39d440f40a98f8e10ac3fb87f3144202a44c6823903bd044600881d10ff102a6392816507a20f1400887f9144210946b18e850a56178c3dc845708b2163c29487fb042a35bc3cd40118e4a08a43fa80a90fe611543fb819b09f6108425e8db7141e04640088622815304a411487f5097a1c943fb810709f6114c0888a0f073e188c0548e00822308a43fa87f7078a041c09484bd0e4a08bc3e3822d09be185c30e82330a8a08c43cd81110fc508be08387f7025208a43fa84bd0e4a08dc1198617045d08de3e3812904521fd426d82310a321e6c6b58d35130e1f8c1b782c7027a2e52119c5fb09420f1422984fb097a12ac0ef82651a7e0594113860d089a02ec05e830f05be182c3f641298ff613e411487f5097a1c9408387f70252114c11c8a0e845308a43f9842f00ee08a43f98725144208cc72b84010f7209840db81df1cf61fda119c2290e4a1fcc3fd84bb10d21fda114cdfd046e0a7a0cdc1070e4a1fdc22984fb0452001431187f30fee0f0c39281df02ca114c1d38317046617f422682df0eae0b9c3f1829d097e066a119c1070fee18642bf8a0b053a15bc4e14129820e1c943fb81df02ca1fec11984bb000a188c12287f3025213843ab8b830c2d09163928233000a188c18b87fb020e1fdc22982370046323c3ab835705be293c30b85fb1b9e0a7c3fa4239802a188a11bc7250ff6136c3fb810708a60ab4002898717f508ce3fb845311ae1fea117c87909bd08b61ab84db170e261a06dc2650fea01dc3fd88090c2e185468180db045711443fb40db8bf6077c25589ab13fe1fb4002831701b61fda0e8c22b0d4a38943fa87e303a21f1a115ce250fea1f1c11584ed0d4a00f43f182c505763502115c7c71c4a1fd43f182c5057634f43524229941e12fc3f14225847a06f4195421b896a347a084c9c30212264210cc827139d085620389e918c9077e0ef80c1818222da0efc2050876077c0c588b283bf0fdc0ef820481830304002801f1b4a041c23c87a881830814060821502321ed210ac7a9018222dc4458433042a086445984bd09be185c6ae8b7d03b508665cc820483630eac35840c1840a10ec6fb80c10f0206c210ac205064e22dc0608327116e08140d981b0840b1b1c0f788b711160dac458842f085a1ea40928265117212ec50c88b483df081445881ef157210e445986c70f520494106807f03b61624297827f1ac61d12102c88b11621ea443d81250d8e00f407e807f0836155405c83611139080e09281b714b61b220d8c8b3040606c445842039166206421d888b0e06227415d88051c9d07be3d4888b0862206451e88b4836710dc0c540c1913a10ec3d486c703be2b6408c81b3018214720efc43b11661b1c44e888b03a30b1455e41b3803e001435040c1887637dc445889d17fe0eac06088b3100a0b1c50041b1911610ac40c813d0f5235e409286c7007a233c0af418f859a2ada0b6cc4718860b3458c4169802a0bb20b3c357037e2e1c15683e9068229bc0384145831e11ca032c43700c9050e042832c8283116434e824f0449045e03085b705761a8a068c3c5145103060c78003143902a600a8240807f11ac01f408b8d3e2d1a016c4c3137900560b683a90a060044098860f096a2874532802d003639b4398837b002a08b4115849907da0e4c045846f144a32fc054835707360d7a054c371073608446e9408b8932022c6b888a881170e746a2836f06be08440b4402d802205b41d48131096a29941dd8dfd08d238a4132800704221e9a00acd7f060100461d480a9096a299400a802d0182357c003814308762684108808b027a0044006408b800e2182008c2110342051c1e588af01161ab4008402d875202a425a8a65002a001c6af8503022e08444d0802d028a128c24b83c901a2359c1638141001905166af83a9096a29940038117134208441f8834305520ac4163846b028200340d381ad03a105060a58cfe805b02a401681178876172c1a284a305de182a016c3a9015212d45328015042202a46af83a9096a2994003802d134103460d88a38805b02a458783a9096a29946af82c502ce2d2a00ac02d075202a425a8a65002a0d0c1a2825f0bd2080a00ac3a90a0602a450e82ef05520ac40a28d3b072e0dec00a822f022d00b61d480a902da069c06881b3018205141bd86890946022c1a182fb028200b20a2c265077503460d38d0700360c840d940a98a060ea40ef80a905d6006c19081ef14ca034410281b300360a6410a82f30289))) (q (ReplayFast.packedGroup 6 0x6ec0388d570aca0a9c037849907360b041358471028e0872037c04f075604e40388d570aca12cc6ed81fd00de06342f7821d04d6051a0c6c4b31a221344206839a82cf14641d58341067e1f9420f849f03120ab414e8d5713da0c3c4dd872303be13fc00c84430b1214bc0b3870712f22904135869882cf1ae4520868c82170d84383810b0e1505960f08e72816b2c0c05a8bfc804b0ad4012819c80e309ac038410f884a354a080c2ab034e0652058c1b51c81025e0e0813080e30b146ab804f012e1adc03884cb0d4a04f405882850202243c0b381648203090c35b89dd034e043c37f8e6f0201059e04b86a51aae1adc0588a270b1215142978071027a243c215829d1bea1bdc0b389dd0dfe1a7437d4167921e06340b38ae505a22f520b3c0890676059a0c6cbd7055a0222058c0711aae025c35b813d0d4a01f404286e7031a02c454582fb04522e4c06c8c348453069c69a81a1045e2e2c349418d858e344453a40b1812e02c2080c24b03bd02c6487807d0d4a0214373810101620bec545410180fa1a9404282990dcd02c603e890d158d025e48780711aae00f404b8101027a01f46ab80b1028e003c04e872281632cd40588b0c820301fc3cc4097921e00f4038842b009e355c04b8b63058e06ec0a38101027a212a080c1bb0112243c0b28b370c122c6c05f8b871b11025e01e842b0966040457884e9109604f457280970e4501c66ab884f121e1be401e818d0fce28ac2c4852f00fe0eac49682290aca0acc0388305004e127c5c38189020624da159c3ab0fce1be403f829d055a25bc2d78431024a0f9409c81890ee508a61d587e715162bb40808aeb053a0ab4167818912de2b143b9418d8fce1be403f890f011224f41b38aec82070494159404f817e0634161849909ea10ec02789d9067a0c142d7851504ee11c453d404f820613d421d818d009e39fc68b8125045221945f28c6f13861dba114c2c50d9d040e27a843b1242040c73f8d5705c6213435c82bb06c208a2171c18d02060b0c24c813d05fe00344ec82770a2a0c120c6c4f5087606344908e7f1a22040c13f813105c61bdc67c877085c704c415d8825003231aa0c6c10307820a7402784f5083e2e9a0b2c82b11120b5c1688ca0820713d421d8e7f1aae217409f804f09ea107c73f8103024a21642c4852f15b6267a081ce7f132d02560428958809f02540278e7f0b6d0256161807d05d5013e161807d0932177417682e30586126c73f8d171aae025409e800d034e06b469a8147034209dc737800b047e1bc4027876d148605944ae409585da0b8c161849b1cfe355c0c681af034e06b469a8147034209dc737800b047e013c04a845919a2040c1258742812b1fdc04a86b504962e7a13bc1ad034209da17fce7f1aae04f40068d350342255a176c0850103020435242e380fa0b0c24c85dd05c50bae24c85dc85c7355c0da86a51aae06d471f42bf9a6a0b1c0e0860716022d941a78b5e857b224c16042b78aa60a6a159c11f0ee1098626b823d04c2201c2ac42b19b7e077a155cae7121205540a78bc283d707ac34a4159899e0e1a0a6c159029a052c59e4159990e056459541eb81fa1d320a4c1c3155a0924547814903d50aa622181de854b38440668dbe8547209c30942998c0a1772142c1c30ae2289a141c39b125e13d2140c07709c109e61e08289024a1094519426d802a0eac43b8023055a23fa07bc0f7131d097e1d2825b810a095e09281db174e0afc2c540dd81ba3032127c5e5024a2b4a122c43b090108e600c844282db1f0c0b64237892e1c22119c60f0b0908c62e78a26845b1244116422f9a6a1f82116c49f0b9108a61628cde83a301fc5df418b80ee1aaa09bc459153104a6094843b086a08440c58137028e07420c5c43508760fb40c581d1801a001c0d5c861027a26820c5c2fb0fc10506739801e825304a421d8435135e21844d0813d042608a2094ce0504fe070411f80030426062417e81ab0331036e0028989003d02fe02b80ff027e383c033c13f0ff203fc03b8067017e1fcc06d8519002a1fdc09487ec817f019c3fa80ff017e115c6b787fb08b21fda05fc05701fe08fc352813f0ff21f1c1b5803d0316050405f8b688317000c02b414180ae03fc09f86a50ff201dc3e3836b007a11ac11f8b6701ea02fe739837680cf04fc3fc807701fe015c72b87fb0d56185c2e38067053e357c21a829d025603d4155814080cf04fc3fc807701fe395c3fd86ab0c2e179425d8057038208fc3f987f715b61f1c08c8bbd1bc602fc71a85b9034e019a09fc6a50316015c07f81d11aae04fc69a81a7017d04fe02b80ff03161f1c01e81d11aae1fd43cd813d096608fc09f8b350a2e0eac4fb422993c206b400642158102007a0e8c05701fe0744106827e83a31f1c0c587f500ae03fc01e842b0f3604f40e884ed04fd07464028b3683171f1c07f8b710d4a00f421c820d0f361f8c04f818b01261fcc2188b02833708344664141803e00143f18955155d04a63e38005003e27dc18940ff82521fe400381070fee03fc3fa814117321fcc43c845109f6139443886170c461794505829d1c99050626c87f90f8e015c002801f130e1b4427287f30c2e12d41e3829f1abe171c67b829d136204ac2548cae825303fc3fa84390f8e1ee40948bff0d4a37ac3f9803d0862) (q (ReplayFast.packedGroup 6 0x844e18027033710ec1ba4027896a00844c883170e120d1424b8027033500866f98023004223a20cdc5010c5d0656352823903bd01ce26c8dc904a601cc4e9419181ca185c03b84ab09e6186c27e898481cb01dc072418d824a1e52020c04104a103e602080f8831701042a74187952a1c320c1ccdb0f76338a0c0c1eb0216236a0bfc2af19f505f625a85c282ef047c6f34167901e25ec0ec895e82cb1154462416188d206420a9c70101fa239a0a6c04f03e105065af84ed16c104e62348135837a11ca088c763010a204a067c91b03b5031e04189d6814f278c25b8d54814b290c0bb817918bd021e59b8b6108062db2023c0bf1af2029a022c4251a6d003e10b800e80870dd4647400f8112003c05240418082021c0838683008626e2020c683010e041c02080438bfa18640724041810e01041348007018e033c3408043008e011408884770906121414086171aba128429b867f1732357c00281190712089c0ea8659002a194a088c0c7019e1a040238045089e115c33f8087008209a42098006819f011c02287ab0d0d031e043804104d20442020c041010e031c0c580cf0d0d031e0438135098212ec06341358082021c08384e0819f021c03b80410ce2395c0e98a5d0d01031e0208087085e19a43338dfd1a721a02020c6710c2e031c06784a10272346c09a85fb0aee010402289b90c9e115431241398bf612842ae81391372010c02087f70c6219d209cc015027104d628c8138819f185c2fd85370942033c09c89b9026904e632e8d810cd9033e02180470a0a08ec06789b90cfa18447398674819f08ec2828043008e19ec3088e730ce5031e06380cf002a08ec2828e730c2e050429b8d5d0aba04e40a98a6b096a299417e8de2828312d45328087028205340d381070476141429b855d008e010400a8e7302720bf45d18b91086a1a0409e8153808601043188662829b011c020804505fa2e5a0a0cd0702d1033e4e9819f019d031e0ef8617018e185c2508d8100cd031e06384a103be360402186510b46197a063c4a11aba010c02280c7028236044b986508283192432985390cc1031e2fd84a10086011c022821b02820efc24b8e87026a113c22b83b1018e2de417b8c1c8273010c0238138828312840218045028219444b98652828312846c08d5d0aba010c02086611bae18c408c88af0cd504e632b86110cb104d63fb8d810cdd045e04484b717e9039e08380e583a61392043c08701ce19c2043c08701ca1932043c0870d0a011408b843b115a20140a64117810e047c08b4087810e196a08bc7f70cba06dc09a40878086010408b813901fa01fc0434117836e1a140218041008a05f42bc857d1a5e15240ed863100fa091400f40e5822e19e407386710086011c0208677062a039407e8642822f045c09f8684822f058408b8153008601040ef823d02ca162c2a48631028105960b28a2682c3058434381170d0a12cc0ef8665047a18dc314838d15a9045e05f811702cb02fc03f864282c31a0c0b080e702ca059c02180450ca6258c32a416782c205946c081de82cb05843428047008a16742a389b90f561a0432d8165036619b20b2c67f0d0a010c0228385023216820b0c23d0d0a054c0bf415b89a608d20a9cd7b144504e63238645008201144dc8575030504d62298041008a04844dc85750301045e4558d8081cf045c34286790cee010c0238045027e039c44681df1b0216842cf811f0a9a19341c5819b0d0d039e32186790746010c020813f01ce199208bc685022e27143264117827e013c1ab811f022e010c0208005003e021431887410abd045e09f8043008a0e9c6cb85a103bd045615c85c0821710bc03b8115017d033e12a8a80816b0ac405f40b1830e06a413d40ab85aa04d2053c1d5017d02963568bb8801f244c38640098012003c174409d906602ac05a4097855203fa038c3c1084a17aa037ccf3194a054c5af40658bae044c19f404f809e02fa030c1551901013e04b810b00de01c44ec8065009e09ac04e8bcb0b6e018415d82c518f5027608f869117be0554576404f84d6042c04b806f13b2019404e804f0342078413982750bb611b41d48557076a04e204ecd570736125c26881a11956027404f8722813b1b7c218842b0b961c42032c04f13b2355c2598d6b0262183c032809d03c202942f787230dbe10ec17c8768814b35ac0988065058e355c69a860f013a10ec0524097821601bc6ab80b1012e0e6c15184d1058e34d40e0809f014b056c47280a7022d025e21d80b100de042c30982c104d601c46ab8d51013a184c3f489d9138a025c69a80cf076a0afc36f8061014a2bb2067c29b126a0642058c23f138a042c03780b1076a070412e827a816308fc058806513b2033c31a813980e22f14644858110520aec01e8101858a2d7a067c071009e355c04f8d8f058a2774139821c8163355c0b084d1019e1bac05884250b6d033e267823f0272040409281a10f42033a0b0c04f1aae0e6c20f81611b1e378413981af01620aaa0b0c41f1aae02c409c81250f4227645f7413980e22f345e58c8906ba0582058c6eb016228f42d4410b811201be0b381bb00de23f40138b8680df059c0388d570aca0eac2d7806f0e3206244f7811f0f3a259c3ac406f82ce16bc0388d570dbe01bc09280190d7208fc085816480df) (ReplayFast.packedGroup 6 0x12dc09e8068815f11c402384b509660b1423e8ac313fa0bec0c789e48093067c02480470a22218c05780cf05a627340bc89c681c312cc25b84710335033e06781791509033e2388a58815f295c0bc8a7c80e312d425980ae80df271c16c8a5480d312d42598068808f011c03780cf124604fc0018e2516e210e44908929041a243c09288d3098a01c40ef853f0e3a2a62038c0cf000624840378923124a1144023813f16e2083446981250dbe2f444ed807f03b61a3c6ae89e702e9011e0678071008e06cc4904047819e038405f812507a21b7c027890f06e203ec0da80cf125220e402381ef0b06092c50840fb8a32038606780e100e3248c037c0cf17a20484038817302ca130c08e8269047e24941e2845900de27143e281b912421f242288867128e189c48a842706fa118c07d81c10d8a0412037c925024206e40378920823b058c08e87f682c7033c001892102e210942f8816302ca04844c6869d031905c60678003124212b408e812117a208ac279411d82c605941fb80cf1072070c0b885910be2237446a89a3023905c60b18839019e3574144811c82c7059426180710242033c00189210f920f0421281cd03b21fdc228889f037e109c0b1817083b3033c0018921131624920e6c16508b224920dfc7b3084d0596067811d036a1f44258893902422f4422884f10a5e0112038c1b912420594390812117a201c20b2c12117a206e44908125084a05943ac41b98006033a0dac0cf00060a6a090c7c70a12033c0908003124206d402281250bda158c56e81da836b033c0018921038a05de2848045024a2a8a090c12102eb0e7c06784b30c6e00540f640dd81ba394a090c7c7019e000c4908d630bda158c0908dab03b62b7406780031242358c2f685610ada0e7c0678d9704420e8c00a88d0823b000c49040cf82ea24840bb8005015205d44908177000a249c08e80e50c2e35743e380cf0eb104760ba892102ee249c08388390982138430b8d5d000a1f1c08e802282ef249c0bb817509562f440da80e50c2e13cc49284530eb1033e08f80ce836b249c490810717a220e42608a0f09c2185c6ae81b508a60f4a0dac7210e66375c513873b0ea905de0ba8921008605dc0d8c375037d05de09e892682eb249c2558bd1085e039430c8d991c6613ba0a1c3a5028503ce13280f2827b02fc09ccd29003d04a634b84530e2503c626b80f101e7004400340f1817e05d407884cf09aa268426b8849027a12e4096895b0ed6009c1e28539083e162448583d881e305d426784d5134204e43d684d7097206c40968027083e04a409e81b5114a243c3bb8977023e0824079817701a2057c0dc845b007a03c20dac1c3122e0c440da874b118e16f429c41b5862204f40da875f0f220aec1e28d610be210220dac1c3138104a6428882110de04b41e2873f0252160c6d541b189ae133c43084cf027200540da898282eb133c4cd8175099e13544d081b1084a07341888a3d12b5073626784d51342109451e8976836325e4283827882eb133c26b88608273133c1af40a5948602940ba8b9a802304e4058801083270d940f24011820e074c09c80210021025e5108096804b1fa401241398362064c09c41b18362073421782b7053610bc39c80bf0f4a1dfc42d84df0c2e357429c41cd8326136c03b8e190e2e04c45108c828363064c5fc419b86de264a0c9c5d509aa119409b417d89be059e30b8d5d016904de12e83f2826b041c2ec83630fba04ba008c011015b079400f408787fa021a001c43b0006013c14140039cba10ec0018827026a13ac543834507de183c251849d014e02b41b8413588760b8411b89be8007000c09a8043092e351209ac04301620a0c3848370825313244bf40038252010c6fb800318a60ab40d88345075608640c9887f101904b6094812b008636d40588007042204b40d38147035e06b414f8a5f10e60bbc6588cd1199611144d2412d816204ac003812d04ce21cc02180b1042223ba096c0b104220034003812914be06aa094c129077504ae021812b07de0bec112412b847a129468e8043026904a60218138812f0aa405f4043825202c402181190256039430b8d5d012e04a409580e50c2e35740018043023210ec058823d002a09840e9812d02fa0dba096c3b5025a39d40ed807d042e0964644412d842e3392095c129000610ec095823d002a09840e5817d13aa0d7c1b783b51a162d94654814f153d04ae05f81df087602c4479843b008604642218583038a10d44d0812907da0fa4095812d096a26941e2813712d6066c26481670eba0c544c14137898604da0b3ce2b1c9a07340b384d70951066e1ab88fd06bd018609e87a2808711c4021843b00c20d7c1ba87e10fa9018621d87b4808710ec21a82fb0686128c247804305f6066417e82f30686128c21d80b108e20dd41dd837b00c2085c367406186be20a45b2806119890666132843b03362e1c0588007001d02c60e0823f096a000c2dc8de3016206620eac371009d06d6042823082bf15ac0af419d824e0592037c4251315009e0108b4500421eb40ce88051bfa0994381890f06be0dbc03780270426339a013cbd1020e26843e7875f10820ffc1fc83fb023e009a0cecdfd04ca00845a2835f06de084c673810708562682013c4c90386375c2c485830a8a163c2054021855a)))) (q (q (ReplayFast.packedGroup 6 0x35740028023015e01f405a403380220c5c70c8c8e802301dc01980f3020e004402380dd0262039430b8d5d014200e4029809700961e3c02888028097039430b8d5d020e012c02b805187560c5c1bf811f03b6042406f80d505ea2dda025c0110e4e01cc34b403981ca1864008822309560e8c025803909dd012e0e981070022186c40b86151a06185c29b80510095025e06e80e50c2e357401980f3020e004404b861b0bb204a403f8a2103b5028606e80e50c2e357401980f3020e004405d80a100a60e8c04b861b0bb204a403f821f03b60ebc08140a181ba039430b8d5d008e00cc0798097014201cc02b40a1806600540ca4073807a12ec072861f0a7618742a286171aba074c083801100fe36f40ed80b9023e040c07e878b0e8e1bb43a780730f11025e06e80e50c2e3574008871503f611744014077806603cc08381d3012e01dc09781e50bb101de072861703a600441118107015a01da04bc0f30066041c0e980110ec2137c30b8d5d044604d406d807797661f62019c03301e600444ce4051875e071c21f87cc8067004403b8033020e072c11e80110d56259400a805307b6014203bc011020e1aac30b8d5d017e02d403f8706806b2644029401189b610bc07286170b8e011c03b8011002a014c4a98034802301dc460801080ef0f44102842f01ca185c6ae8acd00ce10ba008c10b0022028421780e50c2e35743fb88a10886106c3a485190d690046050842f01ca185c2f2807700220f4456d81fb0216025c050842f00ee039430b85e515b6114430a8d030bf603a411d81cb0fe21b8439440e9812e014c217807701ca185c2f28adb08a20f4425589ab0e3d025e21780e50c2e35741e88015012d039e1bd80528167348402940a187a2060421780e50c4215b430f853b0c2e3574085874d0d2a09c4023836b0c82015a025c6150ba2340c30b85370f9a0ebc18a83511ab204540e3403b9bfe13b455d89dd000602cc0ab81311a360eda01bc003132d00be1ac80468053039c092802901d602846014029824a0f440238431053a2c7c3de8c6b05a231bc17d8b89007600dc01780e701b20f945e3804b067200a4181828d18d9028607680e918ce306405081ff034629ea073c047024a039c01e8b0a81cf1ef40238431053a093c30b80e702c604943868b0b184e30a427682d11859058e0928047086230bc09280470862058c64183d105f62e340b780d9179d058e0238431024a1ef470f415999b233541c08c1e82a72bcc5754017802e24ca03ac01700e901e600b8078829f005c6b3413f802e17ba096c017052d04ae00b828e821b005c0864123802e145a090c1f5182904760b380e480e7072c0394111802e3882082c06b01360c6c17340fb808e0af40c140f98752014a071c13d01ba038c01080f9086a23ac20f8007055a1464011807d1aee23a44a2835702f903e600b80dd1bee038c42b860f01f2128c24e84971aaa008a07cc70901b9038e06e84db0259037621780328093005c16a85be80670124019885a8093011c05f8049085e38bc00880dd0c2e357406dc6eb0c7a036a070c01714c9012621780bf0b8a0124416842f01c2014c2e2801101ba18542e88707133a0d4c4b24049960a0122070c42f017e00442e280dd0c2e35740708dbf160a005440d40e1862e0e9c03e8e19067d037638d8b2c81b71f645138846819f0b1c6888294818b070c1248586816f06741e080dc80df0a840234069802e18da029c0bf0e0201a40a980cf130a02dc02980c5000601fc509897d03be072c09281db0b1635742a485ab04de1664121877b14ee01bc05d80e2819f056405b4053816e056442a806902a6261406284e71912014a062c06911cd02de03488e700d202fc4c18007020e039407989850d76077c05b80db008d02de4c080bf015e24fc4be40af825609b2038c0210332215a037c017152501a6034806f13060394038877b017e185c6ae8077008e36ac06d851903bd024e30780c480e301bc4c18011130a02c405f897d0e0201fc461406f83aa02fc034820d009e000c5b88e8d0e020ed4023807f00de1e8401e812515d216bc58f406f808e2f9c19b8339125a33645a882cd19c101a6034898300de10bc4be406f80de01a44c1406f817e02c40838855038627cc091811f022101a6023804f06ae258409f88550e0201fc51580930b1614ec01e80b6809310bc42d403383ba001a012c5270a4a062c07c803303d1005e71e801719de277a00bc025002e33bc3de8ab4802f011c16c8cef002d009625984b7197a12dc02382d319da005e00b8ad1077611ac245813704ca2a8200bc511096a122c25984b70922038402380fb19de0094024829d05de0bec1bd835f157e2b244fc830905a60a1c4c9846b076201c43d08d0b0216039400b86170a8617942bd8a0b05c9012639b82d705a22ac2012c02519de011c07087bd009238f4208814f14d901260378068804b33bc02380e1009212d428984b7152e0b4416d80cf15222a6c14585b514a2009405740fb896612dc677835f159d038625984b71c7a0dcc4ef40cf8092274416b8a8c815f011c25b886b1ac901260708049008e12d425981bd020e241a024c4b502e604c4024406f85b60b5c55b4069956a0b645684049809205cc02384b5096611c4057806908de041c6c580630f7a01ba034c17308e2) (q (ReplayFast.packedGroup 6 0x13c00084ed09d60cd419882ad0262034c07a813f029e055a009c00105f6004c015c007000208fc00181c10056285a057cb71000d004e003800101a6000c098801308e209f40d68a7a802704c45108c728003001c027800109da11c413e81ad000e013c276800308e209fc0974001800e013c000849709a213ac13f80130a2a0fbc13b81311511004e01b80fa8003001c170800104ea08fc0018473026206bc0ab4001800e2ae47398501007235ec009817b02ba000203cc079034901360268158815308f40f540978106031c099409387aa368203bcb3f0e1d01ce5a38ccd016202ac6648d11198d018e21c800680af00f45a54051968e319c0aa8cb4809b11d406180e2808731f464080b1164d00b651089ee804709ac00340158006001a005c015000e002c251849f093200241618117029a1c8c0fc8a250b760eac1a082fb0046017c4f84023800e013c47081df017e39244b6401599f60eac0bf804d128a0c02007c0bd15ea327a003c00f000e02a4075400f800e018c00780eb01b612c404988e100122e640218077021200541d7802d0045003e0078043800e03ac020803900c602bc088400f801e025c2298022801f003c00380af01d5003e00780730012015c0218051062a12c44534073801201ca007c015018213f4123803b01ba12c4007403b848e1542007c50b0ace13bc69782a50521001e00480e501a2003c00a8007017e067404b400f800e028400780bf0076001a007c00f03bd018e01180eb01e603a45cc8063000e0054050898c81d304a4074823301d903a607487b501d503b607580e901da304a078c059182103b607580e901da0fb437240ed81d2120407540df8022037a074c0eb01e604c4031810b087a11f401e8b2881c73384610838119b9035609589c880db01b458440d381aa000c06980e180120eea069c0e10166034c177800081a70eac07082fb01aa00dc26880e3009e062419883390092288406940e181aa038c027833505de038430140e3883e035400487e505de038c1dd80de81c7035420f803709a20e6c19c8009014205ec46d8395017e074438340ad959602b456b40df8082039a06ac2ad01a302840034037814e028401b40c98022010419f405181c60142023c2dd008d030e166804681630b4402340ad85a6011a055c2d7008d00f601e8046814f10ac02340a18862011a03cc2cb008d01c61b3804680c30b24023405f86c2011a02cc2bb008d01561bc80c880a70e64029404586fe014a020c3a700a500e62818052806f00dc08440158082037c0028023062e240403e80390a1200545cc80c10eae042416f8dcf0bfa34bc6df81028083037c00a80070182040c02384310077399c011403980120142013cc5518d62f1c6018c2718e20c2402f834f0081008661d84ed188900761ad875111f622040228a2d1b55005e0b680468013005c1328008802f11a413183f5002a0eda004c0090042133c170820f0042133c0278017001200ec17040098042133c00483b7147d005e0ea8020801300840b080090482005a004c1bd00420ea42808189099e0024013800313ba00e40cb804d05e6007403c80548073133c2808039062e012e08680aa8073083c1b88d16804f00842678e868043002401081af035a34d440283f301e201c467e4021804204a41088009023a0032010c0090212008c07f83c5004e018405880d50072041c26581c908a60034108802101e21eb4056813708ae11242fe859306220372010c03900120424030802108fa03a4098843d0185009e004810900460f14013802108fa001c02c80ed1466029a013c0f1012e002408483c508a6009c0258a1f01a2028422b8136804f002408484cb0a7209e42c48583000e15142c780271a86107c1218a35080d029e51e84430095026605f887d03bd002620081a308ca11cc21c82650802097410881ad035210d408a84d50a0204bc0cb822d0c2600240538098825f04c453d411588021194712811504ca0bcc12e81ad035208441268022822b068c200409981320452007c8c1001e04a607980eb808e042c1bb835f01d6022401e8aec81e7346c0948265076a03cc11f81e31ce504a60e0823f1a36208c4888053077a39cc6bd8d8505e60002003c0071335047600381aa80c3001c030400f800e003a08ac007030d042e003870c80b3001c02c4109800e2682031c00700c5041e003880a8207001c3fc40ff800e245a079c0071a1503b600389ac81d7001c35640e9800e2002072c0071331038e003864a81bf001c31940dd800e1faa06dc0070f7d035600387ae8163001c3d140ad800e1f7a050c0071061025e00387848127001c3a94077800e240a039c0071195015e003897a80a3001c4d4404b800e2082021c007101d00e6003872c8067108c0234023800e2692008c31700a5001e09e8033000e004401180b10071008e071813d0022008c03e811c8073038c09e80070022072c11d8dc904a625d44d98daf0416125c04988ae800f03fc00880390096136c0038043036204e2003c00701ca011c02880570c2e35746fd801e80af041c0c9874308a62262028c00701ca185c6ae802300fa076c08c87b68097012c00380e50c2e171c00a804700a60d9450a808501fd012e00880af003d00e6079800701ca185c2558039032213cc00a88c88073004400380e50c2e) (ReplayFast.packedGroup 6 0x34c00b80a1025d000e01481070016077c05f81c50006042c003807d06720ccc05a85830ba2003c01481070016042c19b82bc801f005c015810702160d5c009804701521314078807a8017001c02183ab006a002c19f85d700fa348c0ef8003016a162c2a4800f006d002e24f80430756001c091810d03be000c00580378dea00ec0744035800e00d418d8054806b010c1d58064800f01040088007008600fc01a80cb008900d60208011008616ca003c011007200a40018051077602cc5128035019e001c074803d1b29001e050803701da001c4ca4035816602ec0ef8247013201f401a405183ce0eec06f403f8082004402185d7007e0322023c007132a04bc09a80a11cc900d606f82ef006900fe08980b2804b04945418249003a070c14481250292160c062872b061a163c077805b1a5600940a88e6508bd007600e8051009a010c060401d807e1164028804700a6007400a81310fee00f4590805e803b005428d805308b21fdc023803f00a2013420f84c307ee13e401e805f024a0174095801d01b6043c6c881cb14b604ec20181770ba6082c243809100c1017e01e81310fee010c3c5811f12e2017c592405d807a1fdc092820301fa01fc20d85550172017c3ba405388b21fdc02380e50d36005405b8712808f00fc22c87f700a20134021841f008e039400a871300a6146c12381df026a072c0348a770b7603e405d85310ab5014e09a8c3f162209bc055824f0b55011e01e8459008e01644b4404780a2010c1fb810108b2017c4b4403f80a2116422b8053007e011c03383ab00ba01a40ef405d80a2010c22b84590486014c01f804700ce0fdc06380150fee04c402e803d00e6228408f878a80e72c6c2018b2280cf013420f806680bb039402e871280cf00543fb80670e261bbc03785a91d05019e00a87f700ce22ec44c83c100de020c5d34067807a14143fb83f7011214c40a9812d058d017607b869a808f014400a84590fee010c20f84c300ba039407f803d078204940af8443080616242c1852f0a661d741f0830f053a376c08b804680bb1fdc1218ac10e15014601481070216005422c83f708ae1fdc05380f500a200f43898125058a1bec02c8c7f00ce1454739837080a3115c22c805d00520fdc05387f7002a0b145b0808700b2014402981a712e22d5c10182470eea39e44514067802a04c40a2812280bb03a40678059014e0fdc01e805f058a0172030c355019d001e090800680bb04fc0034057827a001a029c1f7000d01460fa8006809b04240034043891a001a01fc1f3000d00ae07a807902d500a60688006804300840448005002a001c0b980d100ce28840b98131140a2edc09784550d1d00860398043036e16a427d8453042a1a9408f800509e213cc06b85ab141a0612003c009015e001a009c0cf01fa1bd2003c021000e004c03083710662041c02e83d1066a012c014816f00562a52014c0290d4900ae003810700e9004e03082c506e2004c51283bb01660134178810480270eec00381070056081c0e5806106e2004c0208035011e014a009c02b00c20b141b88021000e017408382070396073c1e880550756013402582f3002600fc3f086f3040100fe1e88a208057001c03082c506e20c64008817b0f6228940ae804c8043005438383bb00c20dc44cb802112ca016405480df0526015a010c03d16a10036056802a800f027c05780610102005400381bb16c60ce419b85af028e0b1c01080bd001a00dc03d814b007e03ea003c015001202bc0408137152a001c08c813111221a940ef812901e614d45f180cd186d001e0038a7b08e22a22003c061152a1a9400a8009015e0d5c0a081ad034206bc69a8051077604e42e68125000d022e042879e81030dc403040738236020400f4061829e053401182c500c2038c24c811d05f20bbc1dd80e700e602a45a880b119c101ce0118111029a0b1403082f901c6126408e89d9067e01f417d829d020e00540398d35026201a40454073819e047453d81a7035a08bc05280730e6a09243bc414d804605340a7c4710221053607181071ba634d44ab4141963a051a030c061169602ac669406180c202c45a44043895e007a00cc0150262002403b8019008502a61d78002804f008c0634001800202a200ec0010039001e013800680f7000403d413f8282001a09ec15b000d04e6000873c826f00042d3411b8002046a09ac0011ba104ce0008834825f000446d412b800238da094c0010d7d00c60008030823b345c003411780021b3208ac7e5000d02360468006822313d4003410d80020902085c39b000d04262748006820f134c003410389a2001a07fc00111ed03ce000826681db000447640eb80021b52074c0010da5039600086d681c70b0c00340dd80021d3a06dc0010ea1024e1eb809281a3000410740cf80022382045c00709a2001c0008267083e13a4006808b103a1b6c74180be8043001c1ab8017083e13b401086bd018630e2001c00700062674050800700021c3c001899d019e0eac05f88f5007a080c3c3806903be399c4d340cf800e02fc001899d000a007c037825a818f0eac06740b7884a13e405b40c1829a001a05ec2c50025013e037825680572dfc5ba401398d631a40618b1e8003001c0ea8007002600043de862c8027000400982fb0055004e0038013041a))) (q (q (ReplayFast.packedGroup 4 0x2fc21283c100de2e9a006c23d00ad002e1d280fd012d001e000801e8007028402740018756003c00082e705f6006415e800300120eec00d80df000e0032000c0190016040c085833900220a7c19b82bd002e04bc0018001017e049c0098505001e08f40248b63001205a401883bb01be0ebc01b40118032002c081810b066e0042003c5ff001e0064512806d05ce001c06982fb00ee2e9462780d917e5002e1628033004e00240bd8019144a00ac01680d3189e01dc005809c80670b14013800902f60064015802d05de034c6278c490702305a016c027001205ec00a8019002601ec09780a900b200cc67a402b8012005401380190056005c03d8033025d009e07080348023000c2828122801f006424c810b065e004408a8009057a0054007802a803300640218026803300e4035803900120eec01d831b0b0a00fc001804307560054034802d003100ee01481bb009a000c0e58505008603541d5808d060a0f9c01183ce8073010c1d5833f06360324004800301361c8c0bd8069003100de63c8b27018631f201ac0030036037a001c0090005002e0218339000f034c0514003800e00a4083800b02f602fc00183ab09020af400780f5005604540258035185e313c0548d88806b058c097402b82f6005c00980a919ea33c40618b6a801f) (ReplayFast.packedGroup 3 0x1c00f8003017d0046085841f0021000e0018095004a022a008c001000a001c00f806f017e16dc12b400f8002007c000800500460d5c03180bf00de003c04280930285003e05f80850286000404481331781003600080bf003e03b403780a104bd001e000800d003e001c05f8015074a03ac038803d025e025a006c001001a002400a801f000e02fc0088714801b000400a801f017e02141d28007001a35742e381d7090e004c194400d803a130c31c851f048e003c0068028802701c401786f6801b090c00681de801f000400380bf002a007c00780dd0d2e0046038800b807a002a007c0010041001e00380bf010a)) (q (ReplayFast.packedGroup 1 0x161ab807100461c42001c001001a003c00f806f00060d5c0218001000a001c00f80bf0b6e022403d832d01262f02001c001001200140088001020e) (ReplayFast.packedGroup 0 0x150002000c00f80bf000e0034002800b0e0d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23369 : (runProg 6 (evenMask 217) (s23369,get4 s23369 0) p23369).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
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
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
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
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h14 h20 h28 h30 h48 h64 h76 h78 h84 h87 h90 h102 h104 h107 h117 h120 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u68 := (R (R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84) u100 100)
  have u80 := (R (R (R (R (R Z806 u72 72) u76 76) u78 78) u79 79) u112 112)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have good : Claims4 f s23369 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5406 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1388,Z6108,Z1388,Z1388⟩,⟨Z2629,Z7204,Z2629,Z2629⟩,Z3809⟩,⟨⟨(R u14 Z453 14),(R Z5517 u117 117),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1659,Z6472,Z1659,Z1659⟩,⟨(R u57 Z2944 57),Z7561,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4655 u48 48) u112 112)⟩,⟨⟨(R Z783 u48 48),(R Z5649 u117 117),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z6760 u68 68),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,(R u126 (R u121 Z3151 121) 126),(R (R (R Z4876 u48 48) u76 76) u112 112)⟩,⟨⟨Z1099,(R (R (R Z5819 u48 48) u112 112) u117 117),Z1099,Z1099⟩,⟨Z2310,(R Z6932 u80 80),Z2310,Z2310⟩,Z3550,(R (R Z5293 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5429,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1469 u30 30),Z6240,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2668,(R Z7355 u28 28),Z2668,Z2668⟩,Z3864⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),(R Z5554 u107 107),(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨Z1726,(R Z6554 u28 28),Z1726,Z1726⟩,⟨(R u121 Z2960 121),Z7605,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R (R Z4787 u76 76) u90 90) u100 100)⟩,⟨⟨(R u20 Z877 20),(R (R (R Z5687 u48 48) u100 100) u112 112),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z2131 u107 107),(R Z6797 u68 68),(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R Z3234 u64 64),(R (R Z5196 u90 90) u100 100)⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),(R (R Z5845 u48 48) u112 112),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R u62 Z2354 62),(R Z7000 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3596,(R (R Z5323 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5452 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z6316 u80 80),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2723,(R Z7461 u80 80),Z2723,Z2723⟩,(R (R Z4015 u76 76) u107 107)⟩,⟨⟨Z644,(R Z5577 u117 117),Z644,Z644⟩,⟨(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107),Z6644,(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107),(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107)⟩,⟨(R u57 Z3022 57),Z7714,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4813 u76 76)⟩,⟨⟨(R u87 Z954 87),(R Z5759 u107 107),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z2186,(R Z6832 u68 68),Z2186,Z2186⟩,Z3352,Z5221⟩,⟨⟨(R u120 Z1223 120),(R Z5964 u68 68),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u57 Z2509 57),(R Z7080 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3668,(R (R Z5353 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R (R Z5492 u48 48) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1592,(R Z6410 u28 28),Z1592,Z1592⟩,⟨(R (R Z2849 u23 23) u56 56),Z7515,(R (R Z2849 u23 23) u56 56),(R (R Z2849 u23 23) u56 56)⟩,Z4315⟩,⟨⟨(R (R u14 Z673 14) u30 30),(R (R (R Z5618 u48 48) u107 107) u112 112),(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,⟨Z1888,(R (R Z6733 u68 68) u80 80),Z1888,Z1888⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7751 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R (R Z4843 u76 76) u100 100)⟩,⟨⟨(R (R u20 Z996 20) u28 28),(R (R (R Z5789 u48 48) u107 107) u112 112),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z2251,(R Z6867 u68 68),Z2251,Z2251⟩,Z3456,(R Z5257 u100 100)⟩,⟨⟨Z1353,(R Z6016 u68 68),Z1353,Z1353⟩,⟨Z2584,Z7126,Z2584,Z2584⟩,Z3763,(R Z5381 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5411 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1392,Z6136,Z1392,Z1392⟩,⟨Z2637,(R Z7217 u28 28),Z2637,Z2637⟩,Z3830⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R Z5524 u100 100),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R u1 Z1674 1),(R Z6496 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2948 57),(R Z7578 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4707⟩,⟨⟨(R u65 Z843 65),(R (R Z5668 u100 100) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1995 7),(R Z6775 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u62 Z3191 62),(R (R (R Z4884 u48 48) u76 76) u112 112)⟩,⟨⟨Z1104,(R Z5824 u117 117),Z1104,Z1104⟩,⟨Z2320,(R Z6949 u28 28),Z2320,Z2320⟩,Z3568,Z5298⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5436 u48 48) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1475,(R Z6256 u28 28),Z1475,Z1475⟩,⟨(R u20 Z2675 20),(R Z7404 u80 80),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3874⟩,⟨⟨Z551,Z5560,Z551,Z551⟩,⟨(R u102 Z1744 102),Z6588,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u121 Z2964 121),Z7627,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4794 u76 76) u90 90)⟩,⟨⟨Z884,(R (R (R Z5692 u48 48) u100 100) u112 112),Z884,Z884⟩,⟨Z2159,(R Z6804 u68 68),Z2159,Z2159⟩,(R Z3261 u128 128),(R Z5203 u90 90)⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),(R (R Z5852 u48 48) u112 112),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z7043 u28 28),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3614,(R (R (R Z5333 u48 48) u90 90) u112 112)⟩⟩,⟨⟨⟨Z247,Z5471,Z247,Z247⟩,⟨Z1560,(R Z6340 u80 80),Z1560,Z1560⟩,⟨Z2741,(R Z7477 u80 80),Z2741,Z2741⟩,Z4199⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R Z5583 u117 117),(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨Z1820,Z6658,Z1820,Z1820⟩,⟨(R u57 Z3032 57),(R Z7734 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4822 u76 76) u117 117)⟩,⟨⟨(R u20 Z971 20),(R (R Z5768 u48 48) u112 112),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2196,(R (R Z6840 u28 28) u68 68),Z2196,Z2196⟩,Z3385,(R Z5231 u117 117)⟩,⟨⟨(R u57 Z1248 57),(R Z5976 u68 68),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2541 121),Z7087,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3710,(R (R Z5357 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u1 Z405 1),Z5497,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1606,Z6424,Z1606,Z1606⟩,⟨(R u120 (R u87 Z2860 87) 120),(R Z7523 u28 28),(R u120 (R u87 Z2860 87) 120),(R u120 (R u87 Z2860 87) 120)⟩,Z4367⟩,⟨⟨(R u7 Z707 7),(R Z5628 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1897,(R (R Z6738 u28 28) u68 68),Z1897,Z1897⟩,⟨Z3106,(R Z7765 u28 28),Z3106,Z3106⟩,(R (R (R Z4861 u48 48) u76 76) u112 112)⟩,⟨⟨(R Z1046 u23 23),(R (R (R (R Z5798 u48 48) u107 107) u112 112) u117 117),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2258,(R Z6880 u68 68),Z2258,Z2258⟩,Z3509,(R Z5273 u117 117)⟩,⟨⟨(R Z1362 u28 28),(R Z6028 u68 68),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2590,Z7137,Z2590,Z2590⟩,Z3780,(R (R (R Z5386 u90 90) u107 107) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5419 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6184,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2649,(R Z7293 u80 80),Z2649,Z2649⟩,Z3841⟩,⟨⟨Z493,(R (R Z5528 u100 100) u117 117),Z493,Z493⟩,⟨(R u65 Z1695 65),Z6506,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2952 121),(R Z7588 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4774 u76 76)⟩,⟨⟨(R u65 Z853 65),(R (R Z5674 u100 100) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u57 Z2086 57),(R (R Z6784 u68 68) u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z3205 126),(R Z4889 u76 76)⟩,⟨⟨Z1114,Z5831,Z1114,Z1114⟩,⟨Z2334,Z6965,Z2334,Z2334⟩,Z3574,(R Z5308 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5441,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1490,Z6272,Z1490,Z1490⟩,⟨(R u20 Z2682 20),(R Z7410 u80 80),(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3878⟩,⟨⟨Z559,(R (R Z5566 u48 48) u112 112),Z559,Z559⟩,⟨(R u102 Z1757 102),Z6602,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7643 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4799 u76 76)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5698 u100 100) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2164,(R Z6810 u68 68),Z2164,Z2164⟩,Z3322,Z5208⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),(R Z5864 u117 117),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R Z2425 u48 48),Z7061,(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3620,(R Z5339 u90 90)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u23 23),(R Z5479 u107 107),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R Z1579 u23 23),Z6358,(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R u62 Z2777 62),Z7490,(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4255 u90 90)⟩,⟨⟨(R u14 Z656 14),(R Z5590 u100 100),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1827,Z6694,Z1827,Z1827⟩,⟨(R u121 Z3046 121),(R Z7740 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4829 u76 76) u107 107)⟩,⟨⟨(R u20 Z977 20),(R (R Z5773 u48 48) u112 112),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2210,(R (R Z6845 u28 28) u68 68),Z2210,Z2210⟩,Z3425,(R Z5243 u117 117)⟩,⟨⟨(R u121 Z1279 121),(R Z5986 u68 68),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2560,Z7096,Z2560,Z2560⟩,Z3716,(R (R Z5362 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z422 65),(R Z5505 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6444,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u120 (R u104 Z2923 104) 120),(R Z7528 u28 28),(R u120 (R u104 Z2923 104) 120),(R u120 (R u104 Z2923 104) 120)⟩,(R (R Z4443 u48 48) u112 112)⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5634 u48 48) u112 112) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z6746 u68 68),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R Z3119 u128 128),Z7815,(R Z3119 u128 128),(R Z3119 u128 128)⟩,(R Z4866 u76 76)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R (R Z5803 u107 107) u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),Z6894,(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112)⟩,Z3522,(R Z5279 u107 107)⟩,⟨⟨(R Z1366 u28 28),Z6056,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2608 u118 118),Z7168,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3786,(R (R Z5393 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5424 u48 48) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1447,Z6212,Z1447,Z1447⟩,⟨Z2663,(R Z7310 u28 28),Z2663,Z2663⟩,Z3860⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R Z5547 u117 117),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R u65 Z1703 65),Z6524,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2956 121),(R Z7593 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4779 u76 76)⟩,⟨⟨Z864,(R Z5682 u100 100),Z864,Z864⟩,⟨(R u121 Z2117 121),(R (R Z6791 u68 68) u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3230,(R (R Z4899 u76 76) u117 117)⟩,⟨⟨(R Z1126 u118 118),(R (R (R Z5839 u48 48) u112 112) u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2344,Z6978,Z2344,Z2344⟩,Z3591,(R (R Z5318 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R (R Z5447 u48 48) u100 100) u112 112),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1499,Z6292,Z1499,Z1499⟩,⟨(R u120 Z2697 120),(R (R Z7445 u28 28) u80 80),(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3882⟩,⟨⟨(R Z572 u28 28),(R (R Z5571 u48 48) u112 112),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1767,Z6624,Z1767,Z1767⟩,⟨Z3018,(R Z7693 u28 28),Z3018,Z3018⟩,(R Z4807 u76 76)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5704 u100 100) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2177,(R Z6817 u68 68),Z2177,Z2177⟩,Z3333,Z5216⟩,⟨⟨(R u20 Z1194 20),Z5930,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R Z7072 u28 28) u80 80),(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,Z3645,(R (R (R Z5345 u48 48) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5487,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u87 Z1584 87),Z6394,(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨Z2836,Z7499,Z2836,Z2836⟩,(R Z4283 u90 90)⟩,⟨⟨(R u14 Z663 14),(R Z5596 u100 100),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1834,(R Z6715 u68 68),Z1834,Z1834⟩,⟨(R u121 Z3059 121),(R Z7745 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4836 u76 76)⟩,⟨⟨(R u20 Z986 20),Z5782,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2244,(R Z6856 u68 68),Z2244,Z2244⟩,Z3443,(R (R (R Z5251 u48 48) u100 100) u112 112)⟩,⟨⟨(R Z1312 u28 28),(R Z6000 u68 68),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2576,Z7104,Z2576,Z2576⟩,Z3735,(R Z5376 u90 90)⟩⟩,⟨⟨⟨(R u65 Z430 65),Z5513,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6460,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u57 Z2940 57),Z7543,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4623 u48 48) u112 112)⟩,⟨⟨(R u7 Z723 7),Z5642,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z6750 u68 68),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,(R u62 (R u57 Z3125 57) 62),(R (R Z4871 u76 76) u107 107)⟩,⟨⟨Z1082,(R (R Z5813 u107 107) u117 117),Z1082,Z1082⟩,⟨Z2295,Z6920,Z2295,Z2295⟩,Z3530,(R Z5284 u107 107)⟩,⟨⟨Z1373,Z6086,Z1373,Z1373⟩,⟨Z2616,(R (R Z7192 u28 28) u80 80),Z2616,Z2616⟩,Z3801,(R (R (R Z5401 u48 48) u90 90) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z5407 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1389,(R Z6112 u80 80),Z1389,Z1389⟩,⟨Z2632,(R Z7205 u28 28),Z2632,Z2632⟩,Z3823⟩,⟨⟨Z456,Z5519,Z456,Z456⟩,⟨(R u1 Z1663 1),Z6484,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2945 57),Z7562,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4659 u48 48) u112 112) u117 117)⟩,⟨⟨(R u1 Z823 1),Z5652,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1990 7),(R Z6762 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z4879 u76 76) u117 117)⟩,⟨⟨(R Z1101 u30 30),(R (R Z5821 u48 48) u112 112),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2313,(R Z6939 u80 80),Z2313,Z2313⟩,Z3563,(R (R (R Z5294 u48 48) u112 112) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5431 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1470 u30 30),Z6244,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2669,Z7392,Z2669,Z2669⟩,Z3866⟩,⟨⟨Z547,(R (R Z5555 u107 107) u117 117),Z547,Z547⟩,⟨(R Z1734 u38 38),Z6572,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2961 121),Z7608,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4790 u76 76) u90 90) u107 107)⟩,⟨⟨(R u20 Z878 20),(R (R (R Z5688 u48 48) u100 100) u112 112),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z2136,(R Z6799 u68 68),Z2136,Z2136⟩,(R Z3258 u128 128),(R Z5198 u90 90)⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),(R (R Z5846 u48 48) u112 112),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z7025,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3610,(R Z5325 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5453 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1553,(R Z6324 u80 80),Z1553,Z1553⟩,⟨Z2732,(R Z7466 u80 80),Z2732,Z2732⟩,(R (R (R Z4023 u48 48) u76 76) u112 112)⟩,⟨⟨(R (R (R Z646 u69 69) u78 78) u79 79),Z5579,(R (R (R Z646 u69 69) u78 78) u79 79),(R (R (R Z646 u69 69) u78 78) u79 79)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z6646,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R u57 Z3029 57),Z7716,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4814 u76 76) u100 100)⟩,⟨⟨Z958,(R (R Z5761 u48 48) u112 112),Z958,Z958⟩,⟨Z2187,(R Z6835 u68 68),Z2187,Z2187⟩,Z3372,Z5225⟩,⟨⟨(R u57 Z1239 57),(R Z5968 u68 68),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2512 57),Z7082,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3670,(R (R (R Z5354 u90 90) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R (R Z5493 u48 48) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u87 Z1594 87),(R Z6412 u28 28),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R (R Z2850 u23 23) u56 56),Z7518,(R (R Z2850 u23 23) u56 56),(R (R Z2850 u23 23) u56 56)⟩,Z4331⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R Z5623 u107 107),(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨(R Z1893 u38 38),(R Z6734 u68 68),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7752 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R (R Z4847 u76 76) u100 100)⟩,⟨⟨Z1023,(R Z5795 u107 107),Z1023,Z1023⟩,⟨Z2252,(R Z6868 u68 68),Z2252,Z2252⟩,Z3458,Z5269⟩,⟨⟨Z1358,(R Z6020 u68 68),Z1358,Z1358⟩,⟨Z2585,(R Z7128 u28 28),Z2585,Z2585⟩,Z3775,(R (R (R (R Z5383 u48 48) u90 90) u107 107) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5413 u90 90) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1393,Z6168,Z1393,Z1393⟩,⟨Z2639,Z7223,Z2639,Z2639⟩,Z3833⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z5525 u48 48) u100 100) u112 112),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u65 Z1689 65),Z6500,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2949 121),Z7581,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4768 u76 76) u90 90)⟩,⟨⟨(R u65 Z845 65),(R Z5670 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1996 7),(R (R Z6779 u68 68) u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R (R (R Z4885 u48 48) u76 76) u112 112) u117 117)⟩,⟨⟨Z1107,Z5826,Z1107,Z1107⟩,⟨Z2321,Z6955,Z2321,Z2321⟩,Z3569,(R Z5299 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5437,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1476,Z6260,Z1476,Z1476⟩,⟨(R u20 Z2676 20),(R Z7405 u80 80),(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3875⟩,⟨⟨Z553,Z5561,Z553,Z553⟩,⟨Z1746,Z6592,Z1746,Z1746⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7628,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R (R Z4795 u76 76) u90 90) u117 117)⟩,⟨⟨Z897,(R Z5693 u100 100),Z897,Z897⟩,⟨Z2161,(R Z6806 u68 68),Z2161,Z2161⟩,Z3318,(R (R Z5204 u90 90) u117 117)⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),Z5855,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z7049,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,Z3615,(R Z5335 u90 90)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R (R Z5474 u48 48) u107 107) u112 112),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1566,(R Z6348 u80 80),Z1566,Z1566⟩,⟨Z2743,(R Z7483 u80 80),Z2743,Z2743⟩,(R (R Z4225 u48 48) u112 112)⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5586,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1821,Z6664,Z1821,Z1821⟩,⟨(R u57 Z3033 57),(R Z7735 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4825 u76 76)⟩,⟨⟨(R u20 Z973 20),(R (R Z5769 u48 48) u112 112),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2198,(R (R Z6841 u28 28) u68 68),Z2198,Z2198⟩,Z3386,Z5233⟩,⟨⟨(R u121 Z1274 121),(R Z5980 u68 68),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2542 121),Z7091,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3712,(R (R Z5358 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z415 65),Z5498,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1614,Z6428,Z1614,Z1614⟩,⟨(R u120 (R u104 Z2910 104) 120),(R Z7524 u28 28),(R u120 (R u104 Z2910 104) 120),(R u120 (R u104 Z2910 104) 120)⟩,Z4383⟩,⟨⟨(R u7 Z710 7),Z5631,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u102 Z1902 102),(R Z6741 u68 68),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z3107,Z7799,Z3107,Z3107⟩,(R Z4862 u76 76)⟩,⟨⟨(R Z1049 u23 23),(R (R (R Z5800 u48 48) u107 107) u112 112),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2262,(R Z6881 u68 68),Z2262,Z2262⟩,Z3512,Z5275⟩,⟨⟨(R Z1363 u28 28),Z6040,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2596,Z7148,Z2596,Z2596⟩,Z3782,(R (R Z5388 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5421,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6188,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2660,(R Z7300 u80 80),Z2660,Z2660⟩,Z3854⟩,⟨⟨Z503,(R Z5530 u100 100),Z503,Z503⟩,⟨(R u65 Z1698 65),Z6508,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2953 121),(R Z7589 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4775 u76 76) u107 107)⟩,⟨⟨(R u65 Z854 65),(R (R Z5679 u100 100) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u57 Z2089 57),(R (R Z6785 u68 68) u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3206 126),(R (R Z4890 u76 76) u117 117)⟩,⟨⟨Z1119,(R Z5833 u117 117),Z1119,Z1119⟩,⟨Z2336,Z6967,Z2336,Z2336⟩,Z3575,(R Z5313 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5444 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1495,Z6280,Z1495,Z1495⟩,⟨(R u20 Z2686 20),(R (R Z7413 u28 28) u80 80),(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3879⟩,⟨⟨Z561,(R (R Z5567 u48 48) u112 112),Z561,Z561⟩,⟨Z1758,Z6604,Z1758,Z1758⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7671,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4800 u76 76)⟩,⟨⟨(R Z913 u84 84),(R Z5700 u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2166,(R Z6811 u68 68),Z2166,Z2166⟩,Z3323,(R Z5210 u100 100)⟩,⟨⟨(R u87 Z1177 87),(R Z5871 u117 117),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2427,Z7064,Z2427,Z2427⟩,Z3632,(R (R Z5340 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z5480 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1580,(R Z6362 u28 28),Z1580,Z1580⟩,⟨(R u62 Z2781 62),(R Z7491 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4259 u90 90)⟩,⟨⟨(R u14 Z657 14),(R (R (R Z5591 u48 48) u100 100) u112 112),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1828,Z6704,Z1828,Z1828⟩,⟨(R u121 Z3048 121),(R Z7741 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R (R Z4831 u48 48) u76 76) u112 112)⟩,⟨⟨(R u20 Z980 20),(R Z5775 u117 117),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2212,(R (R Z6846 u28 28) u68 68),Z2212,Z2212⟩,Z3427,Z5245⟩,⟨⟨(R u121 Z1280 121),(R Z5988 u68 68),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2570,(R Z7097 u28 28),Z2570,Z2570⟩,Z3718,(R (R Z5373 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z424 65),Z5508,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1637,Z6448,Z1637,Z1637⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z7529 u28 28),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,Z4567⟩,⟨⟨(R u7 Z719 7),(R (R Z5636 u48 48) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z6747 u68 68),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R Z3120 u128 128),Z7828,(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4867 u76 76)⟩,⟨⟨Z1076,(R Z5806 u107 107),Z1076,Z1076⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z6897,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,Z3525,(R Z5280 u107 107)⟩,⟨⟨Z1368,Z6060,Z1368,Z1368⟩,⟨(R Z2611 u118 118),Z7170,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3787,(R (R (R Z5397 u48 48) u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5425,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1458,Z6220,Z1458,Z1458⟩,⟨Z2664,(R Z7322 u28 28),Z2664,Z2664⟩,Z3861⟩,⟨⟨(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),Z5550,(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107)⟩,⟨(R u65 Z1704 65),Z6526,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2957 121),(R Z7594 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4780 u76 76) u117 117)⟩,⟨⟨(R u20 Z866 20),(R (R Z5683 u100 100) u117 117),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R u121 Z2119 121),(R Z6793 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3231,(R (R Z4900 u76 76) u117 117)⟩,⟨⟨(R Z1127 u118 118),(R (R Z5841 u48 48) u112 112),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2345,(R Z6982 u28 28),Z2345,Z2345⟩,Z3593,(R (R (R Z5320 u48 48) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z5448 u100 100),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u126 Z1530 126),(R Z6300 u80 80),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u120 Z2703 120),(R (R Z7446 u28 28) u80 80),(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3883⟩,⟨⟨Z599,(R Z5573 u117 117),Z599,Z599⟩,⟨Z1773,Z6628,Z1773,Z1773⟩,⟨(R u57 Z3019 57),(R Z7696 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4808 u76 76)⟩,⟨⟨Z917,(R (R (R Z5754 u48 48) u107 107) u112 112),Z917,Z917⟩,⟨Z2180,(R (R Z6819 u28 28) u68 68),Z2180,Z2180⟩,Z3337,Z5217⟩,⟨⟨(R (R Z1206 u23 23) u56 56),Z5950,(R (R Z1206 u23 23) u56 56),(R (R Z1206 u23 23) u56 56)⟩,⟨(R (R (R (R Z2452 u79 79) u103 103) u107 107) u112 112),(R Z7075 u80 80),(R (R (R (R Z2452 u79 79) u103 103) u107 107) u112 112),(R (R (R (R Z2452 u79 79) u103 103) u107 107) u112 112)⟩,Z3656,(R Z5346 u90 90)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z5488 u48 48) u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1586,Z6400,Z1586,Z1586⟩,⟨Z2837,(R Z7502 u28 28),Z2837,Z2837⟩,(R (R (R Z4287 u48 48) u90 90) u112 112)⟩,⟨⟨(R u14 Z665 14),(R Z5597 u100 100),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1838,(R (R Z6716 u68 68) u80 80),Z1838,Z1838⟩,⟨Z3071,(R Z7746 u28 28),Z3071,Z3071⟩,(R Z4837 u76 76)⟩,⟨⟨(R u20 Z989 20),(R Z5784 u117 117),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2245,(R Z6859 u68 68),Z2245,Z2245⟩,Z3451,(R Z5253 u100 100)⟩,⟨⟨(R (R Z1314 u28 28) u30 30),(R Z6004 u68 68),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2579,Z7105,Z2579,Z2579⟩,Z3739,(R Z5377 u90 90)⟩⟩,⟨⟨⟨(R u65 Z431 65),(R (R Z5514 u48 48) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1656 u80 80) u128 128),Z6464,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u57 Z2941 57),Z7548,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4627⟩,⟨⟨(R u7 Z725 7),(R Z5643 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z6751 u68 68),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,(R u62 (R u57 Z3129 57) 62),(R (R (R Z4872 u76 76) u107 107) u117 117)⟩,⟨⟨Z1088,(R Z5816 u107 107),Z1088,Z1088⟩,⟨Z2299,Z6925,Z2299,Z2299⟩,Z3531,(R (R Z5285 u48 48) u112 112)⟩,⟨⟨Z1375,Z6092,Z1375,Z1375⟩,⟨Z2619,(R Z7198 u80 80),Z2619,Z2619⟩,Z3803,(R (R (R Z5402 u48 48) u90 90) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5408 u90 90) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1390,Z6115,Z1390,Z1390⟩,⟨Z2634,Z7211,Z2634,Z2634⟩,Z3824⟩,⟨⟨(R u14 Z459 14),Z5520,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u1 Z1666 1),Z6486,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2946 57),(R Z7568 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4667 u48 48) u112 112)⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5665 u48 48) u100 100) u112 112),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u7 Z1992 7),(R (R Z6764 u68 68) u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R u121 Z3157 121) 126),(R Z4882 u76 76)⟩,⟨⟨(R Z1102 u30 30),(R (R Z5822 u48 48) u112 112),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2316,(R Z6942 u80 80),Z2316,Z2316⟩,Z3564,(R (R Z5296 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5434 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1471 u30 30),Z6248,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u20 Z2670 20),(R Z7399 u80 80),(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3868⟩,⟨⟨Z548,(R Z5557 u107 107),Z548,Z548⟩,⟨(R Z1735 u38 38),Z6576,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2962 121),Z7614,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R (R Z4792 u48 48) u76 76) u90 90) u112 112)⟩,⟨⟨(R u20 Z879 20),(R (R (R (R Z5689 u48 48) u100 100) u112 112) u117 117),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z2151,(R Z6802 u68 68),Z2151,Z2151⟩,(R Z3259 u128 128),(R (R (R Z5201 u48 48) u90 90) u112 112)⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),(R (R (R Z5848 u48 48) u112 112) u117 117),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z7034,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3612,(R (R Z5328 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5466 u48 48) u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1554,(R Z6328 u80 80),Z1554,Z1554⟩,⟨Z2735,(R Z7470 u80 80),Z2735,Z2735⟩,(R Z4027 u76 76)⟩,⟨⟨(R (R (R Z647 u69 69) u78 78) u79 79),Z5580,(R (R (R Z647 u69 69) u78 78) u79 79),(R (R (R Z647 u69 69) u78 78) u79 79)⟩,⟨(R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107),Z6648,(R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107),(R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107)⟩,⟨(R u57 Z3030 57),Z7727,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4818 u76 76)⟩,⟨⟨(R u87 Z961 87),Z5762,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2188,(R Z6837 u68 68),Z2188,Z2188⟩,Z3382,(R (R Z5228 u48 48) u112 112)⟩,⟨⟨(R u57 Z1242 57),(R (R Z5972 u68 68) u80 80),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2518 57),Z7084,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3707,(R (R Z5355 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u1 Z402 1),Z5494,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u87 Z1597 87),Z6416,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R u120 Z2856 120),Z7520,(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R (R Z4343 u48 48) u112 112)⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R Z5624 u107 107),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨(R Z1894 u38 38),(R Z6735 u68 68),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7763 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R (R Z4848 u76 76) u100 100)⟩,⟨⟨Z1032,(R (R (R Z5796 u48 48) u107 107) u112 112),Z1032,Z1032⟩,⟨Z2256,(R Z6878 u68 68),Z2256,Z2256⟩,Z3469,(R (R Z5270 u48 48) u112 112)⟩,⟨⟨Z1359,(R Z6022 u68 68),Z1359,Z1359⟩,⟨Z2586,(R Z7133 u28 28),Z2586,Z2586⟩,Z3776,(R (R Z5384 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5414 u90 90) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1427,Z6172,Z1427,Z1427⟩,⟨Z2642,Z7244,Z2642,Z2642⟩,Z3835⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5526 u100 100),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u65 Z1692 65),Z6502,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2950 121),Z7584,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4769 u76 76)⟩,⟨⟨(R u65 Z847 65),(R Z5671 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1997 7),(R (R Z6780 u68 68) u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3198 126),(R (R (R Z4887 u48 48) u76 76) u112 112)⟩,⟨⟨Z1108,Z5827,Z1108,Z1108⟩,⟨Z2325,Z6957,Z2325,Z2325⟩,Z3570,Z5301⟩⟩,⟨⟨⟨(R Z87 u68 68),Z5438,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1479,Z6264,Z1479,Z1479⟩,⟨Z2680,(R Z7407 u80 80),Z2680,Z2680⟩,Z3876⟩,⟨⟨Z555,(R Z5562 u117 117),Z555,Z555⟩,⟨(R u102 Z1755 102),Z6596,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7633 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4797 u76 76) u90 90)⟩,⟨⟨Z909,(R Z5696 u100 100),Z909,Z909⟩,⟨Z2162,(R Z6807 u68 68),Z2162,Z2162⟩,Z3320,(R Z5206 u90 90)⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),(R Z5858 u117 117),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2401,Z7051,Z2401,Z2401⟩,Z3616,(R (R Z5336 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u102 Z292 102),(R Z5475 u107 107),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1569,Z6352,Z1569,Z1569⟩,⟨Z2744,(R Z7484 u80 80),Z2744,Z2744⟩,(R (R Z4227 u48 48) u112 112)⟩,⟨⟨(R u14 Z653 14),(R Z5588 u100 100),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1822,Z6672,Z1822,Z1822⟩,⟨(R u57 Z3034 57),(R Z7737 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4826 u76 76) u100 100)⟩,⟨⟨(R u20 Z974 20),(R (R (R Z5770 u48 48) u112 112) u117 117),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2204,(R (R Z6842 u28 28) u68 68),Z2204,Z2204⟩,Z3388,(R (R Z5240 u48 48) u112 112)⟩,⟨⟨(R u121 Z1276 121),(R Z5982 u68 68),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2547 121),Z7092,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3713,(R (R (R Z5359 u90 90) u100 100) u117 117)⟩⟩,⟨⟨⟨(R u65 Z418 65),Z5502,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6434,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u120 Z2911 120),(R Z7525 u28 28),(R u120 Z2911 120),(R u120 Z2911 120)⟩,Z4399⟩,⟨⟨(R u7 Z713 7),(R (R Z5632 u48 48) u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z6744 u68 68),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨Z3117,Z7801,Z3117,Z3117⟩,(R Z4863 u76 76)⟩,⟨⟨(R u87 Z1051 87),(R (R (R Z5801 u48 48) u107 107) u112 112),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R Z2264 u48 48),(R Z6883 u68 68),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3519,Z5276⟩,⟨⟨(R Z1364 u28 28),Z6048,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2602,Z7154,Z2602,Z2602⟩,Z3783,(R (R (R Z5390 u48 48) u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5422 u107 107),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6192,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2661,(R Z7303 u80 80),Z2661,Z2661⟩,Z3858⟩,⟨⟨Z514,(R Z5531 u100 100),Z514,Z514⟩,⟨(R u65 Z1700 65),Z6512,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2954 121),(R Z7590 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R (R Z4777 u48 48) u76 76) u112 112)⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5680 u48 48) u100 100) u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u57 Z2095 57),(R (R Z6786 u68 68) u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3209 126),(R Z4893 u76 76)⟩,⟨⟨(R Z1124 u118 118),(R Z5834 u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2339,(R Z6972 u28 28),Z2339,Z2339⟩,Z3579,(R (R Z5315 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5445 u100 100) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1496,Z6284,Z1496,Z1496⟩,⟨(R u120 Z2693 120),(R Z7419 u80 80),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3880⟩,⟨⟨Z564,(R (R (R Z5568 u48 48) u112 112) u117 117),Z564,Z564⟩,⟨(R Z1762 u100 100),Z6614,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7688 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4803 u76 76)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5701 u100 100),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2173,(R Z6814 u68 68),Z2173,Z2173⟩,Z3326,(R Z5213 u107 107)⟩,⟨⟨Z1182,Z5890,Z1182,Z1182⟩,⟨(R (R (R Z2448 u103 103) u107 107) u112 112),Z7066,(R (R (R Z2448 u103 103) u107 107) u112 112),(R (R (R Z2448 u103 103) u107 107) u112 112)⟩,Z3633,(R Z5342 u90 90)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z5481 u48 48) u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u87 Z1581 87),Z6370,(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨(R u62 Z2790 62),Z7494,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4263 u90 90)⟩,⟨⟨(R u14 Z659 14),(R Z5593 u100 100),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1832,Z6708,Z1832,Z1832⟩,⟨(R u121 Z3055 121),(R Z7742 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4832 u76 76)⟩,⟨⟨(R u20 Z982 20),Z5777,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2215,(R (R Z6847 u28 28) u68 68),Z2215,Z2215⟩,Z3433,(R Z5248 u100 100)⟩,⟨⟨(R (R Z1310 u28 28) u30 30),(R (R Z5992 u28 28) u68 68),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2572,Z7100,Z2572,Z2572⟩,Z3725,(R Z5374 u90 90)⟩⟩,⟨⟨⟨(R u65 Z427 65),(R Z5509 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1643,Z6452,Z1643,Z1643⟩,⟨(R u57 Z2938 57),(R Z7530 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4575 u117 117)⟩,⟨⟨(R u7 Z720 7),(R (R Z5637 u48 48) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u102 Z1957 102),(R Z6748 u68 68),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z3123 u128 128),Z7830,(R Z3123 u128 128),(R Z3123 u128 128)⟩,(R (R (R (R Z4869 u48 48) u76 76) u107 107) u112 112)⟩,⟨⟨Z1077,(R (R Z5807 u107 107) u117 117),Z1077,Z1077⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),Z6899,(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112)⟩,Z3527,(R (R Z5281 u107 107) u117 117)⟩,⟨⟨Z1369,Z6068,Z1369,Z1369⟩,⟨(R Z2612 u118 118),Z7184,(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3789,(R (R (R Z5398 u48 48) u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5426,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1461,Z6224,Z1461,Z1461⟩,⟨Z2665,Z7337,Z2665,Z2665⟩,Z3862⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z5552 u48 48) u107 107) u112 112),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨Z1712,Z6532,Z1712,Z1712⟩,⟨(R u121 Z2958 121),(R Z7595 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4784 u76 76) u90 90)⟩,⟨⟨Z873,(R Z5685 u100 100),Z873,Z873⟩,⟨(R u121 Z2126 121),(R Z6795 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3232 u64 64),(R Z5193 u90 90)⟩,⟨⟨(R Z1128 u118 118),(R (R Z5842 u48 48) u112 112),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2346,Z6988,Z2346,Z2346⟩,Z3594,(R Z5321 u90 90)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z5449 u100 100),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u126 Z1535 126),(R Z6304 u80 80),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2716 u84 84) u100 100),(R (R Z7449 u28 28) u80 80),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3884⟩,⟨⟨(R u14 Z609 14),Z5575,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1787,Z6632,Z1787,Z1787⟩,⟨(R u57 Z3020 57),Z7705,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4809 u76 76) u117 117)⟩,⟨⟨(R u20 Z926 20),(R Z5756 u107 107),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2183,(R Z6827 u68 68),Z2183,Z2183⟩,Z3339,(R Z5218 u117 117)⟩,⟨⟨(R u120 (R u87 Z1212 87) 120),(R Z5956 u68 68),(R u120 (R u87 Z1212 87) 120),(R u120 (R u87 Z1212 87) 120)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u107 107),(R Z7078 u80 80),(R (R (R Z2453 u79 79) u103 103) u107 107),(R (R (R Z2453 u79 79) u103 103) u107 107)⟩,Z3661,(R (R Z5348 u90 90) u117 117)⟩⟩,⟨⟨⟨Z387,(R (R Z5489 u48 48) u112 112),Z387,Z387⟩,⟨(R u87 Z1588 87),Z6404,(R u87 Z1588 87),(R u87 Z1588 87)⟩,⟨Z2839,Z7508,Z2839,Z2839⟩,(R Z4291 u90 90)⟩,⟨⟨(R u14 Z667 14),(R Z5608 u107 107),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R Z1843 u40 40),(R Z6731 u68 68),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z3079,(R Z7748 u28 28),Z3079,Z3079⟩,(R (R Z4839 u76 76) u100 100)⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R Z5785 u117 117),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z2246,(R Z6861 u68 68),Z2246,Z2246⟩,Z3452,(R (R Z5254 u100 100) u117 117)⟩,⟨⟨Z1341,(R Z6008 u68 68),Z1341,Z1341⟩,⟨Z2581,(R Z7118 u28 28),Z2581,Z2581⟩,Z3754,(R (R Z5378 u90 90) u117 117)⟩⟩,⟨⟨⟨Z440,Z5515,Z440,Z440⟩,⟨(R (R Z1657 u80 80) u128 128),Z6466,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u57 Z2942 57),Z7549,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4635 u117 117)⟩,⟨⟨(R u14 Z770 14),Z5646,(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z6753 u68 68),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4874 u76 76) u107 107)⟩,⟨⟨(R Z1097 u30 30),(R (R Z5817 u48 48) u112 112),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2306,Z6928,Z2306,Z2306⟩,Z3533,Z5287⟩,⟨⟨Z1381,Z6094,Z1381,Z1381⟩,⟨Z2620,(R Z7200 u80 80),Z2620,Z2620⟩,Z3805,(R Z5403 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5410 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1391,Z6120,Z1391,Z1391⟩,⟨Z2635,Z7216,Z2635,Z2635⟩,Z3825⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z5522 u100 100),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R u1 Z1672 1),Z6492,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2947 57),Z7576,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4671 u48 48) u112 112)⟩,⟨⟨(R u65 Z840 65),(R Z5666 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1993 7),(R (R Z6769 u28 28) u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 Z3181 62),(R (R (R Z4883 u48 48) u76 76) u112 112)⟩,⟨⟨Z1103,Z5823,Z1103,Z1103⟩,⟨Z2318,(R Z6944 u80 80),Z2318,Z2318⟩,Z3566,(R (R Z5297 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5435,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1472 u30 30),Z6252,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2674,(R (R Z7401 u28 28) u80 80),Z2674,Z2674⟩,Z3873⟩,⟨⟨Z550,(R Z5558 u107 107),Z550,Z550⟩,⟨(R u102 Z1743 102),Z6580,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u121 Z2963 121),Z7616,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4793 u76 76) u90 90)⟩,⟨⟨Z882,(R (R (R Z5691 u48 48) u100 100) u112 112),Z882,Z882⟩,⟨Z2157,(R Z6803 u68 68),Z2157,Z2157⟩,(R Z3260 u128 128),(R Z5202 u90 90)⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),(R (R (R Z5849 u48 48) u112 112) u117 117),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u126 Z2380 126),(R Z7038 u80 80),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3613,(R Z5330 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5467,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1557,(R Z6336 u80 80),Z1557,Z1557⟩,⟨Z2740,(R Z7472 u80 80),Z2740,Z2740⟩,(R (R Z4035 u76 76) u117 117)⟩,⟨⟨(R (R (R Z649 u69 69) u78 78) u79 79),(R Z5582 u117 117),(R (R (R Z649 u69 69) u78 78) u79 79),(R (R (R Z649 u69 69) u78 78) u79 79)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),Z6652,(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨(R u57 Z3031 57),(R Z7733 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R (R Z4819 u48 48) u76 76) u112 112)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5764 u117 117),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2194,(R (R Z6839 u28 28) u68 68),Z2194,Z2194⟩,Z3384,Z5229⟩,⟨⟨(R u57 Z1245 57),(R Z5974 u68 68),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2535 121),(R Z7085 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3708,(R (R (R (R Z5356 u48 48) u90 90) u100 100) u112 112)⟩⟩,⟨⟨⟨(R u1 Z404 1),(R Z5495 u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1602 u79 79),Z6420,(R Z1602 u79 79),(R Z1602 u79 79)⟩,⟨(R u120 (R u87 Z2858 87) 120),(R Z7522 u28 28),(R u120 (R u87 Z2858 87) 120),(R u120 (R u87 Z2858 87) 120)⟩,Z4347⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R Z5625 u48 48) u112 112),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R Z1895 u38 38),(R Z6737 u68 68),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z3105,(R Z7764 u28 28),Z3105,Z3105⟩,(R (R Z4859 u76 76) u107 107)⟩,⟨⟨(R Z1044 u23 23),(R (R (R Z5797 u48 48) u107 107) u112 112),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2257,(R Z6879 u68 68),Z2257,Z2257⟩,Z3501,Z5271⟩,⟨⟨Z1360,(R Z6024 u68 68),Z1360,Z1360⟩,⟨Z2589,(R Z7134 u28 28),Z2589,Z2589⟩,Z3778,(R (R Z5385 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5417 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z6176 u80 80),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2647,Z7288,Z2647,Z2647⟩,Z3837⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z5527 u100 100),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R u65 Z1694 65),Z6504,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2951 121),Z7586,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4771 u76 76)⟩,⟨⟨(R u65 Z851 65),(R (R (R (R Z5673 u48 48) u100 100) u107 107) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2083,(R (R (R Z6783 u28 28) u68 68) u80 80),Z2083,Z2083⟩,(R u126 Z3199 126),(R (R (R Z4888 u48 48) u76 76) u112 112)⟩,⟨⟨Z1113,(R Z5828 u117 117),Z1113,Z1113⟩,⟨Z2332,(R Z6961 u28 28),Z2332,Z2332⟩,Z3572,Z5302⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5439 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1481,Z6268,Z1481,Z1481⟩,⟨(R u20 Z2681 20),(R Z7409 u80 80),(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3877⟩,⟨⟨Z557,Z5565,Z557,Z557⟩,⟨(R u102 Z1756 102),Z6600,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7639,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4798 u76 76) u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5697 u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2163,(R (R Z6808 u28 28) u68 68),Z2163,Z2163⟩,Z3321,(R Z5207 u90 90)⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),(R Z5859 u117 117),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2413,Z7054,Z2413,Z2413⟩,Z3619,(R Z5338 u90 90)⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),(R Z5476 u107 107),(R (R (R Z294 u69 69) u72 72) u78 78),(R (R (R Z294 u69 69) u72 72) u78 78)⟩,⟨(R Z1574 u23 23),Z6356,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2745,(R Z7486 u80 80),Z2745,Z2745⟩,(R Z4239 u117 117)⟩,⟨⟨(R u14 Z654 14),(R (R Z5589 u100 100) u107 107),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1826,Z6690,Z1826,Z1826⟩,⟨(R u121 Z3045 121),(R Z7739 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4828 u76 76)⟩,⟨⟨(R u20 Z976 20),(R (R Z5772 u48 48) u112 112),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2207,(R (R Z6844 u28 28) u68 68),Z2207,Z2207⟩,Z3390,Z5241⟩,⟨⟨(R u121 Z1277 121),(R Z5984 u68 68),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2556 u117 117),Z7093,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3715,(R (R Z5361 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z421 65),(R Z5504 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6440,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z7527 u28 28),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,(R Z4407 u117 117)⟩,⟨⟨(R u7 Z714 7),(R (R Z5633 u48 48) u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z6745 u68 68),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R Z3118 u128 128),Z7813,(R Z3118 u128 128),(R Z3118 u128 128)⟩,(R (R Z4864 u76 76) u117 117)⟩,⟨⟨Z1054,(R Z5802 u107 107),Z1054,Z1054⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),Z6887,(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,Z3521,(R (R (R Z5278 u48 48) u107 107) u112 112)⟩,⟨⟨(R Z1365 u28 28),Z6052,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2607 u118 118),Z7167,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3784,(R Z5391 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5423,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6200,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2662,(R Z7305 u80 80),Z2662,Z2662⟩,Z3859⟩,⟨⟨Z515,(R (R Z5544 u48 48) u112 112),Z515,Z515⟩,⟨(R u65 Z1701 65),Z6518,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2955 121),(R Z7591 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4778 u76 76)⟩,⟨⟨Z859,(R Z5681 u100 100),Z859,Z859⟩,⟨(R u121 Z2115 121),(R (R Z6789 u68 68) u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R Z4894 u76 76) u117 117)⟩,⟨⟨(R Z1125 u118 118),(R (R Z5838 u48 48) u112 112),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2342,Z6976,Z2342,Z2342⟩,Z3589,(R Z5317 u90 90)⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z5446 u100 100),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1498,Z6288,Z1498,Z1498⟩,⟨Z2694,(R (R Z7444 u28 28) u80 80),Z2694,Z2694⟩,Z3881⟩,⟨⟨(R Z570 u28 28),(R (R Z5570 u48 48) u112 112),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1765,Z6622,Z1765,Z1765⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7691 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4804 u76 76) u107 107)⟩,⟨⟨(R Z915 u90 90),(R (R Z5703 u100 100) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2175,(R Z6816 u68 68),Z2175,Z2175⟩,Z3331,(R (R Z5215 u48 48) u112 112)⟩,⟨⟨(R u20 Z1193 20),Z5918,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R (R (R (R Z2449 u79 79) u103 103) u107 107) u112 112),(R Z7068 u80 80),(R (R (R (R Z2449 u79 79) u103 103) u107 107) u112 112),(R (R (R (R Z2449 u79 79) u103 103) u107 107) u112 112)⟩,Z3642,(R (R Z5343 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z5484 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1583,Z6374,Z1583,Z1583⟩,⟨Z2825,Z7497,Z2825,Z2825⟩,(R Z4275 u90 90)⟩,⟨⟨(R u14 Z661 14),(R (R Z5594 u100 100) u117 117),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1833,(R Z6713 u68 68),Z1833,Z1833⟩,⟨(R u121 Z3057 121),(R Z7744 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R (R Z4834 u76 76) u117 117)⟩,⟨⟨(R u20 Z983 20),Z5781,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2242,(R Z6854 u68 68),Z2242,Z2242⟩,Z3437,(R Z5250 u100 100)⟩,⟨⟨(R (R Z1311 u28 28) u30 30),(R Z5996 u68 68),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2573,Z7103,Z2573,Z2573⟩,Z3733,(R (R (R Z5375 u48 48) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z428 65),(R Z5512 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1654 u128 128),(R Z6456 u28 28),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u57 Z2939 57),Z7542,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z4595 u48 48) u107 107) u112 112)⟩,⟨⟨(R u7 Z722 7),(R Z5639 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u102 Z1959 102),(R (R Z6749 u68 68) u80 80),(R u102 Z1959 102),(R u102 Z1959 102)⟩,Z3124,(R (R Z4870 u76 76) u107 107)⟩,⟨⟨Z1079,(R (R Z5812 u107 107) u117 117),Z1079,Z1079⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z6918,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,Z3528,(R Z5283 u107 107)⟩,⟨⟨Z1372,Z6076,Z1372,Z1372⟩,⟨Z2613,(R Z7188 u80 80),Z2613,Z2613⟩,Z3792,(R (R (R (R Z5399 u48 48) u90 90) u112 112) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z5427 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1464,(R Z6236 u80 80),Z1464,Z1464⟩,⟨Z2666,(R Z7354 u28 28),Z2666,Z2666⟩,Z3863⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R Z5553 u107 107),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107)⟩,⟨Z1715,(R Z6536 u28 28),Z1715,Z1715⟩,⟨(R u121 Z2959 121),(R Z7596 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4786 u76 76) u90 90)⟩,⟨⟨(R u20 Z875 20),(R Z5686 u100 100),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u121 Z2128 121),(R (R Z6796 u28 28) u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3233 u64 64),(R Z5194 u90 90)⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),(R (R (R Z5843 u48 48) u112 112) u117 117),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2348,(R Z6992 u28 28),Z2348,Z2348⟩,Z3595,(R Z5322 u90 90)⟩⟩,⟨⟨⟨Z163,(R (R Z5450 u100 100) u117 117),Z163,Z163⟩,⟨(R u126 Z1541 126),(R Z6308 u80 80),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2722,(R Z7457 u80 80),Z2722,Z2722⟩,Z3886⟩,⟨⟨Z625,Z5576,Z625,Z625⟩,⟨Z1788,Z6638,Z1788,Z1788⟩,⟨(R u57 Z3021 57),Z7708,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4812 u76 76)⟩,⟨⟨(R Z943 u23 23),(R (R Z5757 u107 107) u117 117),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z2185,(R (R Z6829 u28 28) u68 68),Z2185,Z2185⟩,Z3341,Z5220⟩,⟨⟨(R u120 (R u87 Z1217 87) 120),(R Z5960 u68 68),(R u120 (R u87 Z1217 87) 120),(R u120 (R u87 Z1217 87) 120)⟩,⟨Z2507,(R Z7079 u80 80),Z2507,Z2507⟩,Z3663,(R Z5350 u90 90)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R (R (R Z5490 u48 48) u112 112) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u87 Z1590 87),Z6408,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R (R Z2848 u23 23) u56 56),(R Z7512 u28 28),(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩,(R Z4311 u90 90)⟩,⟨⟨(R u14 Z670 14),(R (R Z5610 u48 48) u112 112),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1871,(R Z6732 u68 68),Z1871,Z1871⟩,⟨(R Z3092 u64 64),(R Z7750 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R (R (R (R Z4842 u48 48) u76 76) u100 100) u112 112)⟩,⟨⟨(R (R u20 Z994 20) u28 28),Z5788,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z2250,(R Z6865 u68 68),Z2250,Z2250⟩,Z3454,(R Z5256 u100 100)⟩,⟨⟨Z1352,(R Z6014 u68 68),Z1352,Z1352⟩,⟨Z2582,Z7124,Z2582,Z2582⟩,Z3756,(R Z5380 u90 90)⟩⟩,⟨⟨⟨(R u14 Z452 14),Z5516,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R (R Z1658 u80 80) u128 128),Z6468,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u57 Z2943 57),Z7550,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4651 u48 48) u112 112)⟩,⟨⟨Z775,(R Z5648 u117 117),Z775,Z775⟩,⟨(R u102 Z1968 102),(R (R Z6754 u28 28) u68 68),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4875 u76 76) u107 107)⟩,⟨⟨(R Z1098 u30 30),(R (R Z5818 u48 48) u112 112),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2308,Z6930,Z2308,Z2308⟩,Z3534,(R (R Z5292 u48 48) u112 112)⟩,⟨⟨Z1384,Z6100,Z1384,Z1384⟩,⟨Z2623,Z7202,Z2623,Z2623⟩,Z3806,(R (R Z5404 u90 90) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23369 ok23369)
