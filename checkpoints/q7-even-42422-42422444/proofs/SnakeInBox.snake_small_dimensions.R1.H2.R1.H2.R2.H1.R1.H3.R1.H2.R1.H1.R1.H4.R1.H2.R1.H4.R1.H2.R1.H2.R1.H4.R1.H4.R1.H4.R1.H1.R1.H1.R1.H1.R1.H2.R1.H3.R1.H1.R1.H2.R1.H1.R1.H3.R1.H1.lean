import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s36236 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375461) (lf 8781560002974881234992) (lf 57349)) (node (lf 819750800901554310) (lf 1026930672914726936) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12175202411205714526218) (lf 8264979114614571089974) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1958095) (lf 7305793433487435923464) (lf 1958095) (lf 1958095))) (node (node (lf 79174032212100) (lf 327691) (lf 79174032212100) (lf 79174032212100)) (node (lf 12819226795) (lf 119859250413626) (lf 12819226795) (lf 12819226795)) (node (lf 1728707) (lf 9371954905720602493000) (lf 1728707) (lf 1728707)) (node (lf 2023607) (lf 7010438369321756573716) (lf 2023607) (lf 2023607))) (node (node (lf 14161207443) (lf 819749693805658123) (lf 14161207443) (lf 14161207443)) (node (lf 32439015923739) (lf 136347495333928) (lf 32439015923739) (lf 32439015923739)) (node (lf 999920078253801626) (lf 1103503965503078436) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195149) (lf 7453250300183650320406) (lf 3195149) (lf 3195149))) (node (node (lf 10805829783) (lf 1026932871938015243) (lf 10805829783) (lf 10805829783)) (node (lf 8338874188302428700867) (lf 9371864818334892130348) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731139018789) (lf 675614716265152520) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522871) (lf 891800694129475616) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335429) (lf 3359091) (lf 111063023091786) (lf 1335429)) (node (lf 10920940892388331913224) (lf 13690830888) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 59928820162629) (lf 1035930175722225722) (lf 59928820162629) (lf 59928820162629)) (node (lf 17181819056) (lf 6051198665889813790732) (lf 17181819056) (lf 17181819056))) (node (node (lf 1207006482449645572) (lf 13422362631) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 3959857203) (lf 116561655005256) (lf 3959857203) (lf 3959857203)) (node (lf 14832803989) (lf 9371954912317672259668) (lf 14832803989) (lf 14832803989)) (node (lf 2105565) (lf 7305631310497920057364) (lf 2105565) (lf 2105565))) (node (node (lf 116558232961156) (lf 119852807651339) (lf 116558232961156) (lf 116558232961156)) (node (lf 846779546229620890) (lf 954873077803057192) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1826911) (lf 134703463465030) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 82470352060438) (lf 3277079) (lf 3277079))) (node (node (lf 1297089473536073758) (lf 11543085080) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 125908377182403) (lf 918836583665713204) (lf 125908377182403) (lf 125908377182403)) (node (lf 56631493189671) (lf 7010483398720960593928) (lf 56631493189671) (lf 56631493189671)) (node (lf 3506497) (lf 7453376408669798318116) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630585349) (lf 3375485) (lf 891820485338775620) (lf 4630585349)) (node (lf 26941055131661) (lf 123156845821996) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 9371981919621785370682) (lf 7449747535) (lf 7449747535)) (node (lf 2007251) (lf 828747003226963980) (lf 2007251) (lf 2007251))) (node (node (lf 1302673) (lf 15033171979) (lf 1302673) (lf 1302673)) (node (lf 1499191) (lf 125358553464916) (lf 1499191) (lf 1499191)) (node (lf 14966907031) (lf 1103492968507588616) (lf 14966907031) (lf 14966907031)) (node (lf 140203773386943) (lf 7453277320681902964756) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 18143619768329) (lf 1035927979182309430) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911309487) (lf 1117018059967332392) (lf 105015911309487) (lf 105015911309487)) (node (lf 14967070927) (lf 5460866824533992112136) (lf 14967070927) (lf 14967070927)) (node (lf 3162407) (lf 909828290133966874) (lf 3162407) (lf 3162407))) (node (node (lf 11476967587) (lf 100059182333976) (lf 11476967587) (lf 11476967587)) (node (lf 43435608825923) (lf 954873077803057204) (lf 43435608825923) (lf 43435608825923)) (node (lf 66527500755045) (lf 7010510420318724866056) (lf 66527500755045) (lf 66527500755045)) (node (lf 3244363) (lf 101166210482214) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7231862348606289805445) (lf 196619) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 95119232770189) (lf 17046683700) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412361) (lf 7822338331533634011208) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023543) (lf 999900281742016524) (lf 2023543) (lf 2023543))) (node (node (lf 10805715081) (lf 100059182333963) (lf 10805715081) (lf 10805715081)) (node (lf 105015642742935) (lf 136354877866086) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909905947) (lf 738671711003901972) (lf 52232909905947) (lf 52232909905947)) (node (lf 3252619) (lf 81370840432660) (lf 3252619) (lf 3252619))) (node (node (lf 981871590588432522) (lf 1144016569262653498) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 175926222913568) (lf 8412535047308448284716) (lf 175926222913568) (lf 175926222913568)) (node (lf 1859683) (lf 828743704423596040) (lf 1859683) (lf 1859683)) (node (lf 3440941) (lf 7453250305681208459296) (lf 3440941) (lf 3440941))) (node (node (lf 125905692565667) (lf 125351036878872) (lf 125905692565667) (lf 125905692565667)) (node (lf 40136939708425) (lf 1035944469373550644) (lf 40136939708425) (lf 40136939708425)) (node (lf 15973761226) (lf 828759097586614280) (lf 15973761226) (lf 15973761226)) (node (lf 3359067) (lf 101166479114282) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548869) (lf 3506533) (lf 104465953325118) (lf 548869)) (node (lf 8486322024707295297670) (lf 1026932871938015256) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893214411) (lf 900819985864589366) (lf 13893214411) (lf 13893214411)) (node (lf 16040911023) (lf 8781532959386884407304) (lf 16040911023) (lf 16040911023))) (node (node (lf 109960827576454) (lf 11543863340) (lf 109960827576454) (lf 109960827576454)) (node (lf 16040583343) (lf 136351925076026) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 9371981927318366765128) (lf 1744981) (lf 1744981)) (node (lf 206716307161204) (lf 8191029990041315360788) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1220629) (lf 954857684640038923) (lf 1220629) (lf 1220629)) (node (lf 11585104749883086422042) (lf 1026920777309929512) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510321755) (lf 1103492970520854566) (lf 6510321755) (lf 6510321755)) (node (lf 3326221) (lf 101165136936982) (lf 3326221) (lf 3326221))) (node (node (lf 12819095707) (lf 1117012563684425818) (lf 12819095707) (lf 12819095707)) (node (lf 55531042021443) (lf 8412724198492798189612) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598678058756990325784612) (lf 6051225685288554807304) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3506491) (lf 8781559994178788212768) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597575) (lf 3506547) (lf 122058139566174) (lf 1597575)) (node (lf 1342104577746755594) (lf 15301640232) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 100344827939107644646129676) (lf 9371846811632964010042) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 974947) (lf 828743704692031500) (lf 974947) (lf 974947))) (node (node (lf 112709673787525) (lf 13690830855) (lf 112709673787525) (lf 112709673787525)) (node (lf 3959840803) (lf 126457259802696) (lf 3959840803) (lf 3959840803)) (node (lf 1728711) (lf 8486511200076538052698) (lf 1728711) (lf 1728711)) (node (lf 1810621) (lf 720657311219318804) (lf 1810621) (lf 1810621))) (node (node (lf 84022336846697872777953286) (lf 125353654517812) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1564735) (lf 1117002666804314152) (lf 1564735) (lf 1564735)) (node (lf 69825498701855) (lf 134705074077790) (lf 69825498701855) (lf 69825498701855)) (node (lf 3490073) (lf 7453205266386399789082) (lf 3490073) (lf 3490073))) (node (node (lf 15033704606) (lf 524312) (lf 15033704606) (lf 15033704606)) (node (lf 125908377215173) (lf 1035930175722176564) (lf 125908377215173) (lf 125908377215173)) (node (lf 108203214782563847118798886) (lf 720650712538939400) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178821) (lf 8191264186018032074788) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483200005) (lf 3473789) (lf 8191264204709729747014) (lf 2483200005)) (node (lf 59926403964941) (lf 139649520484396) (lf 59926403964941) (lf 59926403964941)) (node (lf 6375989319) (lf 1026930672914726976) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 6272631652368769122316) (lf 2023603) (lf 2023603))) (node (node (lf 1433739) (lf 15435874315) (lf 1433739) (lf 1433739)) (node (lf 11437512784544503578646) (lf 123159932829786) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1843413) (lf 1103463281961631756) (lf 1843413) (lf 1843413)) (node (lf 1153061708313116862) (lf 101165002719252) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 1269787) (lf 918836587625283642) (lf 1269787) (lf 1269787)) (node (lf 140200551866527) (lf 1144050653250650152) (lf 140200551866527) (lf 140200551866527)) (node (lf 17114587295) (lf 6124949611188743929864) (lf 17114587295) (lf 17114587295)) (node (lf 3309863) (lf 891797393983979546) (lf 3309863) (lf 3309863))) (node (node (lf 12013854883) (lf 112155286634520) (lf 12013854883) (lf 12013854883)) (node (lf 12027628456416746422278) (lf 1035937872303685684) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 66527500754985) (lf 747672310303211528) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490125) (lf 7453340380972290916390) (lf 3490125) (lf 3490125)))) (node (node (node (lf 581639) (lf 9328459800) (lf 581639) (lf 581639)) (node (lf 103915728511117) (lf 112162400469046) (lf 103915728511117) (lf 103915728511117)) (node (lf 1513262256791076940) (lf 9371864833728054919240) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 8523800679) (lf 7453367388276404027404) (lf 8523800679) (lf 8523800679))) (node (node (lf 1204243) (lf 109960223064104) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 94562295316520) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357895706) (lf 134702523744288) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3350935) (lf 7453178242589612261398) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 126453166161984) (lf 1302559) (lf 1302559)) (node (lf 5033746499) (lf 7527109346167288709164) (lf 5033746499) (lf 5033746499)) (node (lf 1876195) (lf 7453151213295266594824) (lf 1876195) (lf 1876195)) (node (lf 3244337) (lf 891813892027105312) (lf 3244337) (lf 3244337))) (node (node (lf 125355399856260) (lf 900819985864507416) (lf 125355399856260) (lf 125355399856260)) (node (lf 57729796874309) (lf 1026940568519524404) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693645) (lf 882806691161735176) (lf 7315693645) (lf 7315693645)) (node (lf 3162463) (lf 909820588586516522) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 548875) (lf 3457383) (lf 107764488208452) (lf 548875)) (node (lf 26940786663433) (lf 1117015860944044056) (lf 26940786663433) (lf 26940786663433)) (node (lf 14698537163) (lf 1144014369366474806) (lf 14698537163) (lf 14698537163)) (node (lf 16040911055) (lf 909801896888844296) (lf 16040911055) (lf 16040911055))) (node (node (lf 352267) (lf 1138740) (lf 352267) (lf 352267)) (node (lf 167129056116776) (lf 14227767360) (lf 167129056116776) (lf 167129056116776)) (node (lf 12544308438262509879364) (lf 8412697194487219961932) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1040507) (lf 7453178241490100633620) (lf 1040507) (lf 1040507))) (node (node (lf 46732801122309) (lf 1035922481624170540) (lf 46732801122309) (lf 46732801122309)) (node (lf 103916399583387) (lf 981886979388424232) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510321741) (lf 1103492970789290026) (lf 6510321741) (lf 6510321741)) (node (lf 3260687) (lf 7453376400973216923670) (lf 3260687) (lf 3260687))) (node (node (lf 14966841503) (lf 1035953267949748324) (lf 14966841503) (lf 14966841503)) (node (lf 55531042086981) (lf 100059853537332) (lf 55531042086981) (lf 55531042086981)) (node (lf 134155788370116) (lf 7231817306008113594376) (lf 134155788370116) (lf 134155788370116)) (node (lf 3244351) (lf 7453232293481722200100) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1335443) (lf 3408249) (lf 891817186803892286) (lf 1335443)) (node (lf 102815948431523) (lf 11543150636) (lf 102815948431523) (lf 102815948431523)) (node (lf 112713499443340) (lf 9150503897146556252218) (lf 112713499443340) (lf 112713499443340)) (node (lf 1007699) (lf 7453151215494289850380) (lf 1007699) (lf 1007699))) (node (node (lf 918813498284261508) (lf 14228185172) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550824099) (lf 119860458373196) (lf 12550824099) (lf 12550824099)) (node (lf 1826967) (lf 9150612004428334268512) (lf 1826967) (lf 1826967)) (node (lf 14093884496544902529118) (lf 7453223277486374420500) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10256632915856606773254) (lf 139646432870411) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 69823350956087) (lf 1117004865827602472) (lf 69823350956087) (lf 69823350956087)) (node (lf 12913288357382577569822) (lf 909831586588475454) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244315) (lf 6272640667264605274138) (lf 3244315) (lf 3244315))) (node (node (lf 1335331) (lf 14630469656) (lf 1335331) (lf 1335331)) (node (lf 125907840311429) (lf 112155286831156) (lf 125907840311429) (lf 125907840311429)) (node (lf 127008828350631) (lf 6272631650169745866760) (lf 127008828350631) (lf 127008828350631)) (node (lf 3211591) (lf 828755801064947750) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074084997) (lf 3383707) (lf 111057654382666) (lf 11074084997)) (node (lf 11068262641749675245580) (lf 13422362676) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14966972619) (lf 1008918473160097856) (lf 14966972619) (lf 14966972619)) (node (lf 1108019663920054450) (lf 828753600296828940) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1695879) (lf 16644137080) (lf 1695879) (lf 1695879)) (node (lf 105015777091751) (lf 139652607492186) (lf 105015777091751) (lf 105015777091751)) (node (lf 2040033) (lf 134702523580428) (lf 2040033) (lf 2040033)) (node (lf 17249067233) (lf 882786897804951572) (lf 17249067233) (lf 17249067233))) (node (node (lf 10404224882845061103626) (lf 981886982677020730) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1144019321196298414) (lf 918828887084269612) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 53332689952801) (lf 7010393326728413020168) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522857) (lf 909811794104107034) (lf 3522857) (lf 3522857))) (node (node (lf 8338730055520019054755) (lf 139646432772120) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007486189767) (lf 981896874993221684) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731139051561) (lf 6494019600652427411464) (lf 57731139051561) (lf 57731139051561)) (node (lf 3293521) (lf 891803991053746214) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1630343) (lf 109960223064088) (lf 1630343) (lf 1630343)) (node (lf 846773498580123788) (lf 125356540198966) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5704933443) (lf 9150539933640156676168) (lf 5704933443) (lf 5704933443)) (node (lf 16712130791) (lf 909804095912099852) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812127763) (lf 119852807553035) (lf 1812127763) (lf 1812127763)) (node (lf 1515702) (lf 1144008871808172072) (lf 1515702) (lf 1515702)) (node (lf 122610379350219) (lf 909815093914058784) (lf 122610379350219) (lf 122610379350219)) (node (lf 3383707) (lf 7305631311597431685142) (lf 3383707) (lf 3383707))) (node (node (lf 6375612447) (lf 981894678989979720) (lf 6375612447) (lf 6375612447)) (node (lf 13624713411) (lf 1026915279751872556) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 5682272789415183171592) (lf 15504007331) (lf 15504007331)) (node (lf 3391797) (lf 101165808025632) (lf 3391797) (lf 3391797))) (node (node (lf 56628540153895) (lf 918836583665713176) (lf 56628540153895) (lf 56628540153895)) (node (lf 12101532530700077006856) (lf 1035953265466703924) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1957999) (lf 999900281473581064) (lf 1957999) (lf 1957999)) (node (lf 3318163) (lf 909828291610361904) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 108863999836230) (lf 77978150488493595035746308)) (node (lf 57727649128485) (lf 12214255656) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535388921925) (lf 9371954895824997842998) (lf 44535388921925) (lf 44535388921925)) (node (lf 17248936113) (lf 74773770665992) (lf 17248936113) (lf 17248936113))) (node (node (lf 1400971) (lf 12483387450) (lf 1400971) (lf 1400971)) (node (lf 11879686289) (lf 15435874368) (lf 11879686289) (lf 11879686289)) (node (lf 12544308438262509764628) (lf 9371981929517390020684) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1007709) (lf 6272613642368306118676) (lf 1007709) (lf 1007709))) (node (node (lf 10000416900) (lf 9328656436) (lf 10000416900) (lf 10000416900)) (node (lf 102816351084699) (lf 125351036977192) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853197) (lf 1103492971191943216) (lf 14832853197) (lf 14832853197)) (node (lf 3227925) (lf 909809593470238742) (lf 3227925) (lf 3227925))) (node (node (lf 53330676293663) (lf 1117019160754192486) (lf 53330676293663) (lf 53330676293663)) (node (lf 112713432342723) (lf 1035927976698888244) (lf 112713432342723) (lf 112713432342723)) (node (lf 1892455) (lf 8191047997842755108872) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 909828290805055524) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3506553) (lf 8781560010671462629438) (lf 1089541)) (node (lf 12550758563) (lf 109962706092076) (lf 12550758563) (lf 12550758563)) (node (lf 1695823) (lf 9371927876426256826426) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 8781316788803793485836) (lf 679987) (lf 679987))) (node (node (lf 647199) (lf 14630469643) (lf 647199) (lf 647199)) (node (lf 1387172460461703204) (lf 136353133035596) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14967005383) (lf 134702523547656) (lf 14967005383) (lf 14967005383)) (node (lf 141304358953199) (lf 7453232284685629177876) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 12282224791) (lf 918834384642424843) (lf 12282224791) (lf 12282224791)) (node (lf 69823216705567) (lf 1144030862041055272) (lf 69823216705567) (lf 69823216705567)) (node (lf 17114603743) (lf 134703462809670) (lf 17114603743) (lf 17114603743)) (node (lf 3211553) (lf 828755800259641370) (lf 3211553) (lf 3211553))) (node (node (lf 2886000675) (lf 16643981336) (lf 2886000675) (lf 2886000675)) (node (lf 8412634141899923931268) (lf 125351036977204) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108016365720846534) (lf 7305649318299359805448) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3342663) (lf 855785095410728998) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221601413) (lf 3539327) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292645) (lf 15033172020) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 1008922871206674496) (lf 16040845519) (lf 16040845519)) (node (lf 958517) (lf 7453277316283856453644) (lf 958517) (lf 958517))) (node (node (lf 7600842271574581133446) (lf 17046790270) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 135802102669463) (lf 139653010145376) (lf 135802102669463) (lf 135802102669463)) (node (lf 16711852233) (lf 909804098797781004) (lf 16711852233) (lf 16711852233)) (node (lf 3162371) (lf 909808493958610964) (lf 3162371) (lf 3162371))) (node (node (lf 120407194820755) (lf 1026922976333217803) (lf 120407194820755) (lf 120407194820755)) (node (lf 9371806279240076607646) (lf 1116987273641361452) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15101321437) (lf 5682263782215928414216) (lf 15101321437) (lf 15101321437)) (node (lf 3260715) (lf 738678306798600224) (lf 3260715) (lf 3260715))) (node (node (lf 55528357437477) (lf 1144008871808172056) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486430125394151096454) (lf 1144026463994478644) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040878283) (lf 7305676339897124077576) (lf 16040878283) (lf 16040878283)) (node (lf 3424597) (lf 909818391173873702) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9740205143286557491204) (lf 126452897726488) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11879702695) (lf 12482773050) (lf 11879702695) (lf 11879702695)) (node (lf 14698586323) (lf 9371927884122838220872) (lf 14698586323) (lf 14698586323)) (node (lf 2089207) (lf 76972793921548) (lf 2089207) (lf 2089207))) (node (node (lf 12013707411) (lf 136348770959400) (lf 12013707411) (lf 12013707411)) (node (lf 16644513974) (lf 116553870114856) (lf 16644513974) (lf 16644513974)) (node (lf 122610245001371) (lf 1103490771363348516) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260681) (lf 7453223278585886048278) (lf 3260681) (lf 3260681))) (node (node (lf 4228112407) (lf 1117002668079775816) (lf 4228112407) (lf 4228112407)) (node (lf 14161600707) (lf 9371846803936382615596) (lf 14161600707) (lf 14161600707)) (node (lf 59930162520133) (lf 7010438362724686807048) (lf 59930162520133) (lf 59930162520133)) (node (lf 3522869) (lf 882793493264105504) (lf 3522869) (lf 3522869))) (node (node (lf 10847144912192706764806) (lf 918844280247222296) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 13490495625) (lf 1144050653250650164) (lf 13490495625) (lf 13490495625)) (node (lf 1648386740300070990) (lf 7453340364479616499720) (lf 1648386740300070990) (lf 1648386740300070990)) (node (lf 3440993) (lf 7453376415266868084784) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 90117) (lf 3391845) (lf 999895881279586352) (lf 90117)) (node (lf 1035923583015338118) (lf 1035937872303685656) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175256455500821782538) (lf 8486340043499488362550) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1958063) (lf 7453367386077380771848) (lf 1958063) (lf 1958063))) (node (node (lf 900799099506311300) (lf 1138728) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040452267) (lf 123157785346106) (lf 16040452267) (lf 16040452267)) (node (lf 1728659) (lf 8486529204579442917448) (lf 1728659) (lf 1728659)) (node (lf 2039929) (lf 7305586274501646270484) (lf 2039929) (lf 2039929))) (node (node (lf 12013756563) (lf 837764092583575563) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957909034) (lf 139646432870440) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 990912328639266970) (lf 134701181108260) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244301) (lf 7453277321781414592534) (lf 3244301) (lf 3244301))) (node (node (lf 12819112095) (lf 1026937269984591883) (lf 12819112095) (lf 12819112095)) (node (lf 1613893) (lf 9150539918246993887276) (lf 1613893) (lf 1613893)) (node (lf 59930162274341) (lf 8191029983444245594120) (lf 59930162274341) (lf 59930162274341)) (node (lf 3359035) (lf 909815091028377632) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597573) (lf 3391859) (lf 999910180299456586) (lf 1597573)) (node (lf 1400875) (lf 14227767336) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 1116994970222854202) (lf 44535388872717) (lf 44535388872717)) (node (lf 2097328) (lf 6124985642184786214924) (lf 2097328) (lf 2097328))) (node (node (lf 9887797121270128132100) (lf 13422878792) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3557187619) (lf 119860189937736) (lf 3557187619) (lf 3557187619)) (node (lf 14295802005) (lf 9150611997831264501844) (lf 14295802005) (lf 14295802005)) (node (lf 2105533) (lf 7453205263087864905748) (lf 2105533) (lf 2105533))) (node (node (lf 14228299908) (lf 119856096297012) (lf 14228299908) (lf 14228299908)) (node (lf 855786745484361882) (lf 1008916274136809512) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332690034767) (lf 111063023394890) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293463) (lf 999881587628425238) (lf 3293463) (lf 3293463))) (node (node (lf 10625756967207516225560) (lf 426008) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 117111747322053) (lf 981886979388424244) (lf 117111747322053) (lf 117111747322053)) (node (lf 61029808136231) (lf 7231844327605877866504) (lf 61029808136231) (lf 61029808136231)) (node (lf 3522881) (lf 891802891542118436) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409392645) (lf 3391869) (lf 909834883848290372) (lf 1409392645)) (node (lf 59926672416811) (lf 125355869110316) (lf 59926672416811) (lf 59926672416811)) (node (lf 5302214727) (lf 9372062984415078187066) (lf 5302214727) (lf 5302214727)) (node (lf 2007219) (lf 7453178237092054122508) (lf 2007219) (lf 2007219))) (node (node (lf 1433745) (lf 15033524320) (lf 1433745) (lf 1433745)) (node (lf 34638307581975) (lf 126458065109076) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577716375) (lf 909801899774525448) (lf 16577716375) (lf 16577716375)) (node (lf 1153061708850118878) (lf 792714905257377812) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 18143619751945) (lf 1116992772475125814) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015911309471) (lf 1144039658134208552) (lf 105015911309471) (lf 105015911309471)) (node (lf 17114587355) (lf 5534653800828964536328) (lf 17114587355) (lf 17114587355)) (node (lf 3211559) (lf 101165405372442) (lf 3211559) (lf 3211559))) (node (node (lf 12013838499) (lf 102258474024984) (lf 12013838499) (lf 12013838499)) (node (lf 56629748359235) (lf 981894675969933364) (lf 56629748359235) (lf 56629748359235)) (node (lf 57731273498697) (lf 7231871349203642138632) (lf 57731273498697) (lf 57731273498697)) (node (lf 3260747) (lf 999900283486847014) (lf 3260747) (lf 3260747)))) (node (node (node (lf 73735) (lf 1138712) (lf 73735) (lf 73735)) (node (lf 103915460059277) (lf 102266795671606) (lf 103915460059277) (lf 103915460059277)) (node (lf 53331750395977) (lf 8265060189303468556360) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523817079) (lf 101164465848332) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879456905) (lf 102258474024971) (lf 11879456905) (lf 11879456905)) (node (lf 135802505322647) (lf 139653412798566) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232909840411) (lf 134702523645972) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260675) (lf 5903651740395191353366) (lf 3260675) (lf 3260675))) (node (node (lf 981886983952621706) (lf 109960223064128) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1597507) (lf 9371765739143089799212) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 7010429355525432049672) (lf 6913040483) (lf 6913040483)) (node (lf 3522861) (lf 7453277327278972731424) (lf 3522861) (lf 3522861))) (node (node (lf 125905692565637) (lf 136347495333912) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729796874311) (lf 1117009263874179124) (lf 57729796874311) (lf 57729796874311)) (node (lf 15973761194) (lf 7010555456314998652936) (lf 15973761194) (lf 15973761194)) (node (lf 3391835) (lf 7453340383171314171946) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 286727) (lf 3539301) (lf 104465953521726) (lf 286727)) (node (lf 26940786663461) (lf 1117004865827602456) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410282221763) (lf 1008906378532094006) (lf 120410282221763) (lf 120410282221763)) (node (lf 17114718415) (lf 7453376393276635529224) (lf 17114718415) (lf 17114718415))) (node (node (lf 1138699) (lf 425991) (lf 1138699) (lf 1138699)) (node (lf 1450033) (lf 139650460008506) (lf 1450033) (lf 1450033)) (node (lf 51132995625029) (lf 9372062992111659581512) (lf 51132995625029) (lf 51132995625029)) (node (lf 206716307144808) (lf 675621314945531924) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 29138736029715) (lf 981879282806915083) (lf 29138736029715) (lf 29138736029715)) (node (lf 105016045559963) (lf 1035927976698888232) (lf 105016045559963) (lf 105016045559963)) (node (lf 6241869909) (lf 909818392448942118) (lf 6241869909) (lf 6241869909)) (node (lf 3162383) (lf 7453340372176197894166) (lf 3162383) (lf 3162383))) (node (node (lf 14966579355) (lf 1144034160575987723) (lf 14966579355) (lf 14966579355)) (node (lf 46734412161093) (lf 9150611975841031946284) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678076771388835266596) (lf 6125012661583527231496) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522875) (lf 87967910199328) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1204363) (lf 3539315) (lf 7453367415764194721854) (lf 1204363)) (node (lf 1342104577679573002) (lf 15435874344) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 121509793849541) (lf 7822338323837052616762) (lf 121509793849541) (lf 121509793849541)) (node (lf 974931) (lf 7010429357724455305228) (lf 974931) (lf 974931))) (node (node (lf 112711552868493) (lf 13690830859) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550856883) (lf 136352864600136) (lf 12550856883) (lf 12550856883)) (node (lf 1728663) (lf 9371954915616207143002) (lf 1728663) (lf 1728663)) (node (lf 140753864720572) (lf 6493992585651732906004) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 10256524826167014998022) (lf 126450682724359) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 35738356244535) (lf 1144024264971190312) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825364451407) (lf 16443179112) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522841) (lf 8191075029336124031002) (lf 3522841) (lf 3522841))) (node (node (lf 123156108132496) (lf 13422362648) (lf 123156108132496) (lf 123156108132496)) (node (lf 125907571875973) (lf 1116994970222805044) (lf 125907571875973) (lf 125907571875973)) (node (lf 108203214755541699262988326) (lf 8191075019440519381000) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3195205) (lf 909817291662245924) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630814725) (lf 3506557) (lf 909835983359918150) (lf 4630814725)) (node (lf 26941055082509) (lf 12214255668) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 1035937872303685696) (lf 7449731143) (lf 7449731143)) (node (lf 1859795) (lf 7010501415318493364236) (lf 1859795) (lf 1859795))) (node (node (lf 1695883) (lf 15436177510) (lf 1695883) (lf 1695883)) (node (lf 105015777091763) (lf 125358956118106) (lf 105015777091763) (lf 105015777091763)) (node (lf 1745097) (lf 1103466580496564236) (lf 1745097) (lf 1745097)) (node (lf 1148553160883421374) (lf 7453340371076686266388) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 32437673615379) (lf 918836583665713163) (lf 32437673615379) (lf 32437673615379)) (node (lf 140200551833775) (lf 819749693805723692) (lf 140200551833775) (lf 140200551833775)) (node (lf 9371954918371161129118) (lf 6272523563778688778248) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3326247) (lf 891797395594592282) (lf 3326247) (lf 3326247))) (node (node (lf 15235080355) (lf 125351036780568) (lf 15235080355) (lf 15235080355)) (node (lf 98531217785703672605851654) (lf 1117002666804314164) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273269289) (lf 8191102041038283653128) (lf 57731273269289) (lf 57731273269289)) (node (lf 3178833) (lf 855775195645329446) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1122439) (lf 94567328481304) (lf 1122439) (lf 1122439)) (node (lf 103915460010125) (lf 116560447045686) (lf 103915460010125) (lf 103915460010125)) (node (lf 1513262256791076936) (lf 8043735289215570313288) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8523800631) (lf 7453376395475658784780) (lf 8523800631) (lf 8523800631))) (node (node (lf 1543675923) (lf 112155286634507) (lf 1543675923) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 954857684640038952) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584816600607743361050) (lf 1103489671583268896) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3449251) (lf 8191048005539336503318) (lf 3449251) (lf 3449251))) (node (node (lf 2214846491) (lf 136348770959424) (lf 2214846491) (lf 2214846491)) (node (lf 5570617411) (lf 9150422824656682041388) (lf 5570617411) (lf 5570617411)) (node (lf 15369789635) (lf 666607517010395144) (lf 15369789635) (lf 15369789635)) (node (lf 3309873) (lf 909828290536620064) (lf 3309873) (lf 3309873))) (node (node (lf 1026915284114751620) (lf 1144014369366392856) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120437257) (lf 1144034160575987764) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693613) (lf 891813890416492552) (lf 7315693613) (lf 7315693613)) (node (lf 3211615) (lf 8191264189316566958122) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 286739) (lf 3309929) (lf 999906881764573252) (lf 286739)) (node (lf 57727649128487) (lf 1117018059967332376) (lf 57727649128487) (lf 57727649128487)) (node (lf 14698504387) (lf 8486403093894271664182) (lf 14698504387) (lf 14698504387)) (node (lf 16040911023) (lf 8191264170624869285896) (lf 16040911023) (lf 16040911023))) (node (node (lf 614411) (lf 12214919222) (lf 614411) (lf 614411)) (node (lf 167130062790700) (lf 14630469696) (lf 167130062790700) (lf 167130062790700)) (node (lf 12544308438262509879316) (lf 8412724216084984234060) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1007707) (lf 693635713455046676) (lf 1007707) (lf 1007707))) (node (node (lf 10182836929063844724740) (lf 100059182432267) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105015911276715) (lf 1144016568389681192) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241820749) (lf 909820591472197674) (lf 6241820749) (lf 6241820749)) (node (lf 3293455) (lf 891795194960723990) (lf 3293455) (lf 3293455))) (node (node (lf 8191210140627843104918) (lf 1117018061242564708) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55531042021381) (lf 954863182198259764) (lf 55531042021381) (lf 55531042021381)) (node (lf 134155788370084) (lf 7305604282303086018568) (lf 134155788370084) (lf 134155788370084)) (node (lf 3277119) (lf 7453250307880231714852) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597587) (lf 3424633) (lf 909831583702794302) (lf 1597587)) (node (lf 11611234467) (lf 100067101294636) (lf 11611234467) (lf 11611234467)) (node (lf 120960038027404) (lf 8265096210403906191418) (lf 120960038027404) (lf 120960038027404)) (node (lf 1007667) (lf 666609716033650700) (lf 1007667) (lf 1007667))) (node (node (lf 7527046280383705464964) (lf 14227767307) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550824083) (lf 123158993305676) (lf 12550824083) (lf 12550824083)) (node (lf 2023623) (lf 9150621013826612281444) (lf 2023623) (lf 2023623)) (node (lf 14093884496544902529086) (lf 738671709728833556) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 100615985488019) (lf 139647305891892) (lf 100615985488019) (lf 100615985488019)) (node (lf 69823350956063) (lf 1008922871206674472) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101321435) (lf 134703328395332) (lf 15101321435) (lf 15101321435)) (node (lf 3277083) (lf 828753601236353050) (lf 3277083) (lf 3277083))) (node (node (lf 2617548835) (lf 15033171992) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182341) (lf 116553870213172) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805726941351) (lf 6493992579054663139336) (lf 135805726941351) (lf 135805726941351)) (node (lf 3227975) (lf 7453250308979743342630) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221568645) (lf 3408255) (lf 999910174930747466) (lf 13221568645)) (node (lf 11068532859376786292748) (lf 13690830900) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 16040714443) (lf 1026932871938015296) (lf 16040714443) (lf 16040714443)) (node (lf 991349) (lf 7453232280287582666764) (lf 991349) (lf 991349))) (node (node (lf 1433759) (lf 17046683655) (lf 1433759) (lf 1433759)) (node (lf 105015777091735) (lf 125359358771296) (lf 105015777091735) (lf 105015777091735)) (node (lf 2040009) (lf 1103489670241091596) (lf 2040009) (lf 2040009)) (node (lf 2105593) (lf 7453376399873705295892) (lf 2105593) (lf 2105593))) (node (node (lf 10404368998033136959498) (lf 1008908577555300359) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1144019321196298398) (lf 954857684640104492) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1585320401457348688) (lf 7453115184498247565320) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162411) (lf 84669375315994) (lf 3162411) (lf 3162411))) (node (node (lf 1351717) (lf 94561490010136) (lf 1351717) (lf 1351717)) (node (lf 15503794375) (lf 1008918473160097844) (lf 15503794375) (lf 15503794375)) (node (lf 66527500509225) (lf 828755799051681800) (lf 66527500509225) (lf 66527500509225)) (node (lf 3342673) (lf 891803992664358950) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1122313) (lf 112159246352408) (lf 1122313) (lf 1122313)) (node (lf 846771849111306380) (lf 126456051843126) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6107586627) (lf 9371900862525073948744) (lf 6107586627) (lf 6107586627)) (node (lf 2040055) (lf 8191264172823892541452) (lf 2040055) (lf 2040055))) (node (node (lf 5570256915) (lf 119856096297000) (lf 5570256915) (lf 5570256915)) (node (lf 16644513974) (lf 100059182432296) (lf 16644513974) (lf 16644513974)) (node (lf 122610379350171) (lf 1103475378200330276) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178761) (lf 7453205264187376533526) (lf 3178761) (lf 3178761))) (node (node (lf 2080595991) (lf 1008916276754251848) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 1144008871808335916) (lf 14161584323) (lf 14161584323)) (node (lf 1859779) (lf 6124994647185017716744) (lf 1859779) (lf 1859779)) (node (lf 3424565) (lf 1071957877122252832) (lf 3424565) (lf 3424565))) (node (node (lf 10846928731713944436742) (lf 1144016568389681176) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 13490512069) (lf 1117018059967332404) (lf 13490512069) (lf 13490512069)) (node (lf 69826438291535) (lf 101164197412872) (lf 69826438291535) (lf 69826438291535)) (node (lf 3342687) (lf 101166881767472) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1106053) (lf 3309935) (lf 999907981276201030) (lf 1106053)) (node (lf 57727112224777) (lf 12482723880) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388921869) (lf 9371981917422762115126) (lf 44535388921869) (lf 44535388921869)) (node (lf 2097390) (lf 5534689831825006821388) (lf 2097390) (lf 2097390))) (node (node (lf 1663115) (lf 1105984) (lf 1663115) (lf 1663115)) (node (lf 97318457409680) (lf 16643981376) (lf 97318457409680) (lf 97318457409680)) (node (lf 14295916741) (lf 9372062994310682837068) (lf 14295916741) (lf 14295916741)) (node (lf 893021) (lf 828750302298767380) (lf 893021) (lf 893021))) (node (node (lf 116558232961156) (lf 109960223064116) (lf 116558232961156) (lf 116558232961156)) (node (lf 855787295844221098) (lf 126450682822696) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15101305045) (lf 909823890007081008) (lf 15101305045) (lf 15101305045)) (node (lf 3162391) (lf 8191264178321450680342) (lf 3162391) (lf 3162391))) (node (node (lf 53330676293657) (lf 1144040758518464614) (lf 53330676293657) (lf 53330676293657)) (node (lf 125907571876035) (lf 1116992771199516724) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029942616135) (lf 693629116385280008) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375425) (lf 101166076461092) (lf 3375425) (lf 3375425)))) (node (node (node (lf 872488965) (lf 3539321) (lf 104460584615998) (lf 872488965)) (node (lf 6862972516324592599178) (lf 112161729380396) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465227) (lf 8412724206189379584058) (lf 5436465227) (lf 5436465227)) (node (lf 111830139851395718072385586) (lf 7453160222693544607756) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1216014782356865030) (lf 14630871130) (lf 1216014782356865030) (lf 1216014782356865030)) (node (lf 1387172460461703188) (lf 139651667968076) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14967005335) (lf 1103489669972656136) (lf 14967005335) (lf 14967005335)) (node (lf 141304358887647) (lf 8191102047635353419796) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 819742003734659206) (lf 954863182198259723) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11732417495893935570974) (lf 1026943867054456872) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 15101321375) (lf 111058526797898) (lf 15101321375) (lf 15101321375)) (node (lf 3244321) (lf 7453250302382673575962) (lf 3244321) (lf 3244321))) (node (node (lf 3422871587) (lf 17046683672) (lf 3422871587) (lf 3422871587)) (node (lf 8412670170696942895236) (lf 136347495432244) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108016365720846502) (lf 7453223270889304653832) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3424585) (lf 882806693175001126) (lf 3424585) (lf 3424585)))) (node (node (node (lf 11074183301) (lf 9059893259) (lf 11074183301) (lf 11074183301)) (node (lf 103915728511147) (lf 15301640244) (lf 103915728511147) (lf 103915728511147)) (node (lf 1071978770998051014) (lf 1144037459110920256) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2040053) (lf 855785093665898508) (lf 2040053) (lf 2040053))) (node (node (lf 9731940489) (lf 94567328481320) (lf 9731940489) (lf 9731940489)) (node (lf 105015642841255) (lf 126459138850916) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711950537) (lf 134699570298892) (lf 16711950537) (lf 16711950537)) (node (lf 3187075) (lf 8191264177221939052564) (lf 3187075) (lf 3187075))) (node (node (lf 120409073901723) (lf 1026922978950807610) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356162593) (lf 1144008871808237612) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321377) (lf 5903624711100845686792) (lf 15101321377) (lf 15101321377)) (node (lf 3309867) (lf 828753601639006240) (lf 3309867) (lf 3309867))) (node (node (lf 55528894308389) (lf 109955995041816) (lf 55528894308389) (lf 55528894308389)) (node (lf 1646665) (lf 981901273039798324) (lf 1646665) (lf 1646665)) (node (lf 16040878251) (lf 7453250292487068925960) (lf 16040878251) (lf 16040878251)) (node (lf 3473749) (lf 91266445082662) (lf 3473749) (lf 3473749)))) (node (node (node (lf 9740205152082650513412) (lf 136348502523928) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12819243183) (lf 109963645616186) (lf 12819243183) (lf 12819243183)) (node (lf 14295916739) (lf 8412724213885960978504) (lf 14295916739) (lf 14295916739)) (node (lf 17114783927) (lf 5682272796012252938260) (lf 17114783927) (lf 17114783927))) (node (node (lf 14161191059) (lf 139646432772107) (lf 14161191059) (lf 14161191059)) (node (lf 2031801) (lf 123151745187880) (lf 2031801) (lf 2031801)) (node (lf 120410684874907) (lf 909817292534661156) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293449) (lf 828753600967917590) (lf 3293449) (lf 3293449))) (node (node (lf 6375596055) (lf 1144024265575612488) (lf 6375596055) (lf 6375596055)) (node (lf 15235342531) (lf 7822338316140471222316) (lf 15235342531) (lf 15235342531)) (node (lf 59930162520101) (lf 7231799291609604079624) (lf 59930162520101) (lf 59930162520101)) (node (lf 3359031) (lf 882793494874718240) (lf 3359031) (lf 3359031))) (node (node (lf 10847144912192639614982) (lf 954873077803057176) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 110514207752328) (lf 7379535399074901999670) (lf 110514207752328) (lf 110514207752328)) (node (lf 1648386740300070990) (lf 855758701360300040) (lf 1648386740300070990) (lf 1648386740300070990)) (node (lf 3490145) (lf 909823887121399856) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 155653) (lf 3424613) (lf 891817192172601406) (lf 155653)) (node (lf 1035927981061849222) (lf 1117002666804314136) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12175256455500754599946) (lf 9150422830154240180278) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17114718439) (lf 882780299124572168) (lf 17114718439) (lf 17114718439))) (node (node (lf 900799099506311300) (lf 11543085063) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12819226791) (lf 125356808634426) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 9150611991234194735176) (lf 14698569923) (lf 14698569923)) (node (lf 1693419988264583272) (lf 7453160227091591118868) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14161240211) (lf 900814492802809900) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957909018) (lf 837769590141796392) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 999919527894007962) (lf 134702523793446) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260685) (lf 855785094336987158) (lf 3260685) (lf 3260685))) (node (node (lf 14966595743) (lf 1144030862041055243) (lf 14966595743) (lf 14966595743)) (node (lf 46734143692867) (lf 9371900847131911159852) (lf 46734143692867) (lf 46734143692867)) (node (lf 107598678076773038304280644) (lf 675614717875765256) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3391803) (lf 8191264183819008819232) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1138823) (lf 3424627) (lf 111063023288394) (lf 1138823)) (node (lf 10994520700901422022666) (lf 14630469672) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 59928551661581) (lf 8412616119798322495546) (lf 59928551661581) (lf 59928551661581)) (node (lf 974965) (lf 6272559594774731063308) (lf 974965) (lf 974965))) (node (node (lf 1207006484530044938) (lf 13422362635) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 3557187603) (lf 123158724870216) (lf 3557187603) (lf 3557187603)) (node (lf 9003002017000365523092) (lf 9371972926716181774420) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007261) (lf 720657309608706068) (lf 2007261) (lf 2007261))) (node (node (lf 1237015) (lf 123154631229492) (lf 1237015) (lf 1237015)) (node (lf 12685107373) (lf 1026930672914726952) (lf 12685107373) (lf 12685107373)) (node (lf 69825498701915) (lf 111063023444042) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326231) (lf 6272613645666841002010) (lf 3326231) (lf 3326231))) (node (node (lf 10805821584) (lf 12214255640) (lf 10805821584) (lf 10805821584)) (node (lf 125907840344261) (lf 1008908577555300404) (lf 125907840344261) (lf 125907840344261)) (node (lf 65427854647335) (lf 7305631303900850290696) (lf 65427854647335) (lf 65427854647335)) (node (lf 3547567) (lf 891802893152731172) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 3416479) (lf 107759119499332) (lf 2483134469)) (node (lf 24741897609229) (lf 126455380754476) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989323) (lf 918844280247222336) (lf 6375989323) (lf 6375989323)) (node (lf 2023651) (lf 828750301761896460) (lf 2023651) (lf 2023651))) (node (node (lf 1695889) (lf 15301640203) (lf 1695889) (lf 1695889)) (node (lf 65425170161687) (lf 136353669906516) (lf 65425170161687) (lf 65425170161687)) (node (lf 16577519767) (lf 134699301863432) (lf 16577519767) (lf 16577519767)) (node (lf 1153061708850118846) (lf 855785094202769428) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1261025489527685128) (lf 102263910039610) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 140200551866551) (lf 1117019159478976552) (lf 140200551866551) (lf 140200551866551)) (node (lf 14967070879) (lf 5682227753418909384712) (lf 14967070879) (lf 14967070879)) (node (lf 3227943) (lf 7453340374375221149722) (lf 3227943) (lf 3227943))) (node (node (lf 15235063971) (lf 4295295000) (lf 15235063971) (lf 15235063971)) (node (lf 56630151028807) (lf 1008916274136809524) (lf 56630151028807) (lf 56630151028807)) (node (lf 57731273498665) (lf 7305658325498614562824) (lf 57731273498665) (lf 57731273498665)) (node (lf 3342667) (lf 101166210678822) (lf 3342667) (lf 3342667)))) (node (node (node (lf 188423) (lf 9060024344) (lf 188423) (lf 188423)) (node (lf 103915728511141) (lf 12214337590) (lf 103915728511141) (lf 103915728511141)) (node (lf 12396644407632502292552) (lf 8412634141893413404744) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 8121147495) (lf 1071957875780075532) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879587985) (lf 102263909990440) (lf 11879587985) (lf 11879587985)) (node (lf 7010591510958326464662) (lf 139654620758136) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357961290) (lf 134702523662358) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293443) (lf 6272586621870053474326) (lf 3293443) (lf 3293443))) (node (node (lf 981886983751221386) (lf 125353654517824) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4765294659) (lf 837764092986343468) (lf 4765294659) (lf 4765294659)) (node (lf 6913024067) (lf 7231790284410349322248) (lf 6913024067) (lf 6913024067)) (node (lf 3178801) (lf 855785095008075808) (lf 3178801) (lf 3178801))) (node (node (lf 94569074278532) (lf 837769590141796376) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535120453641) (lf 1144030862041055284) (lf 44535120453641) (lf 44535120453641)) (node (lf 15973564586) (lf 7453277314084833198088) (lf 15973564586) (lf 15973564586)) (node (lf 3440987) (lf 7453367404769078444074) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 155659) (lf 3359079) (lf 891820490707484740) (lf 155659)) (node (lf 22542605918217) (lf 1144026463994478616) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758980291) (lf 1035927976698970166) (lf 13758980291) (lf 13758980291)) (node (lf 17114718383) (lf 891787498379329544) (lf 17114718383) (lf 17114718383))) (node (node (lf 106507) (lf 1105972) (lf 106507) (lf 106507)) (node (lf 35737416605737) (lf 13422362688) (lf 35737416605737) (lf 35737416605737)) (node (lf 51132995624981) (lf 8412670172889455689804) (lf 51132995624981) (lf 51132995624981)) (node (lf 17249018041) (lf 5903651739295679725588) (lf 17249018041) (lf 17249018041))) (node (node (lf 46732801122323) (lf 1026915279751708683) (lf 46732801122323) (lf 46732801122323)) (node (lf 103916399648939) (lf 1144014369366392872) (lf 103916399648939) (lf 103916399648939)) (node (lf 6241869901) (lf 134701315129382) (lf 6241869901) (lf 6241869901)) (node (lf 3211535) (lf 8191210135125922136086) (lf 3211535) (lf 3211535))) (node (node (lf 12819095703) (lf 1035951068658057312) (lf 12819095703) (lf 12819095703)) (node (lf 55530505183301) (lf 9371972904725949218860) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678076773038304034852) (lf 6272586614173472079880) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3162431) (lf 999887085186564128) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1335435) (lf 3252619) (lf 7453376422963449479230) (lf 1335435)) (node (lf 102816082665643) (lf 16643981352) (lf 102816082665643) (lf 102816082665643)) (node (lf 112713566560397) (lf 8043699252721969889338) (lf 112713566560397) (lf 112713566560397)) (node (lf 974899) (lf 7231790286609372577804) (lf 974899) (lf 974899))) (node (node (lf 112711552835717) (lf 13691347020) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282388643) (lf 139651399532616) (lf 12282388643) (lf 12282388643)) (node (lf 1827015) (lf 9371981937213971415130) (lf 1827015) (lf 1827015)) (node (lf 2089087) (lf 828752501322055700) (lf 2089087) (lf 2089087))) (node (node (lf 10256632912558071889926) (lf 126453166161972) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 35738356244511) (lf 954875276826345512) (lf 35738356244511) (lf 35738356244511)) (node (lf 12913153249393756454942) (lf 12349038696) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162395) (lf 720660609754202138) (lf 3162395) (lf 3162395))) (node (node (lf 123156108132496) (lf 13690830872) (lf 123156108132496) (lf 123156108132496)) (node (lf 125908377247941) (lf 1144016568389681204) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407143526599) (lf 720650714149552136) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342661) (lf 8781559996377811468324) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9463472261) (lf 3539325) (lf 108858631127110) (lf 9463472261)) (node (lf 59926672416805) (lf 12482723892) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449862223) (lf 1117002666804314176) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 7453223273088327909388) (lf 1859763) (lf 1859763))) (node (node (lf 1302663) (lf 16644104312) (lf 1302663) (lf 1302663)) (node (lf 101717107957927) (lf 126458467762266) (lf 101717107957927) (lf 101717107957927)) (node (lf 2040021) (lf 1103472078054785036) (lf 2040021) (lf 2040021)) (node (lf 17249067257) (lf 855765300040679444) (lf 17249067257) (lf 17249067257))) (node (node (lf 50031738740763) (lf 954865381221548043) (lf 50031738740763) (lf 50031738740763)) (node (lf 140200551833759) (lf 94562295382060) (lf 140200551833759) (lf 140200551833759)) (node (lf 1843297) (lf 6493884492663606050824) (lf 1843297) (lf 1843297)) (node (lf 3408169) (lf 909811792493494298) (lf 3408169) (lf 3408169))) (node (node (lf 12013887651) (lf 126450682626072) (lf 12013887651) (lf 12013887651)) (node (lf 12027736546106405347334) (lf 1144024264971190324) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 66527500738633) (lf 747672311913824264) (lf 66527500738633) (lf 66527500738633)) (node (lf 3211601) (lf 7453367402570055188518) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1237127) (lf 102263909990424) (lf 1237127) (lf 1237127)) (node (lf 846773498580123812) (lf 119858981978166) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1728595) (lf 8265096218100487585864) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 891789697402585100) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812111379) (lf 116553870016523) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651826838) (lf 1008900880973791272) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825607806998102042) (lf 909815093511405600) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3514795) (lf 6125039690877872898070) (lf 3514795) (lf 3514795))) (node (node (lf 2214846487) (lf 918844284475113544) (lf 2214846487) (lf 2214846487)) (node (lf 97322144410151951708749891) (lf 9371783753541599313964) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15369789603) (lf 8191020976244990836744) (lf 15369789603) (lf 15369789603)) (node (lf 3326257) (lf 101165807829024) (lf 3326257) (lf 3326257))) (node (node (lf 125355869642884) (lf 102258876825624) (lf 125355869642884) (lf 125355869642884)) (node (lf 57729259970569) (lf 1026943867054456884) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315497005) (lf 909828288926007304) (lf 7315497005) (lf 7315497005)) (node (lf 3244383) (lf 909820590197129258) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 548883) (lf 3342697) (lf 107764488405060) (lf 548883)) (node (lf 57727112241161) (lf 11543085096) (lf 57727112241161) (lf 57727112241161)) (node (lf 8043708269824413548682) (lf 9150485880549023481910) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17114718415) (lf 909801898499457032) (lf 17114718415) (lf 17114718415))) (node (node (lf 1155211) (lf 12214255627) (lf 1155211) (lf 1155211)) (node (lf 167130062790696) (lf 15033172032) (lf 167130062790696) (lf 167130062790696)) (node (lf 12544308434414017740820) (lf 9150611993433217990732) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1007675) (lf 6051252713483388846100) (lf 1007675) (lf 1007675))) (node (node (lf 10182981044251920580612) (lf 102258474123275) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015911276699) (lf 109955995140136) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101305051) (lf 134701583564842) (lf 15101305051) (lf 15101305051)) (node (lf 3326223) (lf 8191246163922941165590) (lf 3326223) (lf 3326223))) (node (node (lf 1318945) (lf 1144039658134208523) (lf 1318945) (lf 1318945)) (node (lf 97926090784102505085681668) (lf 1008906378532012084) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1099004218327990436) (lf 7453178234893030866952) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3309887) (lf 828759099465662500) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597603) (lf 3449251) (lf 8191264200311683235902) (lf 1597603)) (node (lf 12550774955) (lf 102266124582956) (lf 12550774955) (lf 12550774955)) (node (lf 990904631520952460) (lf 8412670162993851039802) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 811091) (lf 8191020978444014092300) (lf 811091) (lf 811091))) (node (node (lf 918828891447050372) (lf 14228217940) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 837769598262853778) (lf 125358016593996) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1630359) (lf 9372063007504822370404) (lf 1630359) (lf 1630359)) (node (lf 14093884496544902398014) (lf 6494001592850987663380) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10671546515) (lf 837769590141796363) (lf 10671546515) (lf 10671546515)) (node (lf 34638576148511) (lf 1026937269984591912) (lf 34638576148511) (lf 34638576148511)) (node (lf 123710025195727) (lf 134703328591940) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293467) (lf 7453232287984164061210) (lf 3293467) (lf 3293467))) (node (node (lf 2885984291) (lf 15301640216) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172896167502018) (lf 119852807749684) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407143297191) (lf 828752500516749320) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260743) (lf 828759099599880230) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10000375941) (lf 3441023) (lf 10000375941) (lf 10000375941)) (node (lf 11068532857727317475340) (lf 14227767348) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14966972615) (lf 1117004865827602496) (lf 14966972615) (lf 14966972615)) (node (lf 958565) (lf 828755799320117260) (lf 958565) (lf 958565))) (node (node (lf 1695903) (lf 17046757502) (lf 1695903) (lf 1695903)) (node (lf 101717107859607) (lf 126458870415456) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101239497) (lf 909804098395127820) (lf 15101239497) (lf 15101239497)) (node (lf 17249018081) (lf 891794095449096212) (lf 17249018081) (lf 17249018081))) (node (node (lf 10404369013426501148682) (lf 1008908577555300363) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1144019321196232862) (lf 981879282806980652) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1585320401457348640) (lf 630578721601978376) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3195179) (lf 828752502127362080) (lf 3195179) (lf 3195179))) (node (node (lf 55528894275619) (lf 900814488306286616) (lf 55528894275619) (lf 55528894275619)) (node (lf 15503777987) (lf 1026932871938015284) (lf 15503777987) (lf 15503777987)) (node (lf 13282128667113555558440) (lf 7010528434717234380808) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3375445) (lf 909818389563260966) (lf 3375445) (lf 3375445)))) (node (node (node (lf 40134926082057) (lf 123151744958471) (lf 40134926082057) (lf 40134926082057)) (node (lf 846773498580074636) (lf 136351656640566) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6107586579) (lf 8265123239698251857992) (lf 6107586579) (lf 6107586579)) (node (lf 16712130743) (lf 909804097522712588) (lf 16712130743) (lf 16712130743))) (node (node (lf 10134659219) (lf 125353654517800) (lf 10134659219) (lf 10134659219)) (node (lf 16644513974) (lf 4295393320) (lf 16644513974) (lf 16644513974)) (node (lf 121510733373595) (lf 134702523777060) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211529) (lf 720658409120333846) (lf 3211529) (lf 3211529))) (node (node (lf 4228112411) (lf 1026930675532202056) (lf 4228112411) (lf 4228112411)) (node (lf 15235326147) (lf 8265042159511796252716) (lf 15235326147) (lf 15235326147)) (node (lf 1859747) (lf 6272568599774962565128) (lf 1859747) (lf 1859747)) (node (lf 3473717) (lf 7453340377673756033056) (lf 3473717) (lf 3473717))) (node (node (lf 10847144904496058220550) (lf 116553870213144) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 110514274869385) (lf 1144039658134208564) (lf 110514274869385) (lf 110514274869385)) (node (lf 201218077802574) (lf 7231979435594699227144) (lf 201218077802574) (lf 201218077802574)) (node (lf 3375457) (lf 7453340386469849055280) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138821) (lf 3342703) (lf 108864000032838) (lf 1138821)) (node (lf 57727649128457) (lf 524328) (lf 57727649128457) (lf 57727649128457)) (node (lf 42336231399437) (lf 900822184887844922) (lf 42336231399437) (lf 42336231399437)) (node (lf 17181819056) (lf 5682263784414951669772) (lf 17181819056) (lf 17181819056))) (node (node (lf 1155085) (lf 524299) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 17046683712) (lf 1466419) (lf 1466419)) (node (lf 14295916693) (lf 8412697198885266473044) (lf 14295916693) (lf 14295916693)) (node (lf 1711434936395595868) (lf 7010483405318030360596) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 14228299922) (lf 112155286732811) (lf 14228299922) (lf 14228299922)) (node (lf 855787295844221082) (lf 139646432968744) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101305037) (lf 134702926594110) (lf 15101305037) (lf 15101305037)) (node (lf 3211543) (lf 909809595080851478) (lf 3211543) (lf 3211543))) (node (node (lf 1297071879269629976) (lf 1144050654123114616) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 117111747289283) (lf 1144014369366392884) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029942616103) (lf 6051252706886319079432) (lf 61029942616103) (lf 61029942616103)) (node (lf 3408193) (lf 7453340379872779288612) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 999903577860980798) (lf 1409359877)) (node (lf 1417261) (lf 116559775957036) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 9371954898024021098554) (lf 5436465223) (lf 5436465223)) (node (lf 2023669) (lf 6051225687487578062860) (lf 2023669) (lf 2023669))) (node (node (lf 1187979) (lf 15033171975) (lf 1187979) (lf 1187979)) (node (lf 11363716796102272647188) (lf 119860995244116) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14161600663) (lf 1103490769484300296) (lf 14161600663) (lf 14161600663)) (node (lf 141304358887615) (lf 747678908983590932) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 18143619768341) (lf 981884780365135883) (lf 18143619768341) (lf 18143619768341)) (node (lf 11732696719620923899934) (lf 1117015860944044072) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 140202833862863) (lf 111058929451082) (lf 140202833862863) (lf 140202833862863)) (node (lf 3277089) (lf 7453277323980437848090) (lf 3277089) (lf 3277089))) (node (node (lf 6644097059) (lf 94560953106456) (lf 6644097059) (lf 6644097059)) (node (lf 8412670172895966150788) (lf 139646432968756) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1108012517094375590) (lf 6272640657369000624136) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3162443) (lf 891813892429758502) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221666949) (lf 196615) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292621) (lf 15435874356) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535523156041) (lf 1117018059967332416) (lf 44535523156041) (lf 44535523156041)) (node (lf 2007269) (lf 891813890684928012) (lf 2007269) (lf 2007269))) (node (node (lf 10805715085) (lf 3489988619) (lf 10805715085) (lf 10805715085)) (node (lf 105015642841239) (lf 136354743648356) (lf 105015642841239) (lf 105015642841239)) (node (lf 136354475966664) (lf 1103503963892465676) (lf 136354475966664) (lf 136354475966664)) (node (lf 3195139) (lf 909808495569223700) (lf 3195139) (lf 3195139))) (node (node (lf 120409073868947) (lf 1035930178205564986) (lf 120409073868947) (lf 120409073868947)) (node (lf 175926223028272) (lf 6863008545114027376684) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101304993) (lf 6124985639985762959368) (lf 15101304993) (lf 15101304993)) (node (lf 3326251) (lf 7453232291282698944544) (lf 3326251) (lf 3326251))) (node (node (lf 55528894341157) (lf 112155286732824) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120453701) (lf 1008922871206674484) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040681643) (lf 765686708812726280) (lf 16040681643) (lf 16040681643)) (node (lf 3490133) (lf 7453277332776530870314) (lf 3490133) (lf 3490133)))) (node (node (node (lf 79791760605869319544422404) (lf 139647037456408) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16040468655) (lf 112162668904506) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 8486511190180933402696) (lf 14295916691) (lf 14295916691)) (node (lf 2023655) (lf 6272568606372032331796) (lf 2023655) (lf 2023655))) (node (node (lf 10403111059) (lf 139647305891880) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 125351036878888) (lf 1531963) (lf 1531963)) (node (lf 999920078253867210) (lf 909817292937314340) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326217) (lf 7453232285785140805654) (lf 3326217) (lf 3326217))) (node (node (lf 6375858207) (lf 1144024265844047944) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 8265060173910305767468) (lf 14161633475) (lf 14161633475)) (node (lf 59930430971973) (lf 7305586267904576503816) (lf 59930430971973) (lf 59930430971973)) (node (lf 3408183) (lf 7453376406470775062560) (lf 3408183) (lf 3408183))) (node (node (lf 127005875298467) (lf 981894675969933336) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 7527109351664846848054) (lf 1663051) (lf 1663051)) (node (lf 1958119) (lf 8191210127429340741640) (lf 1958119) (lf 1958119)) (node (lf 3514795) (lf 8191264192615101841456) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286725) (lf 3457381) (lf 909831590682116158) (lf 286725)) (node (lf 1035927981531652230) (lf 1144024264971190296) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410416455883) (lf 9371783759039157452854) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911055) (lf 882780300735184904) (lf 16040911055) (lf 16040911055))) (node (node (lf 109960357789828) (lf 11543085067) (lf 109960357789828) (lf 109960357789828)) (node (lf 16040452263) (lf 126456320278586) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 9150620998433449492552) (lf 14698569875) (lf 14698569875)) (node (lf 1693419988264583272) (lf 675621313334919188) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 7748434236364146507923) (lf 918828887084204043) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957843482) (lf 100059853537320) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1810525) (lf 909818392046288934) (lf 1810525) (lf 1810525)) (node (lf 3293453) (lf 909828289865531414) (lf 3293453) (lf 3293453))) (node (node (lf 10671579287) (lf 1026940568519524363) (lf 10671579287) (lf 10671579287)) (node (lf 46734412128323) (lf 9371927868729675431980) (lf 46734412128323) (lf 46734412128323)) (node (lf 107598678076773038304280612) (lf 5903651732698609958920) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3440955) (lf 909815092638990368) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1204359) (lf 3473779) (lf 12348883024) (lf 1204359)) (node (lf 1342096881098178570) (lf 15033172008) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 100344827939109294114947140) (lf 8486403096093294919738) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1007735) (lf 6493920523659648335884) (lf 1007735) (lf 1007735))) (node (node (lf 95117487743109) (lf 13422911560) (lf 95117487743109) (lf 95117487743109)) (node (lf 3959873587) (lf 125357748158536) (lf 3959873587) (lf 3959873587)) (node (lf 1827027) (lf 9372062998708729348180) (lf 1827027) (lf 1827027)) (node (lf 2007229) (lf 8191075026037589147668) (lf 2007229) (lf 2007229))) (node (node (lf 30238650343447) (lf 125351036878859) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685099180) (lf 1035937872303685672) (lf 12685099180) (lf 12685099180)) (node (lf 69825498701903) (lf 16443179088) (lf 69825498701903) (lf 69825498701903)) (node (lf 3408153) (lf 828750302701420570) (lf 3408153) (lf 3408153))) (node (node (lf 123156108132496) (lf 12482723864) (lf 123156108132496) (lf 123156108132496)) (node (lf 112713432342661) (lf 1026922976333217844) (lf 112713432342661) (lf 112713432342661)) (node (lf 108203214782563847118798918) (lf 7453205256490795139080) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457347) (lf 909817290051633188) (lf 3457347) (lf 3457347)))) (node (node (node (lf 4630618117) (lf 3441021) (lf 909835981749305414) (lf 4630618117)) (node (lf 59926403964965) (lf 136350985551916) (lf 59926403964965) (lf 59926403964965)) (node (lf 7449731147) (lf 954873077803057216) (lf 7449731147) (lf 7449731147)) (node (lf 2023635) (lf 7453205258689818394636) (lf 2023635) (lf 2023635))) (node (node (lf 1302667) (lf 15301959780) (lf 1302667) (lf 1302667)) (node (lf 11437512784544503578662) (lf 139652204838996) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1108007568218308758) (lf 134699302060040) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1153061708849987774) (lf 909828289731313684) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1261025489527668744) (lf 900822189384204346) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 140200551866543) (lf 1144040757645852712) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202699612367) (lf 6051162634893771505672) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260711) (lf 8191210137324945391642) (lf 3260711) (lf 3260711))) (node (node (lf 11476983971) (lf 109955994943512) (lf 11476983971) (lf 11476983971)) (node (lf 56630151012419) (lf 1026930672914726964) (lf 56630151012419) (lf 56630151012419)) (node (lf 66527500755017) (lf 7453232278088559411208) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391821) (lf 1071957877524906022) (lf 3391821) (lf 3391821)))) (node (node (node (lf 319495) (lf 2684551179) (lf 319495) (lf 319495)) (node (lf 97318390243469) (lf 109963377180726) (lf 97318390243469) (lf 97318390243469)) (node (lf 1513254010252525640) (lf 9150503904843137646664) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 8121147447) (lf 7453340366678639755276) (lf 8121147447) (lf 8121147447))) (node (node (lf 792721505079361672) (lf 9328656424) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 9076653869361651925158) (lf 819749693805658152) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357961242) (lf 101165808132128) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3318163) (lf 7010456384819777716246) (lf 3318163) (lf 3318163))) (node (node (lf 8043618172539877081226) (lf 126452897726528) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5033730115) (lf 7379535393577343860780) (lf 5033730115) (lf 5033730115)) (node (lf 15504023779) (lf 7305577260705321746440) (lf 15504023779) (lf 15504023779)) (node (lf 3211569) (lf 882806692772347936) (lf 3211569) (lf 3211569))) (node (node (lf 125355869642914) (lf 100059853537304) (lf 125355869642914) (lf 125355869642914)) (node (lf 57729259986953) (lf 1008926169741606964) (lf 57729259986953) (lf 57729259986953)) (node (lf 15168258218) (lf 855785093397463048) (lf 15168258218) (lf 15168258218)) (node (lf 3490139) (lf 7453376411968333201450) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 286731) (lf 3424615) (lf 909834889216999492) (lf 286731)) (node (lf 57727112241189) (lf 1144030862041055256) (lf 57727112241189) (lf 57727112241189)) (node (lf 14698520779) (lf 1116992771199598646) (lf 14698520779) (lf 14698520779)) (node (lf 17114718439) (lf 891787499989942280) (lf 17114718439) (lf 17114718439))) (node (node (lf 221195) (lf 425995) (lf 221195) (lf 221195)) (node (lf 1369129474381414440) (lf 13690830912) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 51132995510293) (lf 9150539935839179931724) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153058410315284664) (lf 7010456383720266088468) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 46732801155093) (lf 1026915282369413164) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916399648923) (lf 102258876825640) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510321749) (lf 909820591069544490) (lf 6510321749) (lf 6510321749)) (node (lf 3244303) (lf 7305793441184017317910) (lf 3244303) (lf 3244303))) (node (node (lf 14966579351) (lf 1117015862219309152) (lf 14966579351) (lf 14966579351)) (node (lf 55531042054213) (lf 837769590141796404) (lf 55531042054213) (lf 55531042054213)) (node (lf 125909316706469) (lf 7010456377123196321800) (lf 125909316706469) (lf 125909316706469)) (node (lf 3211583) (lf 828753601907441700) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1597579) (lf 3375481) (lf 891817185193279550) (lf 1597579)) (node (lf 11745468587) (lf 17046683688) (lf 11745468587) (lf 11745468587)) (node (lf 120960038027460) (lf 8412634134196832010298) (lf 120960038027460) (lf 120960038027460)) (node (lf 1007715) (lf 7305577262904345001996) (lf 1007715) (lf 1007715))) (node (node (lf 774698310208405636) (lf 14227767303) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12282388627) (lf 116561923440716) (lf 12282388627) (lf 12282388627)) (node (lf 2023647) (lf 9372063002007264231514) (lf 2023647) (lf 2023647)) (node (lf 69826438225983) (lf 7231862348601457147924) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10256632915856673923078) (lf 136348770959412) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 69823350956091) (lf 1026932871938015272) (lf 69823350956091) (lf 69823350956091)) (node (lf 12913288357932668928030) (lf 909831586185822270) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3195163) (lf 7453223280784909303834) (lf 3195163) (lf 3195163))) (node (node (lf 15033704592) (lf 14227767320) (lf 15033704592) (lf 15033704592)) (node (lf 117111747289221) (lf 109955995140148) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407143526567) (lf 6125057697579801018376) (lf 131407143526567) (lf 131407143526567)) (node (lf 3162439) (lf 90166933454884) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000343173) (lf 3359103) (lf 999910174259544138) (lf 10000343173)) (node (lf 59926672416781) (lf 524340) (lf 59926672416781) (lf 59926672416781)) (node (lf 13893198023) (lf 1144024264971190336) (lf 13893198023) (lf 13893198023)) (node (lf 1728691) (lf 8781388846397831544844) (lf 1728691) (lf 1728691))) (node (node (lf 1433735) (lf 16643981323) (lf 1433735) (lf 1433735)) (node (lf 101717107957911) (lf 136354072559706) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843401) (lf 1103475376589717516) (lf 1843401) (lf 1843401)) (node (lf 2105599) (lf 7305793440084505690132) (lf 2105599) (lf 2105599))) (node (node (lf 50031738707987) (lf 981886979388424203) (lf 50031738707987) (lf 50031738707987)) (node (lf 860289795624386718) (lf 900814488306352172) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332690051105) (lf 828739306377019400) (lf 53332690051105) (lf 53332690051105)) (node (lf 3457321) (lf 8191264180520473935898) (lf 3457321) (lf 3457321))) (node (node (lf 15235113123) (lf 136347495235608) (lf 15235113123) (lf 15235113123)) (node (lf 12027736546106338197510) (lf 954875276826345524) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500738601) (lf 8781397851398063046664) (lf 66527500738601) (lf 66527500738601)) (node (lf 3244369) (lf 7453376409769309945894) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1368199) (lf 9060220952) (lf 1368199) (lf 1368199)) (node (lf 792728653582860428) (lf 123157516910646) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107603027) (lf 8486457146985404858440) (lf 6107603027) (lf 6107603027)) (node (lf 17114800375) (lf 891789699013197836) (lf 17114800375) (lf 17114800375))) (node (node (lf 5570207763) (lf 116557561364520) (lf 5570207763) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 1116987273641295912) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610379350227) (lf 1103492970118201376) (lf 122610379350227) (lf 122610379350227)) (node (lf 3547567) (lf 828750302432985110) (lf 3547567) (lf 3547567))) (node (node (lf 4228128799) (lf 954873081494143048) (lf 4228128799) (lf 4228128799)) (node (lf 13356277955) (lf 900814488306450476) (lf 13356277955) (lf 13356277955)) (node (lf 1892579) (lf 666607518621007880) (lf 1892579) (lf 1892579)) (node (lf 3375413) (lf 999900283084193824) (lf 3375413) (lf 3375413))) (node (node (lf 1368103) (lf 900822184887795736) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 1144037459110920244) (lf 57729796874249) (lf 57729796874249)) (node (lf 1639370194458083372) (lf 101164197216264) (lf 1639370194458083372) (lf 1639370194458083372)) (node (lf 3277151) (lf 8781559999676346351658) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548899) (lf 3195245) (lf 909835988728627270) (lf 548899)) (node (lf 26940786647049) (lf 426024) (lf 26940786647049) (lf 26940786647049)) (node (lf 1679437) (lf 9150503894947532996662) (lf 1679437) (lf 1679437)) (node (lf 140203773452495) (lf 8781559980984648679432) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1269899) (lf 12482723851) (lf 1269899) (lf 1269899)) (node (lf 11879702701) (lf 15301640256) (lf 11879702701) (lf 11879702701)) (node (lf 102762974726246480931749908) (lf 9371972922318135263308) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1007725) (lf 6125039689778361270292) (lf 1007725) (lf 1007725))) (node (node (lf 10182981059645083369476) (lf 102263909990452) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 105015911211163) (lf 123151745286184) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853205) (lf 909823889604427824) (lf 14832853205) (lf 14832853205)) (node (lf 3195157) (lf 891795196571336726) (lf 3195157) (lf 3195157))) (node (node (lf 35736342749209) (lf 1144039659006836836) (lf 35736342749209) (lf 35736342749209)) (node (lf 97926681079912863791333380) (lf 1026920777309929524) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 134155788124324) (lf 693629114774667272) (lf 134155788124324) (lf 134155788124324)) (node (lf 3326271) (lf 7453277329477995986980) (lf 3326271) (lf 3326271)))) (node (node (node (lf 7158066364012550996100) (lf 3473785) (lf 909831585313407038) (lf 7158066364012550996100)) (node (lf 11745452195) (lf 11543248940) (lf 11745452195) (lf 11745452195)) (node (lf 120960037978252) (lf 8265123232001670463546) (lf 120960037978252) (lf 120960037978252)) (node (lf 811059) (lf 666609717644263436) (lf 811059) (lf 811059))) (node (node (lf 253963) (lf 14630469639) (lf 253963) (lf 253963)) (node (lf 29140480991253) (lf 126457528238156) (lf 29140480991253) (lf 29140480991253)) (node (lf 2023575) (lf 9372063008604333998182) (lf 2023575) (lf 2023575)) (node (lf 14093884496544365527102) (lf 828753600833699860) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12282159251) (lf 837769595577647158) (lf 12282159251) (lf 12282159251)) (node (lf 69823216705591) (lf 1117009263874179112) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862875) (lf 134703462613062) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178785) (lf 6494019610548032061466) (lf 3178785) (lf 3178785))) (node (node (lf 6644080675) (lf 15435874328) (lf 6644080675) (lf 6644080675)) (node (lf 7822338331541218279556) (lf 123151745286196) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 135805189808295) (lf 7010501413119470108680) (lf 135805189808295) (lf 135805189808295)) (node (lf 3293511) (lf 7453277330577507614758) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074117765) (lf 3506559) (lf 11074117765) (lf 11074117765)) (node (lf 11068532859376786243596) (lf 14630469684) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16040714439) (lf 981901273039798336) (lf 16040714439) (lf 16040714439)) (node (lf 958549) (lf 7453250294686092181516) (lf 958549) (lf 958549))) (node (node (lf 1695919) (lf 17046683659) (lf 1695919) (lf 1695919)) (node (lf 135802102669479) (lf 136354475212896) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711950549) (lf 1103492968776024076) (lf 16711950549) (lf 16711950549)) (node (lf 2105569) (lf 891794097059708948) (lf 2105569) (lf 2105569))) (node (node (lf 85232590957989897410068490) (lf 1008908580441292858) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1144019320927797406) (lf 1008900880973856812) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1585320401323032608) (lf 5534689829625983565832) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3244331) (lf 7453223284083444187168) (lf 3244331) (lf 3244331))) (node (node (lf 29140078370853) (lf 1026915279751708696) (lf 29140078370853) (lf 29140078370853)) (node (lf 15503843527) (lf 1035940071326974004) (lf 15503843527) (lf 15503843527)) (node (lf 13282196222757233557544) (lf 7231889363602151653384) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3391829) (lf 8191264187117543702566) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9740061028098481635332) (lf 125353386082328) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11879702699) (lf 139650191573046) (lf 11879702699) (lf 11879702699)) (node (lf 1745107) (lf 8486484168583169130568) (lf 1745107) (lf 1745107)) (node (lf 17114783975) (lf 8781559983183671934988) (lf 17114783975) (lf 17114783975))) (node (node (lf 10403094675) (lf 126453166161960) (lf 10403094675) (lf 10403094675)) (node (lf 16644513974) (lf 109955995041832) (lf 16644513974) (lf 16644513974)) (node (lf 122610245066955) (lf 1103489671851704356) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227913) (lf 720658410730946582) (lf 3227913) (lf 3227913))) (node (node (lf 6375596059) (lf 1035937874786959432) (lf 6375596059) (lf 6375596059)) (node (lf 13624729795) (lf 8486403088396713525292) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 828744803935240200) (lf 1876069) (lf 1876069)) (node (lf 3506485) (lf 7305793446681575456800) (lf 3506485) (lf 3506485))) (node (node (lf 88859811120682653817520134) (lf 139646432968728) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490512009) (lf 1144040757645852724) (lf 13490512009) (lf 13490512009)) (node (lf 201219084509262) (lf 7305766411889671651336) (lf 201219084509262) (lf 201219084509262)) (node (lf 3408225) (lf 7453367408067613327408) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1071965575314260038) (lf 1204357)) (node (lf 10920940892388331929636) (lf 13422362664) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 51132727140421) (lf 1008908577555349562) (lf 51132727140421) (lf 51132727140421)) (node (lf 1949872) (lf 5903624713299868942348) (lf 1949872) (lf 1949872))) (node (node (lf 1206988890263601156) (lf 1138752) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 3691421747) (lf 112163608428616) (lf 3691421747) (lf 3691421747)) (node (lf 14832804037) (lf 9371927890719907987540) (lf 14832804037) (lf 14832804037)) (node (lf 2105589) (lf 7231844334202947633172) (lf 2105589) (lf 2105589))) (node (node (lf 116558232961156) (lf 116553870114827) (lf 116558232961156) (lf 116558232961156)) (node (lf 855787295844155546) (lf 918844280247222312) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14832804045) (lf 134703329247300) (lf 14832804045) (lf 14832804045)) (node (lf 3227927) (lf 8781559988681230073878) (lf 3227927) (lf 3227927))) (node (node (lf 1297089471455674392) (lf 327704) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 125907840311491) (lf 102258876825652) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273252903) (lf 828750301493461000) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440961) (lf 7453367401470543560740) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483101701) (lf 3219847) (lf 891820483728162884) (lf 2483101701)) (node (lf 26941055131685) (lf 119858310889516) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 9150611983537613340730) (lf 6376005711) (lf 6376005711)) (node (lf 2007267) (lf 6272586616372495335436) (lf 2007267) (lf 2007267))) (node (node (lf 1187975) (lf 15033491552) (lf 1187975) (lf 1187975)) (node (lf 1387172460461588500) (lf 123159530176596) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 16577716423) (lf 909801899371872264) (lf 16577716423) (lf 16577716423)) (node (lf 140204310388927) (lf 7453250299084138692628) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 13745439023113) (lf 1026920777309929483) (lf 13745439023113) (lf 13745439023113)) (node (lf 11732696719070832541726) (lf 1035953265466703912) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 140202833862815) (lf 16442523728) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326241) (lf 882806692369694746) (lf 3326241) (lf 3326241))) (node (node (lf 11208532131) (lf 3489988632) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172896167501956) (lf 918844280247222324) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 9076870067985174806694) (lf 828753600028393480) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195211) (lf 909828290939273254) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221798021) (lf 1105944) (lf 13221798021) (lf 13221798021)) (node (lf 103915460059301) (lf 16643981364) (lf 103915460059301) (lf 103915460059301)) (node (lf 53331750412365) (lf 1144040757645852736) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007253) (lf 909828289194442764) (lf 2007253) (lf 2007253))) (node (node (lf 11879456909) (lf 9328558120) (lf 11879456909) (lf 11879456909)) (node (lf 100617327796375) (lf 139653278580836) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 1103472078591655956) (lf 1794139) (lf 1794139)) (node (lf 3227907) (lf 8781559987581718446100) (lf 3227907) (lf 3227907))) (node (node (lf 837756402512576650) (lf 1116994971498381370) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 175926223028256) (lf 819749694476828716) (lf 175926223028256) (lf 175926223028256)) (node (lf 1153045214564941984) (lf 6493920521460625080328) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3391789) (lf 828755800662294560) (lf 3391789) (lf 3391789))) (node (node (lf 55528894275589) (lf 123151745187864) (lf 55528894275589) (lf 55528894275589)) (node (lf 57729259987013) (lf 1026937269984591924) (lf 57729259987013) (lf 57729259987013)) (node (lf 15235375275) (lf 8191120055436793167880) (lf 15235375275) (lf 15235375275)) (node (lf 3539285) (lf 909828291207708714) (lf 3539285) (lf 3539285)))) (node (node (node (lf 9740205152083657170950) (lf 327687) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11745452199) (lf 116560715481146) (lf 11745452199) (lf 11745452199)) (node (lf 1794259) (lf 9150593976835685220424) (lf 1794259) (lf 1794259)) (node (lf 16577781943) (lf 828744804740546580) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013723795) (lf 94561490010123) (lf 12013723795) (lf 12013723795)) (node (lf 34638576050203) (lf 126450682724392) (lf 34638576050203) (lf 34638576050203)) (node (lf 999920078253867162) (lf 134701180911652) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3178765) (lf 8191102048734865047574) (lf 3178765) (lf 3178765))) (node (node (lf 10805829787) (lf 981896874993221643) (lf 10805829787) (lf 10805829787)) (node (lf 15235375299) (lf 9150503889449974857772) (lf 15235375299) (lf 15235375299)) (node (lf 59930430971941) (lf 7453160220494521352200) (lf 59930430971941) (lf 59930430971941)) (node (lf 3424567) (lf 891800692518862880) (lf 3424567) (lf 3424567))) (node (node (lf 127005875364007) (lf 1008916274136809496) (lf 127005875364007) (lf 127005875364007)) (node (lf 99739700883462732043010058) (lf 7822257256844736544822) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2089199) (lf 855758702970912776) (lf 2089199) (lf 2089199)) (node (lf 3539297) (lf 909823888732012592) (lf 3539297) (lf 3539297)))))))
set_option maxRecDepth 524288 in
private def p36236 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf2a8edc4490b3e476a8f5d1eb017547c641e87cb08cd47be1448354a3db037c31151eb8e1e456403d47158e2a02ea8f4c71f0255479e06080d3053547963578530a3c71abc19f412b80c6050409551e1865606728efc2c1040141d62a89074a3bb45643e751db843a0f9c370c0630dc11b9e37383cca3b31c2c05d51d787ca11aa0f6c1ed03e9208e42288230c7547560f987490fe21c8c0984b05865e2c128e9c32f14ed474611e90dea39f018c106803f00ed473617f833aa39745643b45115a22a1bca8e4c141042243ca8e3c06300820fb403c51c586b60a528e1c55108d5470635785f8a1e7018c89e87f10e9207cc009800721e544f603186fb0e4644f2899d13303f144060318141025d1e4e40c8792834702ec88081a2a37f03c40b9809105fe0b0c0a891a3237b44d43985105803202ec88286dca3771fc43ad51b980b6425a8dbd09705dd46d602d8118a36703d48b547b98f321ee2891d123017546c60e081e4a35f1c3405d510785fe02ec8838150a0eb02ec23590750e1546b613e861aa35746241b0515ba2b6067288ec1bf223946a654b832f1509469e031809f00f246968ac8702a34703c4094422585fe089286ec06f21b946860c49102a33f0244112517f8ca645fa8cec28d06c1466e197835ca333214c3c2c8450f09465e40c8758a32b1f4c3cc8708a327089c8c8c09f231f1d6c3f88706a31b037c133829aa317025406f826721f14626419879e8dcb1fc4372518784f20802343c687230b1a74418884510851d3e40f874ea307030406691368d13194c237850b0d11437613c90dca303429c2aa517f8cc61a1a8bec22721f743ec3ab47e3908a1f8a8bdc28b0be21872419c83510651c4e38980ba8faf21143eb51798cb20a8415d514d83724534873517785420ae28bac18906b145ce2e0906aa2e30a9c19b8304a2df0374893484f90a2213c867516d88b2152a374c0db0dd1437e06080c721bd45ae036818d05a604ea8b4c22722cf02ec8828754a2cb20f43a9516381b602028b0c82d0e89457e07081a4a2bb06748a7915b8e76456641686f6a29f019c108914ea2af0194095515580ca44ba3c1c8510f05454e32c82b9219a1a1a8a8c75522720a428a7c03d00ed1c0641f8700a0db438c14846f18c761a7483688208d6b1bc435a514d844e1d0c8a5c83f0ea944ce8998744a293019c8a0512b82d602ec05091238e1620f437f46e9812a448a373c7b901761ba438a46db8e821d2436d86e70de61edc89547b38e1e02ea370c0bb0e161c3c36d86e10de61ecc895d12b00f5451e05d83cb0e1e451641687b2a2871dac1485141837207d289fc369079d44f603b8005025144ee04f828f0e0244e641f8766a26f013c0405131a26202ea89ac82d0e3d44ce416870ea2631c448478128a25f02ec387912d8dc21c7c098476b8dce1daa895c009079544a602b81e4a24f025486f5125907a1c6a891c04d015d4486032803f0282447e03b90e181764384379511d850a01bc1688200a237206439950efa1de1d0288cc1730251445e14282eaa22b1b6c38d812aa22720f43a05111907e1cba887c83d0f5d443621e806902ee442e05d870f0dc21ecc1e451098176441e3979105907e1c32881c27b06a944068708736a1ff030414d50fd81761c3c87dc6e10e3e04aa87cc057015d43de07a813aa1eb1c8440c8746a1e704a403b90f18e3643be41e86f2a1db20fc38b50eb8dce1d22874c04d010107b63a480bb0dce1c4a0f3c1e7004207b20b1c09702c5439e0dc81f2a1cb0a3c871c0bb0eca438641e870aa1bf015405750dd837e080286dc06b010d4366251811ea1af03040618354a1ab198c35990650d09434e011803503c91bc642786f11083210434e435381c202020b3c09702cd0d461a980d306a11e0636786050d891bbe3778780a17f42fc3c146ed8392072c328468989261f7434486ed1071434633285c70d09433e33190c2a16f42dc3c150cd90621dc642287708dd720cc375879f06b9432e145835ca193422401b50c78cd61ad2862c19b06bd1e6e3cd877b90a21dea861c6910d69430642790bf90a21dba845c2bb0ee71a748458772a17b194c34450bb8a321aaa412c8250c751f6641a87d88e531bb439447e190a21f8285cc7e1216f214441750b581ca0a6a859c6eb0efe0b22858c8350ee542be140823aa15b147c1d6842ea1571464207842ea153154c853c833106a1fe2852c6cd0d1d428e3358331058d428600f8033076d427e0e181c10641427626084b9020d426e03580e30101426607c8118a0e70ddc839509781ea046284ac2910e8220f43b25093864a0c823c6c83d0f1942463da908f90321c82068c0cb01a200da846c69d100a422e41a8846a113070c0e28650a10f0384842c1810349420e30d862304fa420622c80d8a0ff1474219507d887611a283dc0e120f301ac040408381c201ac1fc80828fd320f43f441af8a3a10da0d4c1af018206a283bc06b01c6021283ac83d0f9541ce04d844f082941c634e835d108621143ce506f89ca1a743f0906d90a22102835c6530d0e161c4188803908a200a834c51d0d55419e2da9054a0cb20bc831c851109d41860828160a0bf194c2e9868aa0bb194c3338688a0b711ec23e8036a0b3194c344862d0571415e34a82a706560c0a82ac1c704fe0822342c6530d09) (ReplayFast.packedGroup 6 0x1d54399526d80c61c3405d926b889212d47e7526982861cbc0ce51638e1e0d4e0c080dd03490206387806d01023cf47db8fdd011e05d417f81b904561d6c3f8873506a6473407692691d810d4e04780e902a10206387916301023cec04783531ec20d6c89c8e5724cb499401c80511f26082c125913aa4d3460c09d526580ce4992933c2131fd9499672b8f61249a3cea931c43f1fd1020604881b906a644e40408e431e5209041138755107e1d9c923926184263d4292dc241249102060dc925d00da496c105813b0182460c040805124bf47340768eb0a4bb03a48e6525b812206e417f822b0eaa20fc3b3925b04824714723525b81220bfc1158755107e1d9c9238e472493024417f822b0eb61fc438391cd000a027a923c35b051d0d4e036818106a547fe120823f1c994736048817505fe49240a851639f663cd4048817505fe44e47298241248e08a2397c0910e7a1ce440c883f0eb21cbc8ff5139809a01b48b1502ba2721d52387c70f239a3f247fa8f451fc63c2c033808f02e606e43908e670482089c3aa875b107e1fc438687070176027c01c8047010f40ac035808707ea40cc21e902ca4ab4894733925524af48847ce5255811e06e412082270eaa20fc3b3925384160a428e6d1cd1e7a3edc7ee91a31e054736390917d00ce473479d8f011cae05d407882c323aa3e4c02892211ec24936047806b010e0fe41fb8fe91fca3f9c925c423008e10f489551d580ce06cc10591d4a39b02440dc91cd1dd238ec0ba82ff048208ac923c75b0fe21c1c39a809f000a05428e6c1b901221d148e68e431e5209041ad82270eaa20fc3b38292a39b0b0c0bc81b901220bfc1158755107e1e3c8e6835b23d30bc47b54745858606e404880672346390c12082270eae20b43a290e7041641ec0288f2ea3470b0c0bc81b90122019c17f9252a2fb3ecc79a8efd1ca602440ba82ff01e20904896c2290eb61fc439a8150a25305d403382c32345445603290fa8e43013406d90788e1f44b43908fc91fea3d147f18df91e16019c04781b902e61c3c0a0813f1eea3b2c06e91288e1f03c40b981b9011e084403391151d9645f43878f74a2fb0374893823d22f91c6e07881730de620f438d812aa22b03c40b98067222a453a387d24d00ce025411e823f1f3a015c05a84172066485481a91e9105a1c3c05d843d095a40b291ec035006607ac8568120a42b489c21f85510e1620f43e58468a253449c91e823d206a43e61138755107e1c3491390328f23023c9254721a25a491c7d98f351dfa024417f817501e21c840a84733812202541158229036a08f487c8f908e430bfc048873310321d641158229036206d411e91291f211c7e078817500c60bfc048925502ae49647eb871f0282495c7ae471f82ea018c17f809123461c6c390871f107a206441686f3242a1d643c88229051a473290ac063012244f43f8875b242a08aa92cd155026214ac3918795067d495603180910e621ccc41688190e3e1d648d18229028204fc11e8f5d22de3ae2923d12d00ce491c1618ee91e0635fc780808f02ea084417f81b904561d5441f870d0ece495478d9257238a3bca92bc0dd247949569138f18a49f015408c524780ce491c6ca8f3d1e763ba41088091037205e48e490e721e63ca43a2813f105a3a443ab916f047a089a923c067011e491c17f81b904561d5c416874521ce0bc491a524782ea02547ee8f011bb647241088f6121e6037409f8ebf00aa02c40d4855d085e128c091523d830a45362ad81a6a25b493c896914d1f6e3ecc6e38f351ca602448c8c2ff007609048c88228a29b0b0c91e8ee8a25b4534927808f02ea491c7db8fb31b8e3bf472982ff00c603c4120912d0451491e0ba808f00ce491c7ee8f0305fe06e4929c0f1045644b68968756a48f019c0ba808f248e0bfc0dc822b0eae20b438f874521ce08446bf80f10261491e78092471fd63fa421f9200a4a31284091524f9f923fd47a28fe31bf2399c04781b904220904926d151044d453679a8d951e7a390c79d806704220234120914ca497055c924d1970455491e7f484ad240210f47f352458ab606a2921c54b248311fc281523f8bfe1b2636786c8a32f465c399523d811e0b0c7818d7f1e0238ec10882ff037209048a8822aa47744f43cac7f10f2948de0338175239a48dc873523982ea0bfc873833f246f1d144168790a46b3fc41088dec8f8b1e643e24749907a1cb2372c0190dca1d22919c0eb027a04a2918c033077948be028909aa45b01bc0c082d5027548ae0c080d8a28f0f8c8a3471181761c4440c87ef0a59459e8b3822aa45301ac0288084a44f10fc05d5225809a41ea911c71101754886028907aa37f019c8df5123a246028a90fca63066229e21a9c13b003e0d4a90ec28106a9477e03180bb00c61c3c416871f23be04a290dc3e508cd486688786f2a3e302ec8f8870aa42f017486c5215800e01da899d1330175484e3d887bf907e1efa908c09904ee0362907c0e50349483603180bb0e1620f4379807b000e07b2905c29901b1482607281a68f5f1ebc41e87cb08d5481e037827901b148161f58464a40305d40479200a4070b0c879520181e20b0c8aa51ff8456004c0a851fd882e119a8fdc03b014547e60d6854d0a5d47de8ac8756a3e710ec031836923e547d603191f387ca)) (q (ReplayFast.packedGroup 6 0x452c02a80f5045608a40d881b5047a00dc7c890d50169448679a871f06a63bf288cc06f23bd44360be9258a1f711348e050f982d649a2874c17b21f5439e047910ca1ab008c91e50c7811a44ea857c08d224507b603381eca14b019c89946b58d221ad236dc0690db542660b6912090a3019c91c422581220892426c43f2385212e22691e49093111489f4847811a469a422c16d2465210e07190e8825705b4095483f82da472241ec43d23e920d604691fa905b1a548b8482980b60792412c69121a9207e34890c6903b016c091407b80c601ea03bc06300ed01f6031807c80f3018c03c407f80c601fa276c69309d913a634984e889cb1a4c27245898caa16222c5c6550b150546047815083e7019c0f940a3811a028a113c091044d054e047815282af023c0ab43cb80d20f2a04fc08d013d10060498400879301a41e443cf80d20f3a1e6c06907990556047815483ef019c0fb41fb80ce07ea0fac06703e907e603381f882630194098412d80ca04b2097c065025d04a6032812887ff024c1ff44038126100a050c08d0141029604680a4857b196415e42bb8cb20aea15fc659057d125632b84948933195c24c44978cae125a249c65709250ae632c82b884570244115440581261012358c6910d610c0e34a830289d71a4c27544e78d26139a184c69506110c1e34a8306860b1a54182468b8ca61a2a248c65709211ace34886b28d6f1a4435b4229812208a22c6c6550b19161632a85848b0f19542c3481b80da44da40cc8351049203e41a880e8f7720d43dd477f906a1dfa402c83510091ff642288288f8f21143e3475f908a1d7a36fc82d0dbd1c6641687188f7b20f48ec46d9907a1b623d2c83d0f791e8e3d287a28f171e943c547798f4a1de23b1c7a50ec51d463d287508e571e9439547fb8ffa1fea3f3c7fd0fcd1f763fe87dc8f931ff43e4436d903e0db2408c81f1021201e40f88068dc72144371480d90a220323ccc799103920563cc88148fe71e643f947d38f321f4a3d6c7990f591fc63f8881a90271fc440947ef90321fba39ec8190e7917be41f85ee8dbb20fc36e47ab907e1eaa34ec84d0d3920ae425869c9053210c34e482790921a72410c8470d3918ee415863a902f20a431d47a7904e18ea371c8210c7517be40b85ee86db1e9c1b640198dc6006236fc6df00311b7636e80188db31b6400c507780c6456a833c2ff02ea0cea830c06302d6050c108803d22b5415603390e69a3303c403291188eb705ac936475580de461a3a9c65922ed1d060c1915e8e5b026485747178cb64292387c05b2131105604d8414816b025405a40b3812a02ca2c9c65d0b251c360379066840301bc100420980de0822102c06f0409080e0378202840f01bc103423b813208ea1ecc07107b104ee036813a811301ac04440b1812a02c2057c095015d164632e85908b2f19742cb45958cba1652252c65f0949021603580848d1f196c34746f7812e41820b0c09702c1057e04b815e82cb025c0b240bb80a241da041c0530105021e037905481031c3c0408fc91fea3d147f18067011e06e468c8f7502d61bdc7338241044e1d543ad883f0fe21c3438380bb013e00e401d8047010e37e237bcff51a323dd47a2816b1fc6023c6988d2f227237e43788ecb01ea01b409d818f206a47440dc806721f11bc6108816b0372023c03380ed028600f48a786f30dea1bdc41e883f105a1b6439687410ea61c5c39d801924da054c8a090e7044e04540cf856508e60c0433682430a1e1bc2815c4b5205934667f181b91e8a023c7fa92751d960d4c73382410086464a040c70f0102458c8158f3d1a323edc7ee8e59011e05d417f81b904561d6c3f8873524da4924760823d048a49f47cb515d80da060409d502ba4f6457479a8d951c863cec7948211011a09040dc82272056491a8aec08f02ea464492e8ddb1a22395c7b0821100760d6c8ae913b1d7e08f41258f9324fb016c07a806d0276031c25a84ab096e047c84484a303d600dc2b58380a2b7456c03b525d80ce05d4047806d05fe06e492e822b02761d540c7883f0e1a1d9c93e80bb04224a041208290a50339cc224927f896a39aa93ed25b1aa546460478fb31b8e4644729527ba4f63cec7d98ddb02ea023c25a84b11fce3fac8edd1db1fd91c2e22480bb03da1c2c386883d107e1bcc36e807b0786006293dd275012249ec7488f351b2a390c01e81b90482464a93dd275030201b40ba82ff225a04ec0dc925ca25b02447298eb9048203b48965275830243de03690f6a2c71c3c8b18f3d1f6e3f74047817505fe06e4115875b0fe21cd493692751d8149b604780ed02a1458e040870f22c63cec7d98ddb011e05d4033821106a63d841ad915d24da3afa93cc573006d49b607a805524da010493bd0d91fc945760a1915ca4db12d42588fe71fd6489e22480bb0e1620f4379807b07ca3fa28b1c0810e1e458c93692271b2a3ca49398e9124eb03d492752738422050c8a786f7105a49be3b491c4a44f06e4033809100da05d417f822b0eaa20fc386876724e649bc07a813b031e49d4108829506b63e149138f82a4eb063c0ba8e13244e3842939c1b924e303b48e6526f812206e417f822b0eaa20fc3b38d691d4608448e2526d812201b46e38f351eba05d417f835b24d23ae407a813b0182063c7eb926d107e) (q (ReplayFast.packedGroup 6 0x90c815800b1f7d3f3604f8007044d002e0b587211ca609048af8f9100a2002c86d8fd521ce3ae48d98efd00ca0fe41fb8fcd1f9e011c211843d215d439e1ed813d1dfa0fe425883f71f9a3f5c7e7836521cd002e3908e530482457c7c8805102d6024400591b321b6460c83c8efd018601947ea9193013e001c02382271f9a452c1fa91af087a3f3a8c9c0f102d61c0c37f91350e9204a40a89151858244b617e834e8017394c120915f02d6024475c912d01da010c04f87030dfe1c1438c874922ca1cf408a811302a6089c0cf846f0a161d4c005876f0f7a1f863f0852309c9090e40e8f5d010245446e38fbf04863ae48d98efd02821c6c03f91919faa461e1f78fd8a2fb0dbc1dd517780aa45c60918119016a00c485681ea9a170bd436683509a0f06d401f82270df747dc03b424380c605ac6858d070122050c076803d00ee1bcc37a86f90df61d243de90ed0e7a1dac0a98115033e11bc285852309ca1f8442082430521454640e8f5d02d61c848a88fbea2c711840cf51519ca609048af8f9100a2024404091512366436c77e80651faa0fdc7e7913ba27610f43de515f808a06d48adc09f231e089a8a8cf5d01023ae44cf813d1dfa450616982f0a2734454113481d8ece394c120881d227240aa89fc09f0e0644d48ab5139837a3ae4021809f0dfe459411381b524423e4240ece530482024489c8f91103a3ae4021809f0e061bfc8ac9165044e002c9108dc700ee04fc77e84b1096a3f5c7e7817708921ef289dc765052120767299139103a3e4289cc241224706d4890d151044d431e34e87a306bd40ae8158dc6a0cf0dd41b98650a0c305dc3de502b843a3f627fac2890d7a0d5a3b3c0810e8b03742d2c18303490d4e36886790a721b0a176c0770de608a68929156822f1dec3b7408181020b04114806705da045c7fa8f3d1fba345c68d8e5905fe05d404781b904561d5c3ac914b2376458488d87930e0e07ec19f866902aa473492491af0a56001412485f30d620284429850d0ff90a4e33a805b0e1e46da0dec0e10377013c83c411785da08a4040811703763f8c72b8f6106b63cec0de8f9305820a4c6ed883f20c244e478042939cae3d841ad8f3b011e49920dec20b008a092c86341bb822e08a417681b90376452c3b381bd1e8a3ca4721835b04820a4a0dec22901020b040dc82ed03761d5c8b081f304261d643c98117037a496c81b41bd9c8e399c1ad90668377089c1a982411c85045e1148745022e082c1088f932442376a08bc08104521d1479d82ed1cae40ac7f190871bb600ec0ba808f00ce045c3a190eb0e021bec389807b014211747f4411782ea0b040f981f9002606f40dd81b31f2644e401d808f1a1e344c03385a5235e1ecc38090ed2222456404f80a102a2054c03d824f0a1a208485887d90ea6045c237838b0921169601d8d0f1a26448c37986f50e921c04876815102a6027c050824f0a1a208442090b10ea6045c23786e30b4a4482891d12300f544e68dc8ebea0573f8c0ba82c11e0203c48158ddb04220b040ba80f12056376c879813f1d7e44dc0d98f93103b06a4264881ca26f07cc872c747211e04c2815d22123aa3e4a3a2c22905da020416081b90e8a40ac7218241044e1d5c8b081f30416084479792211b2940ae0dc83530eae1d648b0879303e6082c108902b24ae37e2815c2110372419c14690872492354a3a2c22903720bb404082c120563d147218ee904821d141138d950eae084484bd16120a940ae0dc83530eae44d48b081f3042240ac92a8df8a05708441058175205643e46bf502ba442468c77c43538456089c17f82411ccd0bb6114808105821c841768ff51e7a3f746f282ff037208ac3ab8759226a458488d81f3041a3e5c02b83531ec61d6c760849d212e3c0a24ec1411a310d4e1608ff51e7a0d4c0ba8fdd05fe06e41158757226a43e478142ed8e4208a404082ed1e763f8c6ed808f02ea40ac7b0835b20c23afc160883f1e0201547f1835b0422344404a80671fbe12c47f5913703e606c40d98f93093a3f9c22490e5047a20a289bd0eb24c61c4a815c21106a640aa899c55b24c63faa891c3c5224312d47f3502b9fc605d41608f0121e604fc75f924f055e1a0417742ed84521c8404082c103720bb48908df91a5e34c47a28f75042220fc37890551e163b2c3a1914b044e08fc8158f9c893b03d403682d9059e047c24e865121120dec01b512183720b0489082111b4e36541ad82ff20ce08ac3c7d14b0f1d44860dc82c120aa1d0c8a5822b044e0bfc11f8d951e523cbc939883f1d223ba4815c0f500ae04621e0c68105cd0bb60dc809100ce0b041768df91e8a084482a874321d645848a586fb044e08f48b78ecb01da00f48a786dd00f604fc78583c10f6605dc258903487830f0481542ed85820d4c17650d580ae02ba176c1b905da08446ca8d7f05fe05d4078822b0eae1c7e89a813085db06e482a874321d6452c115822705fe08f46ca8ee922de05e489e813f1d210b96172864905d908a604082c11e6a3f247d98fb705fe05d438f8e53225a090411487570eb2452c89a87930ece419c1ad8f5d21aa371c87c8efd01ea46d47c88217052143e60788130a1ab421c8be471f9e6a3f240ba8fb305fe3edc04082c1012a1c846e3871f1dfa01b48908f5d06b60cec87c878f1d72) (ReplayFast.packedGroup 6 0x1f9c03d4229a26606a2005cf3500163eca05ac0810e4202d47db8f3d1fba37943a28f630f1208a47fd4d3d85721dc467ec79d06b91e260a181411d8246cc781422982d602541148f03031a46cc7608cf1007a05ac04780770de61e240619286845333c407882290de601fc1f78ffe99f7455c847801899e308547ff478980ce01dc37992870f7a033c80040b58e42020405a8fb31bb6019c10887891d7e1d147b08fe923663c0479d8173011e33c421e843f1fce12b47f54cf182821ef4379807f0fcf0fbc7f647899e76023c033832901da00f43a28f6102d6050c8a786f30dea1be43a487bd21da1cf43ad8153022604540cf82a1060611bc28585230f121f9c272426b84d61aaa676c75724ba44d41608d188e17015494040b5a12e1c846768cfb01ba425c0dc872101021c2c05a8d9519e23a4402a91b31dd2050467e91211e5e08f48b84cf18182030c0a18d3c816b33ec06e870b212e020405a8cf09a7b47448a740b5837234f48d980b50282464c77c90e7047a45da05acd3d19fa439c05a928c9f530dbc1db40b5847a46cc02a816b0182030c0338091016a105c90a91771df23ea441f82c106ae1ab436092451f594a3e3cc85f6a51b439c11e8cfd22ee3e9a769c035077134f60b58067012234f44cf814302823a1425a8ed3087a0f943de87150de61ee494652898182030c1f7807f23a34a1c379470b8e163ca28a8c0f1025534f669d8d3d0de23b6267dd0970372019c0488721012a020467d820b042236ec6ca8e1100ae1c7c0b5928899f7425c0dc87210102454467d8d9523a23a4402a91b31dd2050467e91211e5e08f48db51d18372050c8a78cfd0de63cbc8b2805723a133ee8a89097010233c4940801f00aa015c8b58cfb02860504742528d80f649fe00483c8a34f1a8c311515181021c2c2d28f28a12f002c79a5001887e40040c88ffca00310e422080d905124002677c00b037201346774cf18e3e002c0408cf10186030406d8e1102d606e40338091212e435638990eb2376454284bc43f087a384c2568e0a99e30204005871f21aa49fc66091a71b7601540dc80af19e208f41609097044d4a26121871323764742121c439087e10f42208e131c16385c0c88071048549fe02a9078a37b455c8de8152a4bb05ac3ab8759229644d488d873d235e054c0cf85231c260d443608e170896455c705925b898235fa922c4410e2647063f885f69dbf10e476c843f08823b6c76f8191048543560b581b921aa030c06080db1ad203b492c82fd238204f46bf923585a60d3a8e0c0c1018647041a751d9887e385c3608e12a3830b04169881d1afd43560dc91c123b243528ffd25d069d476604a816b00ce02448a591bb235e1c846b4813d1afe01b40c684b124b6384c2268e16a38306e48e090d5844e08fc11e872121a947060b581b900ce02443ab87592296458488d873d235e07cc16087211ad203b43ad819f02a60bf429183511c261b042f2471f80160204385821323823e1c10881b923b206f491a91ff23660bc41138d7f05821d5c0b980f10e3d47668ff822723761c1c3a091d8a3ff09048ff92211aa5470610987451f0d39de109902499db08441098e148e17002c0dc870b19da4a347234ced8e164704005808119da030c0dc92891cee4a3472f4e77a4fe06e48d9928d030606e403380911ce238ec0b9924505fa0d541a782c120aa43ac389843f088239dc7395245812208ac8a591af087e4914739527f830606e494386f3251a38c4738803d027e01ec71d83e524fd4a361209120a51701dc01d8e5ea513060c94386f300ee01fc01d8e7107de39d2943c1b9222645948a8c1f322a208aa73bc6c11ced4a161f78e7099db16940404767a3ee089a385d1c1001606e4048876719da1c2c75190e7047a08fc8bb8f56a5071dac14a4fcfa1d63f3a940c1b919df02bc11e91208e17019c076803d027e3bcc25a84b11efa3e140bb870a99db1d9c8e0800b010233b47b591b31de620741608cfd1eae33bc06180c122ee1c3c1358321069d33be6778cf0a4b305448cb822a9a170bf40a84cf180ae45dc058870f024609ac190851f1a161aaa676c767238233f46788ced001606e4033809124b23a8a93ec30123d149ee84481eaa4e743bc82a526da2b201ea934c45723f70dbc1ec51e9822647a408a51d1a3f6089a67ec23f1a0d33ee0dc80670122474411f8eb119f633f492cc0ed229e00f437986f52226459436c90ed03e64524115856502260454336830123d31d4c23886e30edd47460dc8d07044e3ac43ab9159229d470600581b9238247448f4524f844e1d5c8b09258a3a306e48e88d530482493a8e8c0e123a249960289078a3831d9c8e05097a12e1d5a92ec2890d85496e14480d90872116438981771c2549660f9925585820bc2927c2270eae45840f982c105e237b2923c59f06ca1b948a4523d8b3e10f40f652398b3e48ce1b283caa3f708f405751f58cf21b0a8f4ce470482089c3ab916103e60b048f451e59c8e472475151df82e603c48ab51d99aa647246b451d588ae03628e8c1b923fe44828e4c043013d47063908da6a36f07948dac1c50bcd469e0dc9193847e448235ec2890d7a0d5286ad0d51b75460e360828906ad439e0dc9120a05742342c54fcf88921c4a40ed05521ea3462121c28901b1002e040881d1eba)))) (q (q (ReplayFast.packedGroup 6 0x33c60b581731de5330e0dc809100ce435265fc18304f606e40b980f124b20bf41a782c11a321c74397c29b229608f411340f38df606e40488067001603cc07180df01ca36546fc8da71aa6342470882ff0e5e49641158d25033e00148a586ff235e117c05040f3801603cc6ca87e1816a390c687922f1e5d03ce37d81b90122019c0058cf11bca342470b8cbf198637e46d382ff239a4924692872f0456001407982490dfe067c3ac914b0142144488d91af10821f840aa4e179a1e385c9178f9c9c2f343c0dc9271237e385c40d922f1d61385e9178ef89bcb06e404880671bca37e417f817524e249248df822b1ad208f46bf87570eb2452c93a91610f2646bc16081fb067e17cc70b827d053537966879257037249c491781bd1d6133c637d81b90122019c0058de51a1233c46fc8d531b4e0bfc8df80950e5e08ac6bf819f0eb2452c036911b235e055421c85231c26063c26080d91c1609f42258e1699e31bec0dc8cf11d813c0e22091f09bcb1bec6f28df9237e42146bf4ec19cce47348df80ed1c76206c7184e71a00e06e48e680ed1d8d394e036922a9bcb1bec0dc92251cce0bfc1158757226a44a48438e3a9a2f05d40b98f0a9a1305d40b58f748df73cd468b8dc70df6394c6848f5d02d600ec031808f1faa461c03c86f30dea1be43de87010e7a028422f819e9a13002c7d986fb1ca637940728183035609ec6878f9101ca342414d82650dae15743554de59a2e371c37d8e5300763ecc79a8fc91a4a1bcc8c880788df7345c6e386fb0016462c7c8821b1fb11bee00580df012a345c6e38f351f661bec7ae8de51f9209ec738803f23163e42738c16b00c6023c03b86f322b2449473891511df939de0c8834e9ce301b40c680d908721eca123c50900c61ef46838523048e41ba72cc51f0d55379669286f300ee001400391cc9a4b0bfc3a491650e66004c115473385fe05d40a846fb80163cd47d98d170df61d147e446fb9b8e462c7c8803f01be0bfc37d87329a2f002c6788d169a370d5c15583209a2f394c7d98d0f245e3e42689c1b524e21d047e44cf1816a002a677c5e719ab07142b481e8845306441144019833e1cf400c47e786ca0f223c4c60101b102d60358842801702d40058ff08e73017c1db471f833e02843808738801702d40058fde8e37419c1dd4719807641da385c1f5002e0f2a378c59d0be90bb61b687a684530a2484041138ad2179a040c7190e05002e05a8f41001606e40408241044e46ec0488067016a1c7c0b587e70e26093c01c80471bda403c810843d202e0fd486d4081816a3d0405a8e5f0e3e05ac048800b00ce02d404081131bda0844114814302823b1c783818d01ea04ec25882c1096a408c82a8fcf202d08a611482ed04223c1c0c686f1018640848e8807f07ca12d480b46f184221c2a176c21105da4084944902485db08a402a821102d60244033902121ce08f405984170e36485403f902307ca12b480b42299a4634943788ec68227036c00580b51cee33ba05ac081016a044c7db8f3d1fba396466a8f6302d6344c6f28789007608a476091b31e0603c467882ec84531e241144d139cb23edc79e8f631a1e3e5c047806700a2436c7fd83f907ee3fdc9258ff89a1f09148af4cd59fba3cf40478e590e82379401d8cd51d8246cc781817301e233c40c181b900ce06a40d2855b018603147fd8ffd250e10fc37987b303da01ec36f859907b60f0c1b183d91ff133560c181b9011e019c0768229027e3c0c16984b1096a3ff47fc81770892496491182fd0fde0d441a786ad018647e2114cd1b1a2e33c4114424f8076456a114c0ed007606e4047806700ee1bcc37a911322ca1b6487690552292089c115866d0aca091493e4113816a0204005822902263cec72181b90482089c3ab916124c2425a089ce7119aa395c089814302823afc8d98f00822700ec6878d13042205ac194907700ee1bcc37a86f90e921c04876873d013e02840cf824f0a221a743c581131d7e46cc78080f1107e415c0a8411381da1d6c0898cd985420c0a66ac1b919aa00ec3f34cd599b233543788e312366084471d81411cea1c6c942807e9ce3019c7388e571bb63eb47ff8f0122d6007c9264fff827a3afc027924c9f5b39c4933899e9dbb108c0504e719ffe400401c90431f5a39c4021913904263b748d98f1ca29f46cc7185043a00200e40dc816b011e0654033813d2086354c6b48241008e089c701914b094646bc08f802b01ce090c7085043807239c402391390426436c1fc9042a27309040dc924ea12f495482a4e71a12e06e40b5808f21b639d41fb8e71247a39aa800c1b902d6023c03387e71aa6400471d916b003e03a425884b51ce639ac22487b30dbe0d94734913387f2436a800c1b90fce400484bc2131ce940060dc87e7027a38c402780f1011e019c86d8e7507f20fdc73492471cd53ffe0dc816b011e019c4cf82131ffe400473a82410086089c3ac914b23761cf48d78707033e029422f8edd23663c62800c1b904263ffc002816b1cea090489c4fff8fce39d27d6cd531afe010c8d98d688fcf09048ad4229801602d404082291e76390c79481b904821d046ca8211224108a60058067016a0204047871f1ec21d046ed821104523c0425884b51fd63f9c0bb91da8453023c0b98e5700763fa411487bd0de6) (ReplayFast.packedGroup 6 0x1bcc0dc9165044e08f413d90ff250d06760a5827b033a08348c68f2e833b052c13d918d1e5e473c0ce86f302d24a1a0cec27b0122019c8e786f30f7a4a1c76081911e9d052e1248215204a052c0b58177017205a413d81b9033a33c47c282d31c2e0d5c17e86ad0d8208ac7c4928f0eb906760a5816b02e60924106819d04f6039414d823d210a06e41278e3a84930a4c124814b02d209ec36c42938492052c149816904f647448e74249829605cc0b5816904f64a1c37991cf00ee00ec01e819d229e38ea0cec27b231a1d147ab414b8372019c0a583c7042a4094194828b0e32030440e8e750f4e00ec22e824f00f2092437986f50df24594380873d045602840ce819f0d2a117c2888d3b20e1207613d80910e261ecc8dd913504560bf470b834f0582346478e445d8e3239d43d3905108c2117438f47a781ca3e1a38cc27b053608f41278e74878f052c3d383c68c7710fc3de43c783720f1c113863b04560ca434a928b0df21cf437a87010516397c7b5803b0e3209240cf80a10a22348c83847a7829618ec13d81830db34a1c379928a8c7706e41e38227047a08ac17e827b1c2e0a6c0609287069e1bcc1608077103a00ec71d456581be449a239c06d031a03620a5c14b0de606e48b28227047a037c19ac27b0535052e13d91cf0296473c03b8005007a0a4c06f827b0372463414d8eb1047a46cc11391151df10a4e8c58f98829708548c68faa81e7027437d800b01e63d140a5829308e61bcc238833488e7390c01d847100ed0a4e04e80f300161bec0a58f45052611c610a8f508527390c01d81b9078e01dc11586f32226415419589c482973d140a58471066a1bcc8e78292866b06e4889916520aa0cd4115414b9e8a052c7948471037211cc37986f92226459439e905523c208aa239d1cf00ee3cbc01c8267236d052e0a58471841a0a4e8c58f2e8297037c7a29203210a3ba2079c09d0df6002c07980df01ca052c7338293042a40da1c3c03b07d6108c1b6c07905db46940504293a00e00ec03b86f32226425a0a5cd090372024403382ff04561d5c3ac914b078e456489a911b0e7a46bc10691290e660014076807902960a4c8dc8ef322c63c62149cf5722c63e9a0a5cea322c63b62079c0f302d205d40bb8d09229a40d2079c09d0df603cc10a814b206d091e17d829305e1052e00586fb013a03cc1068215029606e4048806705fe08ac3ab8759229646ec8ac913522361cf48d787072252091c176836d23723eaa1b6ce3b1de600ec0cf807908c23c62176c733000a03b403c8e311d4602840cf84631db1091e37d81b905fe08ac3ab9135225202740799085042a3c720a5d18b1f5503ce04e86fb03720244033800b19da049412381751a1234bc69880f31cce00ec03b86f30dea444c8b2870121da41548a4822b058219b4180814b24ea028436c8ecb0aca045423883870f4e0db42cf903681e705d46988d2f1a1206e4048806701e645bc76580ed007a01dc37986f52226459436c90ed20aa452411585650cda0c0408a84710c761bbc164424780161bec04e8ced037202440338247078e08ac34a82ff060234bc733803b00ee1bcc37a86f922261ef438090ed0e7a41548a482c10cda0bb476592751eea02840cf845f20650bb63a482ec878f02440338757229645648b091af00ee01fc8a48439008200ec1ed83c50b3239a48fd8e6a848f002c37d809d19da341c07983c71eea34c469781250516091c76589c508e63e748da882888e706e48e786f32226459482a9149045619b418082c90f360d72123c1b90122019c076803d00ee496437986f50df20c043a491130db243b439e815320aa45242b2819f08e619b412391e8878f025403681b90122019c0c0916f1d9603b401e80770de6444c3de86d9229210e41e380d9205a09f481c84c1089a40d2683c1b90122019c17f822b0eae452c8c5915922c246bc8e7807700fe452421c804107b60f142cc8f9f23f63e82176c0ed0db2054c05081150aca0f1c239838705d933b60dc8d071e160bfc115875722b2473c03b8ef9007633b2683cd1721e60b0c92a900699db462c71d40f3847a099c6838f9c813b1bec00580f3013a36540718ced1dd239dc7a04cef8c2a1b0a676ccef01c609ec0dc809100ce0a6c11e82270eae452c89a91af087233b47608f4f0322206c7948e911c8e0b044224ec1887e3d32723c34f212619342f34ced81c601ac13d818319d933be0b687411e5133b606c801d20f5206e07181ba813b06e404e80c101c603946d38e1102d6206c65fcd7f1bda46cc70b8d6905fa03b492c481b82d609ec0dc809100ce03c492c82fd069e0d541608d19211e488c3adc44123b102760dc809d103635fc6f6818d2366385c6b482fd04561d6488d875b034a369a40dc0f102e609ec0dc809100ce32fc6d3925905fa33b4723409d9036027473b8d0f1f3201446774e77a2d639ce00f9078813b1d0403381b919e20272397c72f235d391e1138d25847a0a6a052c5690b21027604e827b012206ec14d823d044e1d648a591bb0e7a46bc38391e5013e02940cf804308be3b6240dc1b90e82349405a8e4702d6206c71880ed24b20bf472f8e17831a09ec91a4de58bfe1792692c1b900ce33c405a8e3b01e209ec14d823d044e1d5c89a8d190582496469282fd1cee39ca692c0f121d1)) (q (ReplayFast.packedGroup 6 0xda41f387a787961e4690c807a8eb70194424909102611d660218065013e21143a2d1250dfd1d061ad833a8e5f19740f44719808208741f6807a8e0f15bc2f046fb80820f841e5868da43201e22d2c04d016116862a0847f09f912860c380fd02bd11c60bc82c302510c0623f85150a6613f2127c17f02bd091e0238423014506f60af8163020a13f2079c70122963f3205ad1430e45027611f91228017002c04e80b51f6606f46ed80f31ec2050c0a08ebf1e02091c10691b91f25091e2588feb1e7605ac0478067048e395c01d84b5244e3f9a123c0f509623fac79d816b011e019c25a8fe708921ef4379824700f600fc127424780aa0f8493b40f39fbe06f46ed80f301ca091c8428f00848f3cec12380e502e603c423883010b4a3f8a238cd11036206cc7c9805b10520bec92882650d1a1aaa180c2c3226d091e0de8ddb1d7e04fc78080e5210906f679d81bd1ec248bc7c980e300d6023c033881b10863afc83c80891cae04f402480531e0212c47f283f70db23fa4211912a837b3cec7f480e300d6023c033922520f6395c3a0801d0072014c7f18fe502ea108c05086ff0f7a10e493184411fd63fbc0c28718816b091c04e80b5094206f47948f4d1e82050c74881411dd246cc7a2816f09623d3c0dc8067012210fc2a887130f7a488c87591bb0f961fbc115875b20aa0cdc29741bd894202d4123809d037a002a121c57524f106f60dc806701220c0413d8243018205a40c6819108e205040de872e88e309ec04887450e5d090e180824300ce024423885a12366408c7b5902102e210fc25a87bd202e1f2c1f2884c8b4309ec033809119e216840a08f19037a3c6c3de8cc30f9601d442645a184f61d1466182151f0d11c6258830104f606e4033809119e21c1c38991bb0fe208ac17e847102820d5435686c10bee3c7a238c1b90122019c38991bb04560bf43f8827b06aa1ab436085f71f110c0612181b900ce0244684875908e204940c786fb20663dd46978d31206a10fc2a887130f7a488c87591bb0f961fbc11583010eb641548a4866d05921df425a852d205a13842d088228eb701d423546fb8372019c1e384b50db31b6421f8449208d1b66827843d209111c612187591a1206e403386fb03260f1c36c81b905fe08ac3ab913508e23bca3accd0900ce02443ad80f502760b04258875920663dd481a843f0aa21ef425a87cb23ae40b23acc1b900ce0bfc1e3822b0eae1d648b0911b0f26415419f821502aa14ac829475b9a1206e403380910df60bfc1e3875b037a03c40a082c30f2244347c2475b83721bec6848067078e1c1e38386d982823c6421e86d88e0f3e0c21e84ad1ef91bee7ba81411e151b662568f108487019c0dc87070db2450468486fb04860f1a3a2cf83087e3e12121d27104851c6613e80d884871b6425882428e0f3b1c0a18f6a8487090c76c46fb9d96050c7ba46d98db23bcc0a18e848db304fc0a08ea28943091c00584a1241e03940698183030206147a28ee91e9e3b040dc8067012205e439744a18016091c07285a501ca06e40338091241e034c0b48181030a12848198745206912860dc806705fe0f1c1158757226a06f4238c0f1058604c2121c43f1db506f678c843f1e3502d612381b9013a002c0de84711b2a369c05a8d951bda384436c8df904f605ac0dc8091236635fc07882430182496417e834f06aa0b043ad9154848709ec37d816b198206e403380910e0e354c6878dbb05360bec11e82650da6089c355914b094246bc08f802b04851c1e13d81b900ce024404a82430e5d1bee02a805b1aa6343c6dd46d982d606e403383c7087e10f47098e0b2346496a05acda702d635a409e8cbf016911c6005809d048e206c3f0922f0372019c23887210db111c691780e300d602444219079003a00e437d871904f639dc14d8cf1047a089c8a591bb235e1c1c76f91e5013e04f471d42938cf61b0a0dec00b01ca091c0dc8067052606f46ca84711c211b6672f8d0f1f310a4e005824705263d040058247052603942d28e7085270a4c36c8d9485270a4c07281b900ce1b64238c47103491d1621f872e88e305a40c181851bf211c470947199cce343c7ce46fba39a497c0768d0f1c611b6607280890352136c17d4293837238447a68ed90e8249c48194247813a3cd41498dc700c6091c7ae814302823efc75c8efd236612c47e48fd724d63d740b583c700261172123c2471f7d117e3dc83c8848f3f541498dc70016027479a806308be3ae407285a501ca3f2436c82471f211b660ba81b5078e10fc0d281851fad11c621f83c688bf039409f90851df9117604891068527002c40d8292878f024417f91668527002c04e922f1f2206d40718f351d7203b41498f5d027a3efc77e91cd1cee3f22149c00b245e3e4475c8d131e69093e8c58f9284930f9c2cf807d033b43bc0fa40b59bf249c46b4409d813a1bec05a899f01e708547f640b5813a3cec0058ddb01e63f7c13d80e31cee206c05a829b1e023afc72b823d02e603c4021913e82970fdc04240f3801602746ed86fb01e606741078fec81e702747f1800b1bb61bec071881b1d7e02d472b804301e60a6c11e809f0e0645840a5819da45e3e4a0a5c1d3036609cc1928a1d14360cac0f940f384fa179204ec6fb00160274079814b033a390c238803b00ee) (q (ReplayFast.packedGroup 6 0x12bc2668f231d7600a4036887124ea228a438c0711d423aa493188e880533aec791807100de01ac014801b23ca356c6b78d5d1ace167c43883df1aca0eec92d89670336263278ad0e503f53bfe6c0813d1ad53aee013801b023d36ae26684d310be3c8c6d58eba91d30f9c4744dab804e006c08f8dab1e2a04fc0a08ea69b5701b40358d831dfe36aa791c0cd017e06b278ac07100da3c8c78a8f5787ce08544744eff827a35b275dc06f00da01ac013801b1b963bfc09f811f1d751fd67ab87f4a4f30cc440f927786ba25ce3d1885890e325cc438819b12c549d60a081431d160f9c7414e878282050c743527187ce3b82936c2131b6549ae12c829aa4cf479442f526380de01ac74bcea91d2e08546ad4ec39d86357c10a8eb4a4c3439c8bc47178cde1c5a7cac211041a3e5292fc1ed24bb005c1e7525b80e201bc2b385bc8e5f1a9c39752598df21ed41f283c9001201e292bc5dd0bbe16e23a0c16f0e811b6e36d81f4a4a306cc0fa524f88ca49b43e75225809a4892899c0532265034606883d8a49b115c1ec524b8d9e33ba924c42d248f0dc420a52458cf61b127d9c6ed04011cd617f82410e6a054400280131f651cd639a911b23761c141128007013d48f62718156a3c705f48f150f982e643e291ac06502f61c4a918c0dd015d48ae240837f0ca1489e0bc8130880f146420385a0a37b05cc078813d2379489606d80848ebb089c3ae92158f3217d2905c3b300b616528fdc19b23f3354c34551e994b626d40878ac0a3cb223408788b0a3b720c44018584a3b3181433b86c2a3af199434251d188ee47363408650a36f17a48db51bf809e436a877c62b0c5a43ba8dcc47f09fa0efc26351b7871a17342c251b583063e728d9c40f0869468e2b385908f93170c2b185e90b0a109c3e488089e3f164c2c8805f1e3d464e2b4822f0bc54646284852509c9463e1cd83ab006d461e00f9230a2ef17ac0ec828d04ad1dce32c8772a2eb36fc7dd83e11f7945c62b383d30b7906760ce807a8f0319dc3c0516783b216328b1c6730d1d457e7cf8554a20f14748834817902e456e3ee8490a2a317c4359514f8bfa18728a1c8310ee245e28a0c2bb227f1de441d90bca273025400e8099005a07a41395137812a0264138512b8b0e449e4038774a22b0a7c15d47738ee61d4a886c8310ee21d4a47ad10d03ae077447a510d91be076449451078136025421950ff88de124a86ac09b012e145c86a50fd90c6224408788b4a1df124c874c2bb21cf1de43ef50d588f2140a859c01d005a0792397c72f04e5425e41388070b091f8622187e0a10f159c3285081803a00b40f4507b813602646f25077818e00ac09d50598cce4162837d0b310a90b2637782c8a06f1de481b5059859242f4377c6ef1075414e04d80972481413e01d8079234a20d240cc81910a9412678c8490a08f17fc31050438ca61a14418903990061ff43178586a06f20ec342503584fe071c1015033a38e40b68788128966b09e480b4b21966a2cb41c68b20a04707340e78650a04302443895017837e080a800c44306d20f3c90984049fff168c1e64ffd812611143de4ffb843a3f127fcc17d0f653fde0c4831702bd3fbe33486b29fdb03947f5c18301b13f96072818501b13f8e13b82591fbf070411d4fdd9cc6010c7644fd986be1e743cf877110664162427c84f105d3f5e20d84191c593f5617c81831fa91a3634683c89fab13440d64fcf81ba38ca7e6c791079916b6256837b0d8616b41ec4fc98076106c0504fb384823eca7dbc05b023d3ece04f918f233d3eb688d870501413eae0b980f102a13e9e13d834e9f4347742334f9f8ff620aa7cec099050203627ccc0eb01e238727cbc06521f93e4602f80369f131b443614f8581c202127c1c0ab04e13df60da823f044d3dd6225859b07953a2606b80c50406008404243bf889e0efa741ce89095a3a0a7b1c189062e0a041a740b381be02ca7aed0b10f3d3d5e83186b09ea3158c2c347d98fb2215228dc51b0d553d3e33a8f4d8da61a3a091c0f702bd0476091801f02393d1e1c184909e8b0a041ab43bf86ee0f621dac3b500460efa79ac6d30d553c7e1b883b69e370a7c3bc82b89e331f744154f118a4a14242aa4f0d8fae200c2c28635092110a6289839108513c2e23c84a4860f0cbc1834eeb8a32198c2b4840f09fa3bac2f04f07875a129277ec7c70fed3be634084c69de71a041744eeb8be214843584ee7853e0cc416443738c96164c2c8805f06e60eda76fc3ad0b293b6e20783009d971e1c85891789d8f08d48494ec18a4213fa75cc5690bc13ac6194831c9d0b146420784fc9cef15b401b4e758d46186a738c7dd107242f23f2c08f0126342423787e50fb2124a735c663217939a641890bc9ccf066c2ab4e479c8e0aea72bc56d0ad600da723c62d217938ee23c84fc9c2f11fc27f4dbb852e482a6d3c3250d5534262858d089aa746241af4d3b846a178a698c69d0c4e42f2697c2350635348e2ff86c49a2f0a841844d13a30a42f2688c7e51a1f20cc85e4d0988de13aa683c281062e45d2678c0670f6e451487587b3001e07d2676c093088e1ef2660c09501ba036265fc01f03c9210e28c850290530164058481d85fe0cfa40dc81d02e6206a40ec81d1dce05ec7a3481d82f205d40be8eea903705dc0ba8f0c8fc3) (ReplayFast.packedGroup 6 0x20c29a8c46f232142e623791910cc642e29a7c4830ca14d3632584c6a6970ca494c5349890604dc77c5347821e26a29a2c64b026e041a9a1c1372683120c083533f8a4a4a6299ec5f10c354cee36986229e6b196c79a5339804607a299bc6d70abd42e685c86849ce339c424c50a7a14e1a2a427c84f21794cd61978c3ea2cf459c82e4d539aa64172999c3b103c61652998c83322fd4cbe85882baa65b194c32b8be2a65705fc06c5329821e26ca993c64526414c9634887fd106245fa48dc85b12354c8e41886849147216c45150e78932439c15f53218ace46e298fc4930c720aea98ec6910cc6344a8c2d1850d154c6e3318667173916b625985ac84930854124445d82ea11721e3c175078d476e2e091daa4e302343d947c9871a1f227fcc0671ff11d6e0bd875aa437110490d4045808a49c2702c3e71c0948f60bb923ca36714648d951d18cbe47427ffc44b1ffd3fb613d8feca6331b5c311484b82fa212a424c0691091211e01d8846a5ff072497f52df83164b7a95ec18b25794b3e06f92cea62f0cc440f53158322460a3f2c50b0fc921160328844a3b31b3c8ec53138b461b6a68bc08f0122345a988c45905060362987c691104d4c36324831aa617077412a5309837e0802983c5c503b217ac7a8530584f2081a981c8030e994c06018801f03d14bfe1668204a5fb06fc10247a780220f220fbc7a703ed4bee32685bca5f315a42c952f78282480a97ad0f100f11b6e3d386daa5e711640c886c10a954bc60dc81faa5df150c70b52ed8da21b1a975c50b0a262ac2974c3e5207d4b9e33f85670b712c7e1c8838f163d4b960d981f28b4b036c2d252e388f213fa091c18b02454b8602583e90b020e5a149c35505260d3a96fc45109f2152a96ec573081a178296dd2db25ba28c40ed8a42a5bb075c0ec8a5aa5b7285451481dd142d4b660118118a5af19f42dc52d5837e0822969c23504d94b4613c8202a59f0974966c059015d4b2e1b2843d048e1c0c964d14507914b1e2f48584a3b719942b191db0d094b162d181f4a587147c2524d6b8a1611bc248485b90b60bec26692671ad54b06358906521791c7e021871ea52706cc94952bf8dd61a2a7cfcf9f0aad4af627c8160a57705b47cb52b983ca165295bc2c11ec54ad636786aaa4b71fec3d0485b80d6216c92d8dee90b7216c1f383e5204d4ace0b692b181d6455a957c171033d3b3e0bd915685db0bb403b485b9d9e216a820c24b013d40fe81f83eb07da413281fd03f07de410242dc85b255e01c47c083ef1efd4abe42d8d6b0286217a944c5190865216e038806b1ad63b3c6d2885b0a9a01ac038806d1afa05b4075813d22ae44d486cc73b033d216e035807100da35f46b58ecf1b4a05b4075813d22ae44d439d8e0d033e154442d4f5780860282767c0cd017e0692040c04301013aee32584a49ad73aec76792891ad5368e6d18da907ba3692702c3e31c0935ae0358f571ad53b3e76783ed21b201c49448ed6a55b19f426352718496028a767c0711d7643649448ecea1b33aec1f083e725123b42808c52d0fe61c9275dc027003643648088ebb24e201ac6b550119d7601ac1f283e31add3aee0388ebb20214aae20b8468a5531c543e98468a54f1de415f52a58c9e192426352a38d0a433415d52a184224a7e3de8f970de6001403b51a5a34a473a94ec1b903d94a6e893858ca533213c8bf5297883a0ffa949c20b03d943fe28590fea27f44fc8bc4f799eda0f947b44f779eee0f947bc4ebb89463aea947c62d0575459e4188771222940460358d671daa0fbc76b4f238f6a451484787b3001a455a702c3df1c093c3e8a283ce9e0f159c2c94ef18ac61612750c3e120893a0e3b882be90f705b470d487787c24042432c26503c9216e8b383eb10b60f6c014807100da219443b8f23251e3c3c0a08f7690f31974355487790ca459c42d80cd017e01b443c81a710ed21e60a181411d0521de038806d1de204fc7504873a3b61a2a432d16707d60fbc42d846307b600a4038887b10e61a2c4188837105e200c408906310ca21e443b487d88ee147c7834879a0820eb426e486590ca21e494985f10c0a21f494ac6630d61219633285630b5616241068864a52701c403792918cfa15bc2df51e5881e17828b3c07110b601ac06680bf22ce069c6d2516787b600a4038885b00d613740368d7d08c6383c1f48e01251e359c09e887b10e617341d6887690b71184014806b07c60f941ee8e0707b647949478d6f01d63c8c8b3816d027a216a947c4a309b94a3619790cea51744440a95289804e006c08c528786d20ffa942c83125031dc415c527d83b61d4a93ad1430d1523a606680bf035a23a2040c0a10102045242dc85b1f2d498e6d58deaa4b701c40358deb07c637ca3d3c017000e1e9a8f2c07100da01ac6c283e31af9459e038806b1b5a0f8c6d250e58bd6459a806c5870c5e20827abc0711eae0f941f58ece9eaf01c40358d6707ba3592474c06d00d623a2776c5090d6936ae1f283eb201935de08784989ab743848e74d3d853e34f237dc3650df5263689382b891d321c44748d6100da01ac4b3c13d1aed23a6036887100d6367a438c8710282050c73f48719d3604fc777402990be134c6d58f23099a12bc038806f00da00a44388143027e3bc477b8f571dd921c642f84d31b56))))) (q (q (q (ReplayFast.packedGroup 6 0xcdc60754ad88c6155aa55c217041636faa54cdf31fe608447e2503da31e400e3408483055e19427c6d003207a0d6c7c64af78b8e2bdaa53c52126615296150935aa9470cbc18154a1865627ca6f0cfb51f2a3782a4fc05d023d5276198832f1809526e09c8ef8a93303e407d8650a92f031406a81aca91b52347da82151bc112062408380a17f1d4c19790bea92b0a8414f8c00a92744348bf50c1a1824da21e3c1b9078d524603680cd06aa0b92a47c53b0272131aa46c213043a36faa45c1f1171d4cc69989294a9131afc328540183ba5002a43c2b7092d521633e85baa5374a6c15c542983ba50a2a41c0c301820d5aa40c2fb05d551fe13d8356a8fb0cc41ae46c587221b123b1c76304ad25ce4b986b2a75314849d446c5871e319a1a3c3470c1a1b12a12d4250b0d51ee1ce84a4a8e317aca384eb18fa61cfa273c46f106220bc3f190631d62139a427c663109d51c632a81dd1042201485882bf0572042431b9471094951268ca8464a7a3143c32a94490ffa4f442c09358a8f34eac60754738d9e51caa3bc6cf0d8951d636792449cd3199c73454738c0a186a9e4c391071e318a650d3c919412bc60ee8af0993f143c2848c9e95e32bc45ad482b821e20aaa38c3830b151fd63fa8554a8df4c5c860d0c127551d8e3b1880a98d7143c2848c6a937f07644df546d871e35aaa35d0c523ab3d7415d4efd80e24752213cefd084d51a602a811ea8cf164402f81e4a8cb42f483286b2a8c712049bb531d8ca64c72a30c4810ca143a608790e921fd3e7e2318f9ea8bf0e0c6b5545da31e1642a2dc2d106353d161908f45063951462b39450a8b3043c87f54578c16186aa2ac2870401514e2b38594a8a30f4c96b544f8a421b1a854d0a9217951360108035076d421e32e9086a89731842888c6ca89334c43bc82b90c6618b46895447853e199c1635445851a0d72a21d4390635510633186670cca306a8c2c653230950fe18e831f013250e2a1ec09701320c7aa1dc47726ed50e615882b3006d422e32c908a9a6320ec69854378636176c32854358cba4ad2a19c663228149de93b86b2a863075c15c542fa1120792a16c1d7275550ae333938ca7a31a4c9e853af8d9a4eba997d32f0c4e18cc8a05429a2fe509e83588310c6e4a02a12c62d13194d4e9a9868a9e3717ac78d54239eca3dce7b986af1edd50860ee81db15d9507e29293169e37077478d541d83ba076c577541b81be02baa0ccad70a122b3aa0bc5cf15fd505652c850914ad4cbe329932ea827194c689541188c6154aa07ca930a122a52a06c67f06ad1a1e3298686a817193418d540985564742a03c5cf145d501602e83b8a65f4e34410862d265d326633186651931500e0cd89b89677075c59d5401a2560afa9ffc2ab06820c6a9fecab90a222b5a9fdc33120ba4dcc417854f20c6207a9fccad30a222ad29fbc511151d4fd656c851115754fce52c851114a54fc628b847927df017c02d84a49d63433c0a48eb09e37196478d53ed8cb60aac33a8650a7d719643fe53e5a7ca2af2375c6eb0d094fa6854917ea7cf0aac19153e58a122afa69ec3311a794f8e2f587fca2b7456c4044ae983ba076c5744c918a16144c64853e18a16144c5e853df8066346a9eec7f10f6d4f6e0878492a7b30e3c24853d78dae186a9eac8050f3d4f4e2858ad0a7a311bc8244e69853e208c73453cf87223c329e6c62d05714f2e285850f15914f26285850f19554f1e08790eea78b192432685b89a37058468d831ea78743a424c53c190261eda578c1db15e14efe2878a6e901b203441751738ac619948b9466d853e19b43714b998cca2e627acc5d11eb139de2cb8593076239da865c32921954ef63d193bba5720d829dcc5f1275946b68d686229f3f066c7cf53b78b963aa2843c681210d412632b9048a76b043c4d55285a50a41729d9c50f15294ec62878a588e571f7c3958146a75f19bc36153ad8516187a9d5c29f05714a9e953869ca63f1b4c30d482b90561f7434e8779263d0dfe01a802306fd4ea60ca93369e373c6c34e52b98516188a1bfc37f06e24ae29d3d3a5155e144455f53a58a26143c55953a380ae02c29d0cdbb0c454e7e2c881e8a73b19949c65397853e4e5a9cdc331218d4e66404880b0ef21f749cc82bca6bb0a2c13651d78b82475a877d0ef26b94e6631c8496a72f074c15c539588a618829c9c48702ba13fa9c8c1db1ea11f2623187c88c631ddc3bc87dd0d3a18c424b538f8d22198c9c6c6591a25346e0b08d1aa61b4c34363538ba1264e2618d818902c14e1e8468586a50b0a7c9425385851218829c1c0ad04e14e0668b8896a6ff19f43284b3f8ba6171c59f537d84b618829bdc6911f3d4de606a8356a6ef19e43284d0f8f0e198c68753758ca619545f9496390b6258a9b9c3311aa54dc60c48354a4b7496c1b0536f8066008c08f536d8cb61b5435551aba35642f29b5c2fb19e94da633583310d654d9e6dd86208b7f19f42df50bfa17e336285bc32f22fe42dc66c53658fba2022866d179219a45fa149c0d505254d8e1bf83710b214d460e781c10b2534463318d1126a14cc69988854a6c34304359535f830e03f40b0535da17a20c43b887d7263d4d6e942868aa6b320c4345528f8ffa208441890b1251e1a1278ccf19092d4d5e3b782b8a6ab043c4dd53539d06) (ReplayFast.packedGroup 6 0x1ea2ad8c179256156be2b19096ab5b0704a9c517d8cba197c8be55ab958a043c52f55a9aa2a186aad3c65b1555569633f82eeab4715bc2f1549383b6524aad0c5ff0d9a186aacfd549260a1872acec17f2411566e195905706ba4d76111935cab33526401b55979086565609184fcab270774a1253239e1a4c8aac8c60f0b713b4e0108ed285b70b6c100558f83b65092a84d509006d545622c9514ab1b19e42a486c6ab170cdc33385c92a4a1bbc8bf431d83160c72ac4c47f298d54960f89524ab0f0ef426a83b8834315440d04fb389563eca147d56d042e0a3aa14c6630bd650a2ac2c65f0a2e1aaaac1c5252529560632c8a5eaaff14540b054f18d5209c295ec235063e0c6c3268103257a179a84ac56f29e1317e125909481f703dc07d84fe984317f43834c0d98be308419b8c0ca627112c989557d82de1c52abdcb41160207745774b6183ae07645f94b4b96962e5c0eb8b609697076c0ec8b4aaadb00fcab65579807e01e2abbc20704060b5c376557581e2054a11bc613046e178a811d023047555ce22884f9248d06f60c48317037955c62289246aadf137c0b051cba0461cb2147d1cb051d55b610b8076aad708542cf86daaad30da422183caaacf00ec03c555f803e557aab2c2a70609558e0c5815e9cf739ec0a08d589c7f02440478e3eaac3163caa250e3a1c60a52aafc03307711eb63d68708a73f01449cf555d95aa26dc0cd8a98aab72ab45528525154555660e3827f0401555e027811eaaab33c41e595538022005c0f65551953a2b640cd89baaa9f166c1e793dda7ba17d22a9c44d0882154a2d5c5c10b5555362078842aa97145429b84feaa930a1c10354278a2e4bbaa12d4270c525092a13d4270d094b5614392d49cd319647344b698ea62da2aa3c43b08cd551602f81eaa087195482186290c4e4e1a40cc81921854ef69de87deaa871cac24c554188a21052a9fc56f0b7554f69ca86010bc154ee20984fcaa73017ca6641178cd6045a837c66b20de207a8f5c06323d5540601e80ed02a6540403c52e188324b82a9bc17b256154d62218369079154ce076816b02a5073e11d81cf0bc154c60bd81308e8b3d5c3a28844aa5f15a42f15529aa521e72a8fc5ff0bc54b8e28b92e2a89f513c2aa48e98652513a449c56f1a7521be28790ee90bf0a84a19401baa3e009c00d868310be21bc4b1868109960bd408f88e890bf22fc449819b10bd226e19595269127226c33090bd10761e8c1af83290a4248fc46a83310d02224aa96c5110ff9226e44d86810cf2198485e882f20c6224c98b88d4aa570ff42f055298f0a549e1508304aa4b0a9c1635523829220b2a90c3a90b21423684692c6a3034604868551f8ce62332a8ec13f027a36b2a8dc64d05dd34be1928d2ea7cb34ec11a940aa5cb16d4a3246e583661b9497250418086410292cc43d24b120760ba881ca56704f495946d98a421b621a3c6cf068d4f2e9e593e4a5a70c949694bdb8a2a2f6a61cc69118714dd632c93749ab7019c6ad513180ca44c2791c0651e4554661f5804100f11a360a0925907ca423c0958015000a1a32864c05121914f8e32a93e2a073195481c55178a1a2082925c04f010914f629e924aaa2b09f47f251d5a3aa52f2a89c525103d544602990daaa1f025404d8434aa1b025c04d8502aa1704dc1755509a9224d3a4a8c2ff09c62542304c6090c3d541e3238649020d54162b583a10b21540e2cb85930ad60edaa80d1110de953fe2d98650a9fb11bc24b49e5865e2792a25c19106a9318ea25850f0a26318aa7dc67f0b7953e62b681e10b2551862b68592a7c31a04a305361865e4d843a942d985b219426b0c60329b618825edc5331c2d259e9f08bdb0a1a2f3a438c8711b3e259c6b054f785425392a7ac3ad086d52760eb949c98731a4c34a8c38a9e70e8423d84a4a9e317f42f14bfda9be2ff2a77c22319b153b604b8099064153ae197949c920b0ca4a22486b90d6236c03a8904a99b026ca6654e98a964b7c18ec1910639539e351861c96bb0cc41978b5ca9cb0cbc18254e3817a032414d54e185f60b9a5a3c5d30b8e2d1aa6fd491239b11fc8e654dda4861402a68c0d729a1536e13b827d0bc553662b48f070bfa3f8c2f154d784ee08eaa57c5690b2652bca6ac05f0b21534e1468220a9a3031414d4edd808e3b72a33c64d0386519aa67c18701fa04ea65fc031197d53361b88036a64b194c99247978bee1e643cb54cb801a1ef236cc4450db153262929330a98f0df420a54c58f0a208c2708304a65b196499654c3850a080aa60c45507b152fe3358ee6a97b0cbc1af549da88a3d743a94f9f8ad23ae42f381c129653e56205842e9ef33de46cf4117a756045c77342c98cc60b247354b3d96522cf42318b30981f19fca48865097f752746074b2b865e2fea589cc890b922caa587cb0d16260cac58e4b078a223e7a582cb0f160a2c1a6f0cde11b6a3e547c754bb851a094210fc1d7043d32860eb8752993f327c65054b985d6040432854b787c60fbc6f554b5894e12bc844534f8d024d3aa59c5e70c0608eaa57c5690bce46c42c94d138ca651046895491855a52ba067c06f019e5242a58c2cf0ca152ae25b84ab0ca13786a558de0a95f0abc01b4b0f86620cdc5875465850e080a960c66328c94a8633192c09847019c9504c0f9846)) (q (ReplayFast.packedGroup 6 0x373c0da824503da370440e878f044907b635682d30d8235cc16d8dca83d7032400e8099005a025c4c8895d12d2080c47b81e9125a076c3a98d891b6236bc3b882ff042633f2079c0250192031c07981eb133625741aa8969065e032400e802d040623dc0f48dc1041e36da0f5c0f3004a36e42cf81eb0b8a0324063802d06aa080c47e88e511ce37020f5c0c9018e00b44cb895b06aa259419782031b8103ce00580251b72032400e8099005a025c155909303d603cc2cf81ed121e23d41018dae83db36e42cf801d005a07ac01285c5019200b410188df11b607746d740f3803a00b404c80970556424c0f580c9017a2644496891103ba080c47b829b24da36ba005c0251b7241ec33b859f13320ffc4cd89410cd60324016820900d2031c04d80950116026404b85f1034e002c326844306ae0c8c4b4895d06624da44b98d511b1e375442c816b03721e8c8d780f3288a07b233bc0c9005a08240638099012e36f46c581a70c9a0d5c6e0832305fe251449b833112c10ffe2cf809b005e007426984cd12ee0eec1ef8e031c12110c1b4954e85b7025c6c581730136371c1b48443005e007427185310fda1fac8a287bf07920ffc1ed83df082e0ee46e141a7813602642f340258192031c33b81a7281a00944978849024a4d342de81a70cee57a47a68677004a24bc4c9899d131223e42e889792b0e263c2928df0804b026c04b95e50cee069c4a380cb0192031c01280bd0136025c92195c30d5213bc33e80c9018e0b6c32694ed06a90b6e064802d0b7a0b6c32849478136025c28a85030c8e192c2de95e92b0e1b5c347899311f217444bc48498b3236e442484b1125e435426f809b1afe0da422180951a8600bc00e809708fe0f3c42187b1077a1efc94b8d7a925f19dc6dc80cb018e00bc00e854b12ae132426783bb1c0a25e2424c1a70cee026c04c8097109236346ed8d751bbe138c4a348499092069c063802b125e04ec04d82d31bd924be33b81a71b7224bc4a3c0c9018e0d5c04d80970cfe0b4c17094fb0c9614147a68988925f0da422185990192031c04b83cf0f6e43ac1ab82c105c24bc46c584e31b9521266dc88491b05245e25183ba9093026c6bf8369012e35c422484e30b3210142248f0f0f81069e33b85991b72026c0458097125e245c83b81a7103621246c18d7f08920da44a38d808f871f0c88d8154928f01a48a344d7a28a0f2a0d3c91720ee135c065802f018e026c04a801d0132025c4ab90d5128e069c6a58ddb12d6490c28c84d3077a257c6ee496b8132026c6ed80951a9600bc00e84db077625ac6eb41a792ae43542cc809b012a00bc00e809705fe35146ca81a709b60eec6c8896b886238146ce41a7812e026c6ca8369088601a406380bd0116069c1e78d870f7255f24a3c95721aa032c01780c7004a026c00e809712d6490c354851909a650fc1de8e05128d25ae86a809b005e007404c809709b614541dd85030c9e3814191894692af032c06384d10a95212648b907709ae166404c8097109236646ef82ff12ae026c709836908860f3a424c599013600bc00e8099012e11244248d951bb60bfc4b583cf079a0d941ed8e031af313341dd496b812e026c6ca89578f6244447d548498b3221248a2844902f201a404587b289af166404d80971bf2363c26b8d7912ae37f226bc09b1bf202546a8802f003a25ac26d84d7077638146fa84311b3b10744b6496b813637e404a8d51019600bc063801d012e490c2a5851921aa134c1de8dfb12bf381420d896c92af05cc07884e310924a2c3d849438ce23d3248bc6711e9a025c04c93e7018e02f400e802d03d2250c4b588e712b623944368917128a17440ed894709b6255c0d6819b1b39239e00e802d03d2026404b832f12ca24644af88e692d7007401681e90132025c4cb896111fa24cc4afc1db12d5250e00e802d03d2220c04c8dd5012a35446db82450582031c015801d041e08646e08de305aa483c6bc8da10eb204646b1492f9286025c04c93e712be264c00e802d11f25644497494385e619dc4ce892f1326007404c802d012e250c9f3895f11f256460f481db1b6e25ae6c482ff1b61250e4a1896b0662379a6e8c099012e0c9418f424b9a9636c41258dd08cef19dc2b79590abd3032406382d106ad36e600e802d03d236e444888c703b6220aaf3c9930b8a23e2ac3c02f003a441cac383faabcb11fc28255e38d521a8c1d284370b2e462c3114edf8d4617fc9be951e9d77147c1d68ebb1dbd5786541850f14fd558e01984851086558c27e55df864a097413d832103120362aeecac50a1e2b5aaedc69b2b1f173cac755d98a1e2b02aebca810a1629faaeaca810a122a0a118c3252ba608c4a2155d3806e0574a1f55d18a222a0aae7c569006608d41598d3b0226424c229815d0829573604c809b0225572e11a832525a6572613980df0161571e2b681e11dbd57162a191f492e70cbc4b994bcaa530cbca9494bc9a73331c69c8d3eab6f0fb41f783e71a6656dc69b55c38d4a490c04b80d89a730f9469c55c190064a0431b8588ab7f17a4a12412d81d604b2adecadf03b628ba81bc667206e4eaaa10c2f31a552d5e216882895f72bec5f681d916ad2ceea108b3b171156ee0ed8a26ab7318dc15c5219a43254d2ac9c5eb2b2556de02f917cab6b02ac13a55b3a21e) (q (ReplayFast.packedGroup 6 0x214c3eb8d6b18ea31ac24c810f1785126e50189fb140e27f433486b10fb235aa176c6d30c361cd401786d30c361804311806d0cb6127c28c84ef076a19cc2a292f90ad219446dd946682371b4c31187eb0e661b4c30d91ad0c4617f4256811b0fd60bb424d83e707c61d140c8818b1bf6365c26685051b92167c16190f90e461c9487587b925e207ec6ee80170bba0f3c2218e108e8b1b4c30d85fd095a046c176849b07c60f9c31187eb005e18048d6806d2b42196c26680d91b76141406f8dc90b3e1344424854b00be137c97c9001076a103c70842ed896212b408d82ed07ce0f8c6c042ed896212b408d82ed07ca361224dc06d0da6186c30091ad0c4612b408d87eb005e3f9417683e51b5a568432d849b1bfe08a40c8829901be520c2668d550582212402f805d25f235bc1da84170e89126e369861b0bfa12b408d82ed07ca1fac31191ad0e920b0c6e6849b1be51d26256811b05da0f946f986d30c46186c2fe84ad023601b430091ad0fd600bc7f282ed07ca36b40b6843d00d2568432d849b1b9a48046cd818b099a03646dd80df1aaa2124046805d0f6635bc89a884485db01b4369861b0c0246b431185fd0fd600bc7f28e191f16409c1769083045205a40c7818b20763c847a981410e92346484786f90e0a39e48c68faf239e126c7ed4705828200ec3828d25013d1d2616082c32b3e3f6a382c0f10e061bfc38291350e921cf468c91e102a10bb636986230c3617f4813806d0c0246b43f5802f1fca3e2cad0865b01820a6406f84cd093639e44248fdb0076017c02e92f91f5e3b841da820d0286105c17647eb895a046c3f58e05103641141f08e1890370f941ee8e068237046c03686d30c3618048d686230fd6383c81f802f0bfa568440d8dbb203a133401780d901be39bc7f28f811c1e0a2c290865b09363f4c424805f00ba12c497c8fa51dae3c5c1da820d2a3a105c4e289d124f21d12424c84925f252d40f24849876a0eec1b8907f2512152a017c01d005e57346bc481b823641343f58e0f207e1b4c30d85fd235a188c0c78191030a062c78b8f4b203a126c40d8fd28937196c282849b2aed206e0b490311f020504078808f058644a4898913508c243623f5c6d302aa188a08dc6d30c46055408d473381c61566029808482ab038c044411b8da6186c30091ad0c4603442fe95a1023638341f48e010ab213442a592f3031e062c2668df71afa364c28280f11b8a0554161843b21f2382c38e85dd22221ccc6ec45598da65684311861b235a18042fe8e0d00da3f946d285590e6a13e40c58dbb2106037c26684330f8752bc1da4735a482103c2ec84cd0e2f3c7c1da4559893e156439a85051c16371421d815509be146427983b51b264be4089816b00be3f8c1db82fd06c61f0c20241558a964bcc0c7818b1bee35f49008d92823701b4369861b0c0246b431180d11fca17f4ad0865b207e0fbc7bf87170d56127c2ac85051fa2085408d854b25e605a40c7902f25ee3c4a08dc73509be146427990a1076a3d2497c811302d6017c8c58fe31cda0bf401d81550e62456403b814302363b5239ac42b09e255c238bc3ef207e1334354806d0da6186c30091ad0c4603447f28f7f0bfa14147e88717076a105c39a8fa310360eec1ba83710866179c13187ea9037017402c8ed51cda050c8d28f568fd70ed41dd8371283610ca39ac05f04ca0eec01a95448e2f1b4c32d92f900be1c5c311886525f11c5ea5a92f88a0b2cd497c85050412008401a83ba8a0b196c33a868f04064bfc010871a80db1344ad0801b0052148445f807100da216c4bd8525098e11fc4b840d1ab9a034222ec6cf0c350ffe23b937e85971e8c8cd426f8136026404b831f06461aa43278502848b22d4289850f115a441c46140d18016231c2e788828197147c1d6950e805b0a84874400b80162342012c0cb018e026c04b94dc8017002c017802b003a00b401284d301a1009626686711e9a1fac00e802b023643f44448849017a021406381ab0016032404d809705e2009414d824b096a12a425691d90a0a0d54122826f0136025c74e8ea71d1a2544751426f8192031c1aa80bd0356025caa8826f1d1e227c38b832f10d909be1ff8898848b026c04b8d691ab2355c6b68d63088a0194078845c804b0bc43f5801d0056046c87e8889109202f4042800b0136025404c802d012e00940f281e929e2490425a84a9095a421c14e82cb059a21a440d81eb1ab2357c6b187351a8107ae10a821d1d69009600e80bd010a025404c826f004a21ac12281ea9113031c05e81ab01323a64431889f0336230a012c099012a09bc012888890d3237c43488ef21d223ca424c3d30015091612282411d551fae26888d08f1f00ec2eb807b102a1bf238bc0730e2e04fc0a18ee28e2f39ec74646778542475216dc3e7207d002e00582db11a10ffe1ff82ff0ced0ffe04c8e9907fe39f233bce9d1d020ffe0a0886285b7220c431807509a6229a125c099012e0aac8494025812a026412580251a8e08fc6a64025848209146d9400bab9a009400541ed8c924bea0f5c09501323894710823f1c4d03ce71085811c59009605e801d20f1002e04c8097001603cc012834527cd0096079800b004a36e40f595e70b36167c35682c10192025400e8099005a025c38b820303d236bc6de8d8b1a92) (ReplayFast.packedGroup 6 0x307a2d5c5630b551f6619287d8908f1cd45074767898a19422add4911de510764d08a3d021e28c21dec6cf2b19097612e8ed9083a38ca12ec423083238c2090c2ff04550136090886d0ab6097402686a50cba197c6748ce3245e33d4041872110ca211c6958d27086e16042118c8d1412043c5ea425d915a197caab404d824222b432f825d0582229caab865b04ba0b041798ce3047a01346688121114e1d9c1de8ce48ecf47243818759a26a4aca026c25d058204844538299009a220a12ec25d02421a7c14c829711060084101872f8bfa186a12ec25d0ab6341212ec25d024221b212ec25d077b0654352869f0962156c3909133108e34a42af8cd11a4e10dc21185511565097612e865b05f60ef2384c02307b10ef609088ad0c7a190c32f823d05d6229c6688ce50eb2555c671425d824218f4321825d0ab60bac1de88a68ab7196c17d43bd87ee489212ec2670cb60bec31e863f0b7a190c175886b118e33d41078b0a8243196c17d825d024222b432f82990e1251a446d908519ca06a409f8d270a9a156c694843f0e5e1bcc3e592ab07791cbe694817b224a4ac2384c65f115a0974a348ce911b6050c4728120877b197432f95792a320f6c1da8d1e84bb2124090803f0cb608f417d8865013e1c0c8ac807b043634aa090c8490242219412e812111f20964397865d21021d9c4568299052e08f41de87090846211e32d88468e13196c32f904f106a1c2417d8fb710d10ef632e865b0cbe017c1de8417209e20d438482fb293e21a646d87d3027e119c67284391ca50976424812104ba336a432c65b05f6334212ec25d11f1211e17d8d1e84bb00ec12c823d212a2cd46868d3f1a2a06e410a822723ee01ea090c267108e048412e83db07d621a467b425d824201c4423826704ba33cc04880950ece018c456865f052e51a466f803d11fa115ca8a8d03198234044328169087e4382090c84704ce01cc456829919f20f94681812107f61974ad38aa70b9e287a090c3e5087a099c02c88290cbe105c23381210f9e337c8ac803d10c923d623387cd11e71efc200484784ce33fa3b3c84911ea22b411e891111f21d9c675884719a51d9e32d88f30cba017c0f481b10cbe096439783bd082e22b411e88f71f6e413c6678cc9007a1d9c03c48f591ea244613388f98cb64daa47ac8f500820e0c45686a50cbe10dc47c8cdb199a0fac12c88f70e5e01e437e87d3109a337447e8459121e335c20a84df09f2332c0b595011f6e3322487c4192a8d23f631f85e291f322b411e88490cb64dac423c84711ef197c0a18fb711b523d632d88f385f633a2477c6af18d1239e10a920c915b22b432f811c915b22b432d82fb0cba4c0467a88db11cb197432f91e91346237e0ed899e915b22b432d82fb11b60a6409f814319ca421467448db8cb60bec67148c78cb60bcc690859f1a0922b614c801f1105229e32d82f31971222639e92ae910741e443648658cb601ec10d936a90af4654233484985320f6c424888310ae34fc6998d3707ce156466248579112215c441884907b61a9432e86a70d3e197c30d8cc51a6656dc1da886910c9226617d8ef29113212469f48839092220c1f68d3e9107212442b8cc490db196c17d8cb890d7196ca10472f806a008c397485787b60552424c3db10920fa41f58155198d21261ed8849244a215c4348d3507de32ea434c05922f9215e69c83e307de32f2424c69f0c360f6c352865d0d4e197c42b83b51092219621985dd04e5215e1ed8d3507de055465d48498d4a197432f83b500be10cc1b883ba8ce319c42fe953e908b3e5c791801507911fae3f58f9b1f8a08346f947eb8fd608541078db48fd73e3c10d8dbe8fb3424c0c4831a8f8726dc561810f14b91d26a4694a88e8b27944f34735a6aa2982358d46703cd13be277899e8a0b0cbc1988c0089e7143c51144ef944e066c50e449b8a96009406c42ed8cb655da0f5cec303d635bc1088ebc8597040c0af41eb83d6084c6ae411b86622caa036caf515d22c62017c5ed04a9002e268811b0a42133400595a1155a2a8455286d30c3617f42f8862318d626ac145802f0d6219a42778c4a805f214c3eb8aa328b22942005c4cd005e029408d86d30c3617f42f885212b421a0c8558c6300da002c4bb897d12de25d44b68669072217a43588f0d10a501b608d84cd005e42ac63185450da6188c339868f02aa12c425380a50c3617f4300828b235a148403695a10cb603646dd80df2aee0bb417881e705961aa492085d908264fb4a6f80610212141424d8c4716de2c546228c4909e62eba282c9fb13aa271c4fc8a0113b613ce0eb839121cd126e631849b09de318c6368b2318f62f140eb93c921cd13be0cd925b0aa9126e5bc8b7516ce2d3c0cd867685971b4c32d86ab09e2047416580610c9a15cc2ba8107006d0bb696f84f31e6a0bb4178951b05950bb618590d68597196c32893ed055a52ca017c6d30c3618048d6862300da568401782cb0316133406c8dbb01be134496f854b25121f0a165c4d10da6186c8d686230706046c2fe85f105161484ad082ed0ce645b4979818f099a141424d82cb0e6a1ac442b84ef0ff631b463585550336311a165c2cb0e6b32046398c79193e35ac3eb87f70aaa066c62742cb8cd219ac6378c77182635ac17782ab0fbe312c1658c2689df)))) (q (q (ReplayFast.packedGroup 6 0x3c40e5814100ea38e470f84bf02fe06140df90171f3238d497285991c5e54c422481f891f703040698201004206fc83c84bf1a8120768ab81891f31049640e80c103fa049471b89991c4e08649328e20903b03040698997040503c671b8d4101a6086c10e8e211c52389c984901705aa0b4470d80f11c3e42d412c9094825f034c1018e3725ca38bc10082c10b3205a4060881d1a820f9c47d8e35089225d470d812f079923ee0c78191030a386c0788e1e903b38dc83c913300a2514c07989ca897f388410d8e3683f31c943dc83cc839738dc714895b0be2034c0fc8e23097e386c16a8201040e072c25a92d683f3167410a816903f2386c0ce83e70e1b12d471741f98282387c0c281831c6a38ac16181f90e961e6487d44bf8282387c03281831c56061471a86af089a05fc70e808f02d2034c91187150f261e642fc8599040e40d4160881d1c49127616080d30402072c10385f112f24b5a147c0111c4a0f3c2cc9034824338dc078cd4101a603c471c828f0242086c7109309166a2c6416085991c5e0f9c25f8e350316387424e8725211e1ee437c8079001220f47194121851e03c471c8d411c5605a406980630e1a0b0486e8e21007e5524100955900ee16d40d88e250de6456471789d522ca112471a818b02423872386cd4102d21c34710803f164601da386c0f11c72350458c8e2f07ce12fc03f8e350de6062c892849d1c390a3e0788e391a8238ac0b480d31c4e0d6c10e828f05824a0c89e428f9a820874715835b2612388401f828f047e389438680871c5e16642ee87e11c6103c66a08e2b02d2034c0788e1d031638d435788fb1c4e08745c091c505821da498491592ada388247dcd4101e238740c58e35089a05a406980cd018e018c66488fb0436388471481bf261212fc59a82c105ae0b3471785b10ca204144ce8e2d238e40cca6586f291f738d422688fb058243747109099178b55640488e2491f738ac71a86af089a17c40b4913d0fe243ec2cc86c9166a23ec84c8e2097030d6c10e923b06792c6606985b5202d12fe2248b1881e305a46a0808f097e38bc2cd844b07ce1b84078821b037e388225fc195024a05240c98cc9097e35044ad80f181e2023c0b480d322312de616082008de301c406880d91f3a0a1413d8e251c461bc47134b75842a10e422a844f0bf238d47198e3107de251c294846a83ef0f9c10a859f03ed266607182790406266483c412f8f6a423c09749998cfe386c0258e1f16ba38dc01c805100a603cc7168e371c660fa403280e301120fdc717843d06ca26643d891450f5627541cb8e2524ae09724bdc07b0436388471482d521b9204e21d83670801012e025897b1c5e38dc9108e21102638ca4bdc0e107ee0222041ce230106389c71b8213009738dc0708089244238cc1fb8e21009638ba041ce3701c2022471983f7010638ba025c04b12f52db61ed83ed07b20dbc7164b679c7211042cc84b51c3601940bc81fb1c4609fc71290210fe217e43578b5e83f705e403282c316ca1ecc8aa9161002607ea5b2c00d001e3c52373c59907b60f4c71780690dcd2d7e2568e3496bb05b40b78e1b05c238aa595ce33087a10fc4a88e2e964743c48804b198d1a38ca58ac14115eb04ec70d4a0f847e44b48cf4971850a3324018810312e219449a7867d041125c601882850b5e25c410449fd879a27ee1f38e3693f30a2c0ca83f701cd27ae21f907493cf167471b49e580d6038c06c49d581221eca4e2ce2905aa388a4ced0671f21266e71482d51c3526661e58f750b32167c71c8e2328ca265e010907893270f743e7890e93230f74716805307b6436a4c4c59f1c6d25e666481cb039221aa4b9c183241d175600f8f8480970d944be843d0792160402583650f621eac97085d51c61204e10d82191a82020c71345d58f721bf43db881312fa01ec6a089890106114c71385d50b3638e42cf8e23050e01bc3dc86fd228a034421e80690e3225e46a080e101b205a43d946dd92e60f2a041c0831c5a48bc710804b13120d944be843d00d2483c0bf81811c3a386c04780f107921ec43d586dd25c206d44c7ce310bba38924c4c9371c7125f61f283dd1a8225ee0418e2c92f3024c71880911c4a24dc2ee8e3892ef08fc929497585aa38a24b9d3c10ba925c61688e2892df0da41b38e2f1c5a0fd42ac496d81224a724b5ce251ec638724b4c2131c6d259649b8e3692c308441f2931292bf061471a495d82e2239a4a2c0d11c6d24be4a28e25125e45224a2c455032201ac7ce80e11c3e05b44a246f18b3a084c8a4874b0f321bc44adc4411c65239e2ce821311ce003c0fa892fa42a1d2a473c067125e1c4a0cec59d033a239a4abce1b12a3130471a419d8006003c0ce4947812610ec90649458982386a4a0c8fd1c5124de2cd83e3087a4f741e6492f8fe217d2496c6c106ad244621e8e3291fb23f470f915d01fa38740bb81751c6a38ac7ea94830a7206a247ec16b299e3872107ce37041e48bc71048f78b460d9422583ce91cb51147ae9430918f17ac46348db97ea32948778cb4918f17a45c045aba3ae20342d548ada66a3172453cc0d18820cac60d4883981a0cc41978c0290d712cc254865090d321a45af8b65066e2dca434cb5d16c60cac5b644bf897212fc37648658e8a52844fb47458e8a27aa424cc0b066e) (ReplayFast.packedGroup 6 0x5ac678925e878f1afc71c87c50056009c041840301b223ec711806701fa38740478447078e1ab447e8e2f0b46257c70f816b0e261fc42fd495f80963f3c4be93131a8123f61e386ad0d7e38e422388fb1c46019c07e8e1d011e03fc84e8e3502ee23f21e3c6bf1c72111c04183c71c5623ec711806701fa387404780ff01d2257c7178137213a0d6471a82fd02ee442491e495f8d7e38e447d8e230b46257a35fc083078e38ac35f813706ad257e3e28083078e38ac47d8e2301fa38740748443131e019c0478177214a488c160911b06b20bf491e46bf878e38ac47d8e2300ce03f470e808f020203fc66486ad0d7e1b043288e3502ee1764718844511fb138c91187ef0a611f16015840311f6388c2fac4c51c6d100e1e38e2b080638a416988fc880710e447d8e2300ce03f470e808f0e261c543f887c512be38e4201844f0be9100e07e8e1d011e10e447d8e2300ce1c543e2895f0805263e2588e34880738c471c8439011e019c38a87c50e261fc475c840309c638d422a85f59c5e168c2fa4403887200cc00f840508060da41b384171c5e38b41f983b892bf10e422b845908a638bc71a8e3109c60da420249458e8623de8a5822a898b020c10982151c4e27946a043c791ee131407e8e1d11f6388c07f8101128a019c66484c30ca2176c1e344c591ee03f470e808f02ea23ec711806701fe04044a287150f8a257c88d80e9199238d44c78e3109c648f417f8e250bb619442028369098a38ba4c7ce1d00ce17741e3c3c71c49251666489451c6a11242228e2f1c6225d62ec876692bf03f470e817511f6388c033808f1656488a4a2ce33087a130471748f79c7203f470e817511f6388c033808f12821ecc8a284b51c5e23dc7ff8e2d07b654444fd8d40928303fc07e844d089638d484e8e2e91f725d447d45b78b6216dc32846e1999216bc71c844b0b32023c71b83e712821b8247dc031040120f691e8e30903b0f944c88d408eb71d6c70d45af8b5e53fa3f3c17d11fa0b4c71547af82e227aa3c6c59d042a07d43a587d30f322dd2305c1790282182c59186dd824201e2305c17900ca000c0048005007e04a47108725226a2cd43dc8599107a38bc2da8e3908821eca25fc21100f512e61e5849da28a1f3c42642d9855e040416c447188ae020c13e894513c907260b681b303ea43ac2568e35087e48d44b681c8867b137c296412f851201ac04180e3128a0d5c30580d8824b3c8c1e44083824a350404183db025d04960418e3302430fbc71b40839c66020c21f8e35024a03362568e2e8107048404180cd1a8107ee3e9884c819b07ec0928e2f019a388c0b480c107ee48a40aa8e212526389a0fdc0cd1c46023c70e81870312386c0fd8e2a8107020c70f80cd1c460cf40478003001a38740c381891c3638ac0a092f508e10cf609080cd1c4605a419e4083824203347118169010605fc6a08e1d011e0cf69068225842a38da090c599024a38bc0908d4107ee049471780d501820f640118084824316640928e2f1c660334711806702d2035409083d9077e0dbc71880931fae47c2090c1251c5e0334711816907e638dc71682150242010471c91eb03f302440e4c093131d063e2ee8e30824b033471181251c3605a40c38e1d011e38cc0c08e1f031e38d403381c91a820f944f541c9839204ba0e5c3dd0fcd072671981251c36061c70e808f02d2033471180670302387c0c78e3507b627aa099c3db07f238dc91c8e2c825f030404441259c66049470f843d019a388c033816901821a346a0812f1c56062470e808f02661ecc8a283cd07b602220cec7af079904ce06689891c4504be719843d019a388c4c481fa824b38cc21e80cd1c4605fc0c18e1d240238aa090c215033903c62b785dd0b75033609080cd1a8225d409240cd8242034c66480cd039638e471482d5040e16cc7d940cd819a0484031818f1c6a03c40b4807722b204bcaac8e2513aa10fc719412f92ea0482066c12101a603340638cc9007e01047108e2d037e080c100867f05be04cc4ce4121824204bc71c80f1018238dc0e48e2f0b3612720e4c125025e034c4bc8203133219fc2d88e271c5238e40258e1f058203c40b48cc905a20b34715865106b647143b2878d067a1abc25c8e34824304bc71c8e1b1a82072c09081c8825f386c07880c101a608941018201025e4b942cc82c11c5e12746a081411c3e05fc0c281831c3a3e6471a8e2b03f254c224ece3720f20224028805307b638b407983651c6610f436e42258182008483c8d41093a387c112895e893b048470d4225837e388401f81c71c4a024407881691c6e38cc1f7843f23d507e638e872522961ee40fc81b1037e071c7108e25044a08f411f90b51c4d07e610192e50b3238bc71b844907ce0f320e4ce1f030638ac0c28e3502fe387407880d30392080c100812f0b320b0471c8d190e461fc487d41c99c3e060c715817f1c3a03c40e481c703f23892090cd4101e2050424e8e39025e06fc710803f00ee1bcc892812102d2207224ecd41028205a44ad849d097e000c0029130897f0504078849d02d212fc03b800d205912fe0e5806301e205a488f41f986460bfc50d412581a60804060899681e303c470d80c101a604946a09079004225d4100412581e2386c0698e29097e0b5498440f181a623ec16081251a82)) (q (ReplayFast.packedGroup 6 0x59e8a487470f261d0c3df80e30202020c19d840510a2059c19f4405a2921d0c8a581b9065e08aa19dc101010648dc19d81679c3a0bf40b384df09f238c4223896f08090d661ac815e8e17012c70f8101238a38ac8b58e288dcf10f41f1859f08d61f3c8a291610e151afe229827d13c9182e0258e1f0aa2263a2fdc43d07ba48ca298c04b1c3e10f422c8e351322470a0c7ce2f1c4601a421c89651c72114c22c8e311c6a024c1b4881d22160404041817102f6387c70d804b1a8254d43db87b921d61bf40c788fc898305c470f44b79c4e080c0df81c71c42389410c809c8953332425495771c51100e041827f240d0d6617e8740851f05044cd427fa60a039470f8e3303f338a416082d505a2386c3058e2a831f0b0409d4131827612ac25b94b082570404041813b09820b0471a86af23c6212c42882fd09be04aa097d10f2a6904ae0b38e1c820304c471789111c6604ac0808e1e825704c4717812b1c4625f4097804b1a8204ce4c486da825f063c71c812b1c4604bc71a80270056040470f804b2a2a35041088e268203063c71c81f90256388c0988e2f0202386c032801f02da1a343d98d41228a04ca0c7c1311c5e040470d801f031e389c719827f1c3e1a3484d8d4084ff38cc0958e23026238bc2d1897d27ba3ffa0c7c1311c5e04ac71185a30202386c4b4835902da387c0258d4112c238ca095c12b1c3e012c6a0828f0b32040470d8065031e09fc7128091050a38ac0bc87b3228a04c44fe8e2e8257063c147827f1c4a02440808e1b00ca0a1471581790f6644d4074801f0256350437390da851f063c0808e1b050a38ac0bc827f1c4a02442fd418f831e387408281030202386c07480311992100c71c85af03f20824160915502f225c4715427792ca38ba097c1311c5e03a40808e1b04ee54c439287b9226a04bc711817b00ca45544ea828e84ef04bc71182c1020204c4290818f1c3a041401892ad040904be0808e1b025e0b0c13b8e2a825f04c4717812f1c72168c0808e1b02f603a45b2915484ef14c471381311c5e04bc71c85a304ee148404182c11c520d5c9d782f884ef040470d80e904ee09ec7128e2b058623dca98412f8a62389c04181f9025e16e69078e1e825f14c471381011c3605ec0748f9722aa050416082c31a8204bc71545318202386c0bd81311c5e019400f85311a8216e471c81f90e2a1ee4099c13321b516e60808e1b02f604c471785a312d20d62298c1011c3605ec0988e2f04220f1e4c4835999e2554c1e7418f8202386c0b9808f00ca1c648d7914b078e388c2dc82c31c560b0435f818f1c4a0f1c71181b9010644b4115418f8202386c04184031c721afc2dc82c1078e388c1618e2b230638d40b9808f00ca1c6438a87f3235e444407483590d5a14c4271818e86b3020c1ac85dd05fa20f238cc1011c360f1c71185b9058638ac16086bf080638e40988e2f010611244968e348b7304c42dc8e2e8d7f100c71c83c71c46040470d81311c5e0a2471582c30b73244438c440382621afc71743c7829216e41e3803108061c621e3c1311c5e0404018844b1c720a1c1e382088e33040470d808f02e603a48aa45b9826238bc4888101026205242dc82871c3605cc04780652446423c38c90f88b73541c9e285b90c96041a4a0c4ad0f8b38cc21f8e34826304c492a8e288ecf0c5c71244838282387a098c1011c3603a4098843908aa113c71a8e3102f6024c8aa41319c662d7c019813107b2166424181011c3603a4664817b087e45540478b651c3a388c08185b6826304c484786f907ee35044a08e230ece389c1f9821d843a38b23b3c0310f8a09e43b3494187ee3504098908f0df21c8c87583db044a23f647e807a897f084425f88fd800e07ca098c1011c3604c447dc17b16bd04c60808e1b01d204c23e2c1011c36019407487c504f609dc7158e2502f2024489748f7a1ea4bc23e2c1011c3603a4013802b010603644f280e51c66350470f814102da04a4898908f00061be436e476792b638e42da82028e3300c45bc46e188aa113c71a84e31c6117ee074803122aa100e1608204878f0abc9a042ff9a82087638c8e36820303a466480fd01fe040470e808f078e100c10e8e3905120a0c1438e2b1c4a388c17f80670bf638bc2608e3512ea38c491e8445221117ee1e3821d1c720a1c71185fb050638940dc801f018609f471386e1131207d2370c21120f235022fdc3c7043a38e41438e2301fa38741448e2b0506389417f81b9128908762fd83c7043a389c13c8e2300ce03f470e8403011e25048d745fb81fa38741e3821d1c4e09ec71582771c4a0bfc13c8e23037223da10ec10101fe00c466485fb1c46087471785b7026e081210ec5fb1c461d9c6a0821d1c5203f470e80ff020200c416a86e10409087610e8e368ecf0f1c0618e728bf725a42588e35089a17ea35fc9651c6517ee201806701fa387404787b3228a1c4c87584b51c5e168c92e92c4880703f470e8177131d0f1e07e8e1d0bf638bc1e3817712a10f1e01580270106100c06c87671c3e3f3c35f8e39088223ec1e38e228ecf1afc71c894101fa38740b588fb1c461afc71c83c793ce23ec71185fb1c5e0f1c71887c5020203fc664896d1c4a177c3b345fb8d7e38e43e2802b004e020c20180d911f6388c07e8e1d011e168c225895f1c3e) (q (ReplayFast.packedGroup 6 0x1f1409980cc824f0b040808083024e2bd2099ce33000a04bc711804b1a8208441f2843d026504be0978287275a0012097c12f1c6504ae0958e28825f01bc002828b010638dc06880d9096e38dc002828b025e38bc2da861e825f166421c804b1a820fbc04189371c7211642298e351c6247cc8a287cf08d621342a681ad1c3d001671380051c6d04ae3f3817b1c3503ce0fc8e1e81770f9403d40b9962a387a002c04b1a8203440028599017602e47118403166a388401f80f31c5e166c1f38e3900f6114c379812f1c6103ce13c84a88173001406880830b3a167c71c8e2f04fa3bf2002c005009635040378e23042a01c4717891101710016068804b1a8204040418cc9000a03cc10a821b0176388c7108e29240e43740df82d7223a10e4166899d1c5a0fb40958e2f0df60a3c2dc412b9c5a38ac71c8455089e0f4471a86cb0862097447740f3800a38e406880830256063c711929101e6484406c8e2504f602448a48e2b22c212b44ad8ff91c69063e095800501a2020c90383d71c5e4f14719804b1a820f9c06881011992063c71090dd037e19fc4ce8e2d0bf601043c8412b81a2012c6a0812b1c46100c13c8b351c42063c2548e2e833b1bb4101418f809635041f3803f08723f32095c0051c72012c6a0808301e64844712914922261bcc0958e2f089602e2095c04b1a822db40258d4100f60104716836f07e60f62079c04b1a8210e405c8e2f08aa113c7198e351c620fbc4a3878d02ee05f40dc8e1d1c56389418b8fe30366388205cc3e70db50016068804b1a82020c13e8e3301b210e422b845308b238bc7188e3523e6024c3db914521d6001405d87e1007e388459a8e230c2a02e205dc04b1a82085410d8e23166a3882002c08301a238cc0258d4108a638c422b8e2f23e61ee437e87b721d6451404984591c6a10e41f7827d0c2e02e471185b3000a25ec03c8e1b241e120a002c04b1a8204046648005008200fc7168e2121ba06fc4ce82c105be1d6a05cc04b1a82020c7fc81f71c560b041ab404b810601ac71b80d1017238e4095804b0176389c13e860701b102ee719804b0256166405d8e2f017238e471b80d100d6020c21e83e301e60a1c06c84530a6238c43e7836909ad012e0958599017638bc05c8e391c6e034403581011992030c0718e271c6610f41f1818f1c4616cc02582191c4238a40289309037e0b3401b85af133a0d8c1be8e2d079638c48a28992809704ac71b8e33017638bc1f1843d0b32012c70d860b0339012e71b8e33017638bc1f1843d025616640ce812b1c66038c7138599017638bc71b804b1c3e05b41f1843d00d2083c88787bd00220f2a107c16d07c610f43b2829503363c8c1e6418f817638bc71b8e3307c610f406280c302561664068804b1c3e131410786e6825702ec7178e3701a2012c70f812b1c46167c0c780c3018a131471986e7087a0f8c107c60b10f655520c7c0bb1c5e38dc0958e230b3e02e471c80d10096387c035808301e6389c13e86bf1c660364718843d07c611641b484b91c6903ce71180bb1c6e03440358083042603cc06c818f1c6503ce71b8213017638bc2cf80b91c72012c70f82830512389471580f3229107260299078825702e471c8e3701a2012c70f806b01060a1caa4903528ca405c5ae8e250042388409580d9010a0f6c0258e1f017238e471984591c6a024405d8e2f00d227aa095c091017638bc0348e3701c6389c719823f043244ea05dc0b91c7204ac05d8e2312f2519205dce37017238e42388e270176083c71082190096387c0e487d10ed6471471587cf22c204ac0618457010633240d9897703e6389416089f90bb6520c1a783d90626518a107c05107ee436a0e4c12b1c6e02e471c8e3308ae059c1fb83d8825738dc05c8e3908e2389c71980d100d604042cc85b51c46084c09587690eda45843e981f5036206cc7108051006e059e1b783771c5a38c41f4890e825704ac71280b91c7211c47138e370b6a388c10985991c66012c70f870b0522386c11e8167039238820b3c051236104ae05c8e3908e2389c71b85b51c46084c2cc804b1c3e45248b087690e16386c0b6894112d902ee05c8e3908ae38dc068806b010602ec06c40f3a2c249ba05dc04b1c3e02e471c82891c5605bc1418e25012211c47138e37050e388c10980671c6647143b4876522c21ef482a843f0586255a05cce370172166c717859d1c46166405d80c3095102ee71b80b90b32166c717859d1c460fdc0428e890e1102e671982771c6e02e4062844f1c6638c49dc8e2702560f4405d85591c5a10c47eb945301e60fa4632412b8be202e4719804b1c3e115471a855127ae2b5205cce3701a201ac08080b90256389c10982191c46388402881bf006e0dbc1bd939e825702e471b80d10106038c903820f1c4502e671b80d1010602e471193b91c4e038c90340b98096387c05c8e3502e204ac715833b1c4e059c8e2433b817238d40958e2b0d5e1134035808301c6484471291490e961e642fc412b889a38dc068804b1c3e020c4ae8e2704f6279205cc04b1c3e04ac05c816f125e38aa095ce370256389c4ad88e682cf019c71b80d100d604043b4876522c233b40fa92511c6206c4710837700a200da095ce3701a201ac04180e324222794712827b229238ac3a387930fde059c161812b1c35) (ReplayFast.packedGroup 6 0x4b620a5c10f14b104ce55e812f821e295a095d4650bc501be037812e824f08e48c780a48243465c0a9410186625112079d22f0c45039e11a85e6819b00dc2ba8239017f103c2f340b98d4210ba041c43f02fa1ef203bc2891fd5012e08e887080271d144328331066e27b2007c04f0295002602c94cc800f10243834005800a38cc4888e2f087e2d7a002c0051c46004c71482d105e100160258d410106001c71081b3000a030c00980b900ee1bcc88981f30582003c8b280e71c4e283c71280091c3603cc7b18d5b02e63872007c0071c4206cc05c80770de6444c0f98013009635040318127001e1ef203bc0071c42012c6a0803f0172002470d800500ee01ec0a08e1f02423f3a003c0b90012386c00280bf0096350408080cd0282387c7e7812b0de607e471680070e9643ac3dc81330122024c71295ad1c6104ce0258d41000a002470d81411c3e3f3c91a8e35095a38bc1f2927f0175001e05c80050012386c0258d41019a050470f8fcf02561bcc0fc8e2d00be001c3e580e51c4e07d40f98599024e0f1c71b8e2f11ce059c1f9924d1c71001e0258d4103f238b400280bf017a04040d88007006e02ec1b78e2e8257004c0258d410012386c06680b900c60404889800f0f7a049c0b990551c3a3fdc712400f8122023c0078e251c3a4adc0f940cd81ce389c05c80130012386c00280c30096350404180f3025605cc0bd816d1c3a38d470f8fcf019a1bcc88981331c5e258471c93150d820b041aa90550ecd04ce00488fb1c35033600280091c3605b470f8fcf02f638d40258d4100fe25f4066412b81ce389c0048e1b0096308c6a040f38012386c0258d410122023c05b8e251c3a4adc87940e78172004c0048e1b000a012c6a080e51c3e05b487982c101ce0244047896a81cf002470d800501ca387c0b6804b1a82018c94f40b9800a031406180bd0be9004e0048e1b000a012c6a08e2b02f2004c71380e51c3e050405c8e23044a480a05cc0131c4e039c715804b1a824374710803f000a002470d80e51c3e0504719817900c6556471289d522b21b72009c0e7009635040098217042204ac71081bf1c45004e0258d4100c6002470d8e2b02f202e43d99161226a03cc71182c30266004c91340f381ce012c6a080f3007e38840df800501860802079c0e70012386c715817900963504031800501721ef437980c30202020c88f8b151c3e3f3c98481571c4102e60738e2b0012386c00280c3017e040404880930006003c7128e3101e638840e095391c5a04ac05c86f3222604cc9848e2282670b0c0f9412b800a030c0258d410422080471140b9800a012c6a08101010607e403b8fcf017103ce07380091c3638ac0258d41042e03cc71182c311c103ce5e280e79c5604ac711813301ce38b47198101012238940e380931c62001405f95391c42003400182c10012386c0798e2702ae1bcc892922682af012c6a08217024201ea094c12921e255b2073c133001a000c16080091c3605e4002804b1a82039c71380e51c66387c1f58141205a01e2073c133011e387400682c10012386c0bc800500963504080808301ce3f3c70f814102521c8c3ca835881cf0a2c002804b1a820fac07381570dfa1f4c235854d0351055e02582fe8267002470d81790096350403187bd0de638cc0798133043a389a099c0091c3605e40258d41000a02fc05e8101199203cc7138e29059a0b5c0978e21007e085c09091ea825f06fc4ce40f3800a012c6a080e501e504ae0048e1b03de38ac08080830d0248041778e1d0556057a004c0050012012c6a08cc90256388c13f867d09561bb43aa89c50257012c6a08225000a00240728e1f1c6612d42588e2f1c6a10f40b883c680131c3400486f3025e388c4c484b1025638d2004c101010604ec713812f1c460b044c7804b1a8208440028449078e05c470f8fcf12fa02ec25f800908be1d2a097c00500960404714922d01cd04ae224910f000a012c6a08063079a0f3c1f280111f9e13043de4005826638bc002812f08aa04ac71a412f825e38ac00281331c5e01c404181571c3605cc0bd8e1d1c6a025c11481ad1c71055e099870c825f001409981f71c5d0016719818f026638bc0388005025e388c0258d410422040404182131c4a055c716804107d607e48f586f30126003c8898e3103e6113c1608f9d1c560b0c57a41578426389404c8e33031e04cc717807100963504031808306de055c3d980931c62113c7ce80d91c560a0c71c8b67025e388c4f388c882af084c71280991c6604cc71780710106083c0ab83d91f3a0364715828316cd055e8b0804b1a82018c002818f025e388c0998e2f089e38c404991af2222084406b82131c4a020c10c8e2b04561ab41ab921d05820bf418b81f31c3a004c37081568457012c6a08063031e04cc717844f1c62024c38a879908ae17dc71c4219800a04bc711804b1a82018c0c781331c5e113c71880930e2a1fcc10884551c6a3ff43b284571c721abc8e2852f1c3e1534a4b42139c66063c0998e2f000a04bc711804b1a8208440318083012206e44b690210f6616648dd87f122b207e4716836f041e49341ec8e3901ae438c11585f7065e330c715420f80963504002812f1c460844719915903f238b409983f31c5d07e602083eb00f507de0bc817d12ad06b63788e36831f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x132c35184cd003607ac23f83250d5224b426481a904d612940848ab907961fd4aa88c6917b217347bd858326a51fd673588310ee229f48bc8bb117a621444ee43cb9412314c6178c9710a2324a135c01b0d520c9413584c9035207ac35184cd128e24b425183710772014c17d887113ba28245068a0b13e220ac4e4426b88fe0dec2018087aabe129200dc1eb04d60eb435186a9064a1334265892d07420ecc23f950d0d4e006c290856915762ae44278a8f065e0cc44a48bfc80371aa4192894709964c9c3548e170fea0c944a3826b075a0e841d984cb08fe1a9c00d84c70ca2040c47b401b8d52132413584a3064a251c26584cd03d611fca86867d0d02006c1e5803105ea06a41d680870b260994a8888710e9227221e5c3a1076653e401b426b8d52132c19284cd08fe1294264894702ae06a423f83250d521a9c35185970b2209ac132825f0e1e19142b382fb237e46e40ce94c10a860d4497e874909de3d9c7228f5f1ed2367c7b28f5b008e0f841e5428793560826546819b1549021e0438209050e54ba1ebc5d909f907ae0f5856907ad1096197884e87af1a8c2c982650c450ed623f854325de19e4363937703120b2a176c9472371086e5d28bb7251a2fba0f5c5e90d361a8c47d81eb099e13448f4821b17be245c5f98bc70716198c738421b8bd223ec0f591e90d36134419286a315ba43bc61a88fd10be236a0f5c8fb064a1a8c0f585e9150a47a447e869b11b622b442f891083d723ec23f81a9023a17a48f4841709a60ed433986a30d1e0bc40f58e9f1da213bc8d3826502aa3abc10d8d6483d71a8c34784170d4e10941eb80050b4a09a40f5861d050e0bb416685ae928f12c42508e16928b4a3456f491197ea24445f649419b76539a49bc6a3274123ee19286a90d4623ea497c1491d8123ee2f484cb11f62b7c496c5432b8a509c33c84a10c1e46e248bcbf511fb17fcae248fb899a132c26485e915ba2b4c47d85211c2e052447e8ba712232ee442889e091fb17a473588310f0a23f4a7b8a8491fb17a454b48fb8bd21a6c4278e6b10721fec47d9411065e312247dc5e90d363094a088c3a915b30fc62e8cb1142622b45f982a128d523de3268071077253340e1859291df559418191df21ea4522473d1411759100e201850290f7040c0b2486582d6067a3a1c5e90e8521460cd87549097143c9ec481b87c6206a1ffc65f07fd102e2059562907b0c9495e482b8b9e524a413c44108cd08461088ffa903b110c94341cb887a072a40bc6cf1a45201628f947a846f15c411b41c5838a558203dc03b00f51fd628b8e3a8fe3023471f47ef8d2a53123f3c69127351f8603590c88f93195c40b47c587ba4b2a3dbc45129d11ece15794b88f5b1a4c9e8479b8ca634c2318c6570c611e662f5930a8f2714647ca47918d02523a3c6c6cf28ad1e2628887c88efb173459f437986de0de4252476da0224ac23b5c0dd10511da602c8371085a0ee23b3d26320310a1614282068ec714441c893228eb7194c4108687100a18a48db4755a97a4624735474786324e0ca1c474584062cd4a3041fda60e4f548ce41d183fa07423a1c513279d087632f821c8e831b5c28e855e8e4b0eb48d14723a7e249ea38cc3b50776016483f448f891e476a386c2ab0206093a385c20b18bd0f061e0813a874b0e942c84709ab52188a202c4a308091bee04891688de3017448b46e784720742370c4a30239067617482eb050a067236ecf5b1df605046df46db8f360b1a365c6670d0d1b060ed85f68d7f0ca40e3462f8d2a0a9c41146178a8611fc74246158fae1964a4388228a9f4a642a791f882433364a7281211ef9182e21e84668bf7011c1ca87ad014117de32c88270d3a201c3bc85f68bf317ac0ee88030ee217deadc85868beb158431491510bc5176e05f864b2a9916e60328063028914c6197931d1cd6213c41d854f0a6116ce197852f109d14c63d194bc89af41bc42988590ee21e143d184d722f114be290854f1c2e0524a94451b8cd60cc414f86590d221ff434e86b521161df43ce878b0a4a3b9c26bd4bd237a5392262d10d1cd51306287938c897f143c32c882a8973090c2f344b787f20ed2254c43d0d19120e0b6819e88e31864355446184360fb42c0878e88bf193415782ad28b9112e0878a90888f1d4c15f810f14fd10e6150929a886311e420795970949109e230852727d1100e0af8165031613f21ebc3d708062cba202c05d26de0eea201cb2107ae0e2c59243d7963e2c821e8c5690b26164402f91b0879f47fc36343cb80f61bcc8899055079630a41988c1c87970cac19b8c4e878f2084317858486fb0c9411a95cf27150deeaca924086c703dc0bf816086b3037402a80b086ab1b5c355433b8bfe19e4a3b42ff8a4a1fd216bc5e704e6114c92442c38a22118c21394ac835b076c0d682be852b103c6f2428f89a6133478f42838aea02fa13fc0471f5a054a13bc05121b509763b1858681e303c484a423f846a0c94139422b83b60a848a942258dae41a210ec6d70a35086632c90708427308484a907324ad083e2fe889283f3180c3c441f7875e4b0a0f9c62f20d5071e111830282cf059c0e3866528e632a20b3c1c702ce0d4a0e3c1670cc64f5c65541ada24e16220b3c1670cc619942fe8cac831f12d417541678cca181456641578066) (ReplayFast.packedGroup 6 0x3c428885b3081e29f2078c6a908fe009c27f8521084a0c94541404b80364e3a013c325003611fc354950d0292012c29085410a8a048c27c815f004e03c432986ed0d221fd43fe8853252a17c44a047f5864a006c35487f514b22a0c54a928d233253da3fac47f0a221fd45478071094a21f41c18a972542476c2f8870715311fd63fa8a4d10a2268a3fac51108fe16ccaf08a7d094a21f41c18a852542476c2f88707150d1bb607886a708fe0c940258545059619442b081230236006c35486ed27ea2b642878ac70996129443e8aad07062b7c2e688728ddb0c9408d8a8b0d2a03c432983250096148408d801b2aa2457c56c440b8b022512078c3250052046c5728325029200a407843d786520ba2078ca891536297ca94940315ad012e19281490052046c00d80f10996012caee8ae50dda046c572869117560f5c5f1404b88fe0c9425084c701e20fdc26581a9029200a408d801b0816554417d804a8b5719942d5404b823a012c4238e9a88171a44735931d1062578403885310b5a102c5ee46ed8d2219644208783153653dc54440f1864a11fc25084c70d5246e427e80f10b6a39d235aca5f02422982338c6a710bd14be297851a8cd719ac33390bd10621e143388a8b11362a72338c82d27f629e2335ca6314ee16b453244bf86565592090ca4d0a62293a014c32509a2046c1928029003604845268325003600a409084cd15162a0c53f8691097e269a090c695099a04841eb8a548243133426984df0cb21a540908aaf15222afc5508b07135d048615086590d2a4e943b988410d3a422c33587830f4604343e1810f26aa19a44d4832f0d6a466ca5e8171024100a626980288cd70a8432b87730d3a422c0e987a3021e4d5478389a923d252f40ed84ee87af102c3ce89a314c229641eb8a4e8817195c9d887fc87af0cbc86242cd80e20cbcaf041eba0c63fba05acea92a3a3bda014c4d1099a19cc23f86a92a1a0c943538e852a9a103c29085450596057c0148651003e15a438d91b304c602ac0fc85e480e34ecc548401b8036134c16680710a420c9408d81eb01690eee79b8f251e623b9441f8d8c859b1a8c3118269051f103c94440b5951e2aec1478ab880370b3405a801b08fe0eea166c2cd00e21aa42a285410a6607ac23f950d157214840148936859b006c03880b5064a148408d81eb08fe1a8c16683bb8d520c94205840f0806007c1dd91b304d2469a166cabb267a4a82147c42514f902d603886a9064a02d408d801b03d61a9c14782cd08fe103c2b4900308050b3655c8a8f14fa14841668567193242f44179063251a2aea166c47f20063c7c201428f8d520c9423f82cd006615ac205828f08050b3603885330a4200a435480b508fe543435382c50ad2537a162c1e325f101c6162847f0d5213f405a83251c2e128477c837700e21a04a8682cd0ab60ba417280210596034c1eb83d304050f5e16680b50d0211fc19286a91c2e128477c82c505ca46e42da83d68b5b343ca7b43d78d460f5a166c2c5016a11fc19286a91c2e128477c868105f6134c8dc8671059a0ed21ebd37d21290ed635385b705dd0b1619286a91c2e046c35191a1270a4dc208dc47f0d521a9c35185432b8a0f5c1da40b5864a1aa435180b50a861bb497740b580360c9408d82c5016a124e19591d2816b1aa435185ad032a02d4299855e816b16b4aa885ad09260b14192801b023611fc26f86a90cd6066c0cc80b52a4e052427f8521019e269205ac23d064a006c08d849305420b144d287850f3a1e1c3bf90b1275652fc85182bb06ba4ac410580b48cd70a8426f8a6f019e14840b88e170292226c3c3878b21621dfc42c82bb297e4da409e844d0ed916b6192801b0236124c162869b08fe137c354835f0f3a1e843c287fb2a4e05245ed84ff0a42155456c80cf14dd124e52583250036046c249837b14c1124e24984d114bd124e0d4801b023a0b14192811b06a21aa44a3832b13460bc41e5437b8cd60cdc354884f217a14844188e170f0a548a162c3250036046c23f86a9058a29941bd84d115350dee354801b064a046c1a8894703522a7419b811d05e20f2c4d442c594ca199c85e8831105e2a743c29063066e20b4497881e82371aa44a386a314f21a6c1628a4d06a204740d4826b06f60bd4269811b180e30f461489f32aa2445475485ad0eed046e13589a70d36135c74e8ea902360cc42828bff0b5a1ddc15d8639277a124a2d6c69b0e521fec0a383ef0aad135e0cd8a8286f706a41a88e9b1d8a5544009819b0a090b161a884d105ea0b145c78bff180a0c0613590ee858b293408e829f04d639fc76282c50662239c621426b94fe043c4d340cf86560a9c26b93168037133400d84070d520c94265847f0d4e1a8c18080cf0a86509c1da84a10b5a3be2067c301064a0bec06786a70d52006c205826b0d0211fca8687f506f607dc4a380372922156c175810703fe4dc21bdc6a9064a006c23f840f06f5217e2db82ea8feb0c0419282fb0d4e1aa400d84cb0d0211fc4a391b9033a1514165954c86030bcc19286a30fea006c354840f06a2132c23f959709fa140c18084ad094206a442f88710026401c7b28f05200a379c221868d2011217e91292888feb150ca1386ed8cf21b1c0c483ce87973b147b2813d1e0909ae340847f055a1bb44a382ea8037)) (q (ReplayFast.packedGroup 6 0x1a04431847709c212922a7c9ab0b9a237c9ad42c780324ca445f81b902121aa43538a6f157e230c3408477094a0b1c56984e1876653cc1e7d4910ad21942163c01904be2a9415085cd2b764d6a12fc019064a2a0c192801b0032575453c825f0372132c53d86a3134e066c5408a630d020b1c2aa91810ff21ffc54388330f4639ac8628a8b0652181492242c78a42149454586c723b20ca454385c723f1097e1928a4d064a0f3c50d801b150211bc00c8a832baa097c53d82c7070612443ee8839217a39ac33284e0858f0c941638a7d014a2a142f487ac858f0c9435486a32bc62a1421b85cf04d20b1c310425f864a0f3c50d801b150211bc00c8a832baa417c2e988310fae12444258383150a0c942b482c70b2e097c2f144e1951651cc54343cf864a29fa163c5f10bfe532454541b9864a06e453c801b0032575416086a31506269c82e819b1072354c9b987fb06522a2c2aa86792b1a14841e741b98032006c0dc940f0d2a199c1638a93149e11bc942942b1cd242f40e9857b0ac220c454b87d71e8e1652163c2c10cce00640dc90bd1062194c351832500360b1c3178561105e418c76f8a9515260484a898a9c858f042427082c706520cdc19d955089c3199c85e88390ff6503c2708c5918ae15547888a9d0a8317fc29091f489c3199c85e88390ff620c43c282c10d06132c0d482f509c255944168f27065205940b1935f003e0304ac6808510e227da270d40f152a2a4c2708554858f0a9c82c813d135106e61538667047a0cac82e8d5320b220c441792b30f0a1dec38e9057058e452c0dc82268a73114c20a45318b922bda297c35f231245fa1bdc37b0b21146e39a8ac6892708bc2f2440b8c9a4d121e5ca8d0b9a2a5a1bdce5703c6165a182d4f928b90c060a69298829f0a5c310413381925244099414da43e04862498121153904ce34091170ab5048619b8a648053106c21d90ae804f2ab42e68ade8033153400d8325047a134426784c9004e00a43568305029a198c85e8133106226c44d789a710c221744d581210f0a1f5c1358d6b02220a8419784c50eaa053c1c28018829b2b3c10d8ac504d62a22099c663217a20c43b884470266575c1808a7e8267198c85e88310f0a1dc4150832f22f216b42128303021e04cc0a6852b036a22bc37d430594ae297c52a8a4d14a2198c3aa8425217a065429088310fae35ac1c5874114a5046e3eb90fe80970d7c3ce879f0ee220cc7234029804e132426784d100361aa4351802914ae298452f8a5514a219e429c86c700961a2433291d914b9012e025832906f500a626884cf004e132400d83250d521a8c08d8ac714fe2b1433c85390d8e0ca41828029217a0dee41d87a306be06542af40298cca00a2182d13f0cca4764561411b8a9a046c56789b11502059c097913e8237142c08d83011511046e135811b043509ae93090fe82370a84285854d21de4d54088810f021a19e429c86c710c221744d58329009620c441d87710fae1e8c15c8d6b06be0e143c28019860a0c0c0a681b50031012e8688029a3b21f0a013c4c909a2006c5498a911536293c4d4850b278d006e19280290236009c264801b153a2a6c53c8a4f13520a8422594328037009c19284c917b605242a6811b09be012c00d812106f609ac08785ad158d006e0258027064a2f6c0a4854d0236137c090801b06f72984526888f11160cbc2128755258211340cb871080370c9408d802717b60524025801b09421aa426484cf0a661a9c997837b158e144c76d8aba86f739aca1985ad106218e414e829f14fe29ec3eb849514c60e3c34091cd26422a12090c9bb134616b44d3404b80521aa419280270992133c5ed84a10a66046c23f8ae500961a0477c91b905f6048210dd5ab1371048608e84a10ce20b2c38680c10112033e43889b8809704741a882f517f626e476284a11e0a0f2c09f824f0baa379a013c3250052006c013867d0d02012c067821b0d22102c1bd81210a62298c54383312856153c2e384cb14f50dee10d8325003600a40138681019e29e41bd8a648817086c192801b0052009c34080cf15060dec537421b864a046c56c832502362a7419284df003600a408d80270cc21a04067821b09262a2a10dca61153a2a2c53b8695054250ac89f866b1aa646f482c40cf82362b9456b86a914be2a6c26f80cf151214bc53a404b804e1a0433e866100520c9400d821b0236012c35486b50816577454d8a890a3629d2205c6910816143c689440b94fe2a442d9938e84370c9454180270d020c94014801b0236198433e804b15ae2b54537958b144d012e56c8ae50096048e34a8a8a809729842608ac6804f00a4192811b003611fc354802709fe1484025812315ca4cb408d8a6115b22a2c54e8ac70d2a143c26087fd0ee646149ce862b10a6074c57190491e0e102a091c04b0d52009c9208029064a046c00d81230996194c56c8a8b153a26ec5568695160e103c55d412382362b92025c0270052012c0918a9a819f2a2452f80cf14e9048e3548029003611fc27f85212b024904091840f27f9048e3488ad72806457a025c1230096009c00d86a924824c7420793f682472a54025c6a908fe009c27f8521064a046c351804b0246086c5d28859065e1e8c95c835c8247012c192801b01e314c4526404b8d52009c92083250096) (q (ReplayFast.packedGroup 6 0x85c56484cd15062afc994826a8217006c549804b050e042c54d4287864a085c53c934704d5085e00c8a59042e134c52886a3099a295400d8a5708de22344488287149e05243399415023a268c0cd868f277a212c2488a5b070616441bd840b05e10a1e10b814b0032006c1928287149e268c33984d30a42041452c819b0352133408e8e8d0f86294479685cb142d0a1e00c8287065b29644d1819b149d0a1e10b84d30ce6052c00c801b064a002c0d48f2b020b05940b1935f020a00cc06a83d9098d085e0258a5e8373062c0b1414b8d461cba0a2ca7f297a2b1a085c4cd1521012e085814b009606e40a28a1d2286417a08dc11b106105160a5810b009645e43bc883b0372006400d81452796417c8778a22828b052c085804b22f21de441d81b90032085c0a2868a842f11dc0a5810b009645e43bc883b0ee206e442d836100361a8c82f8e6b227e1a2c86886610b9a085c1438ae3058e26da143c0d1050e51cc56f42878d4e5414783856703c6303c50c42178a122b44a398acc8373052c025810b0032006c35181b9042e0d8419684cb22f21dc43ce8aa314ce142414390c513550a1e34091790eee1fec194832f155a1b1c29082870aa90cb6085814b003600649e590ef00960d848bc877910761a8c45a88b1154229ac1968ac10af62b0c1818a2286c345e43bc883b20b90cb68bc87791076475c3978ac2842f006400d940f0296042c10b84cb1519085e8778a908373052c085801900362a9426593cb21de2afa0dbc653251d012e00c832515060c9453c801b064a00640a5810b0d462a04aea804b09ae269a025c04b065206dc8a082bb0cc2198c3bb8217151506de316829f217a298c41c86810ff6155478885210d8e2a2a0a5c01b14ae006452c8325149a293ca0a810b0d060d8453086790352268c17d819b03723a6c265811c8217042c44881b700321a0c0a584dc84bf05940828033076906e619694730a622f242e98afe829706dc933810b0036295c08589a3021600640db814b03721a0400d941504be293c0cd836114c21384196414b97ba052c4ef44e18216285c0dc84e10b9215ec52e44e1a8e613842e085c915f91386a0b8bf08373042c0dc8a4a836f042c0dc8a4b0d520c9400d80190212097c08584cb123611dc25281b7073a13841dac68110f6058c9af80d50316526c0c483b507b1138623b81f7094a0e742709491084a102c8e844e18132026c4918de5124a24641b08932884b524401b857523a106de12f86950216006400d94150d5204242658325037206dc2708baf176210945dc44e18d520c9400d8019021206e412f810b036e132c34a86531346294452c8a5b14a617a458344258b9a17a43ad41b78996246c23b84a529e60ecc525889109c1042e0dc810900360c94354810b084a06dc23b84a5099653cc1d9889f12c62994270c477292247448438e570816058c06a818b07b2526a0dbc10b1522006c0858a9308de0064212940f04be0a8434a81b703a6165c783859307062a642b086650f9106de00d810b152610942bb825f054206e43a984c50ede1ddc3bc8a9d0f061f7441d8d6b217a0e0c33281b715311096085825f152e28742e781db29490c0e33285c90d09054e197852e8217054c33c801b0032042c26593cb04be0c0c34a86530d462afc4d7819b058e0cb43b887fd0ea6074c2bf92f915810b1e3fb879d03360b1c862430382a6042c12f82a10372006c244810f1362218c4d29267133e0c0c3e1842510621a2c2e7857b1369109615087710f0a1f5c3a98d6b03b60e0c0db43038cca172485e935b1062074c0ed87d70ab626d20dbd1a309c1054e12f82a10ca6006400d823d02a6155c45e8ad9065e198c3aa84251cd614ac26285ad02d620c43c287ef060606dc37d45578036006412f8153021606e41b088d511b229dc2ab868b217a1994571857b280e2b7a2bdc6a729f2468c2b3903c8aaf097c00d801902a60d84351883b0f464eec00c955082a722dc45c8ac915a21d5421285270b5a0664076910902a5153e56581db1449138653886a30c1e491435f95a2879f2aa42e48a1e86c31494212432d8d1620e43fd86a323f20b1e4748554842f1feca2741458ba6289a085c25f0d2a06e4329801b047a0b1c27088510336042c10b83cf0a1205141af8fd923f2431c3cf87a10afe20cc3fd8aa715be1554868852123b22b6a0a2c8510652051434590bd0cca0cb42e68aad0f022aa2196cadf0f022b6a0a2c32d033620c441c883b0ee21e1439487fb0f461d4c68b85b90aae15540a28360879f2a8c5658ad10b9a47ec194833a842f138408582c70336097c0dc81090032006c11e83cf0cca42f48d5883110761dc43c287a30ea6345c862832d042e4f2c284851110fa2ac210bc19b0cca42f441c87290b721fec2ab8555028b10fc8369155042e05121e7c19b114606e408486830032006c35486a709ba11dc25294f307660f3c2b3854f07fe22eca488a6c879f29cc4658681079d153e3548477094a0ecca7988a3003206a400d83250d4e159c17d951107fe21c443d84b1096a3c9c7b784e31ed6026c6078f7914cd1386451825f054206e4084801b0d521a9c4d889a51356153c4da84e1135e15ec3e18567133e417c2e9883126b61f5c0e98d6b070616522bdc5c721a24d6c41881d30fae156ea2f859689c3) (ReplayFast.packedGroup 6 0x9a4b7c56f25ad22d61e584ef0b9e174c45a8c7a92db0b9434184dc91b301348f342e791b2187a172c5fd27ad07b617282e7096a07b24b5c64b0b62131a143c67f25220a1c0c749698cc6142429290a892cb192c25e94fa8e4711e439149638a162b2a391c65f0e45258607a82ea92bf244438648bf864a4f9245dc8bb154114be45f852f18c1257619b95130a4a214c93c946f0f0a076c04e905692b7255c55549478a4a0a7c33386532a26251c94c88530afe4a024abc945154e29ec528882b143d15e6237857892a319f41094949889a41b24a2c45d1559207e20985e08f070cdc8318783103e14844a29564928f1494776494582924b8a477d559290917d611185f48593173c19b82a70cc642f48a082c9106220bc08787850ef623bca2349418c22184c06c44f78d9e17fc27b88168a7b17fc83d853c90a319e442848c38b92320a428c6cf118513de27b8850820f041c0fb8036908b2a942888a9e85db150c176472b908a1caa2d6c8450b59049642281248e0f211438346fb908a1bea386c8450e191096422842486f721141bd4133908a04ca182c84506091c2642287088e8f21143a344b9908a12e2093c845024d117e422845e83f321140fc4009908a002249bc8452a7101de422807692672114aef4231908a08c2497c845181d24b642295d2924b211472b449b908a126a491c8452885246e422951492332114a664917908a537a488c845292123f6422943891f72114a1f48f7908a39da474c845231d239e42291b491bf211490848db908a3f9246cc8451fd923564228dba919b21146604229908a08a206cc84501b100de42280369197211482d48c38bfe08d442886c2839f17fc207829523ca073c3228281102d0bb633c82ec917f144c54f48bd8bfe14dc42e8873247e191c33d951f1ec6552a45dc50f154922d60cd8a008ec7144c1c887630c5218ac8ad92c68cdb076c2b1829f0cda4d5a317c5830afa4d6a1a9c5ff06a515e631785791ad514f642286cf0a7a4d9a27bc281039e13dc8e548519bca2144a8f48b18b9e1704593445d8bfe11723a1c74326b113de32394c709ee33ba456c8450ad2103c2f38239115a1bec1d880a4915b211420785690bce08e4aa6889f21560c441d8839f2ba5228e1d780cc913f2114aa6815d1d0a103c18b84b90bca08a40549288913708d4a0580e690b7216c3488aac91270ecc90584a48e331c64855488d908a57342b490bb111a42aa0dec519081e02fc0de850090b7216c448c6cf11f9223605f83b104720c3438346c598e21b14642487b908a1beca9d803690e7145429b864b0c8a13f42ec885c819b21141dc954d02ba0332431c65104872114121485f8c1e224a42ec5371f11216e3498aa290a315ccaa04845908a134c451484b86ca0e52422c8a309962112423cd9f1be215446f74845899e22fc46692671162143c877888c90830f847bf483f8a2a0d52416c5171e15206e21e83c88fff137c20a47f98126023c77447f58d26545a3b1c5e90ec51fbe2f4856321191f7e8f2864b1d091f2611c83208f5b194418c90228f431e843d68cb30ba2321a3d6c5cb0b8a32123d0cb291682170c5a2479f8f3e3864750904c8f3f4ba440d8e0e8c6318c415d86330c723c622b6c56d037e164a377c32b2a4a1bbc1814793868a205a36cc41b10691126814901d08921e4a346c6d91c2a41448258f870d1a3c723c9d01d1ee2409c784868d1be51e06aec8ad28eb72cec57d4125812e4caa008c845002204923aac08d0126390a27bc4f708a2531a39ac32506351cbe21d841b08ca4654051472ba0b61292386d3e12a111bb60df86ec8e0f194437dc487090a00da376d2d128ca187a36dc44108d51afe07384531a751ad602b81e88d13144451346718d221a54621466b87e60efa2ddc5750466178a2d9c325046a09c22d6c09926210c560479060829b062418a82ca824305340908a8a8037158c0ed801a8af7197c72c455ba0ba41949b445578aae28b42e08a2a8aaf17142e78ae080d701ac02795988a832bc458181d903b62d6a297c513154114ae5628513157113862b7886a87330e643c944d7903a484ca9a44478dae1474311843301be09aa205c6cf208d0dee1bd94f9231d0ed611a952e86c317ac14681d904b90a1e324864d0b7509ae21992cd085d042e0858c950bda2e2a085c5eb0bd22dfa025c453248d00b62078706803717142c44019864a1a8c00d80190096042c016941915ae2b3c54489b9033609ac3d087fb1e2215542a08ae484d7066c86294bd06520cec572425f85420ae410bc1d325f1052e33485252185051636d835e805b0a1c135801b00321a8c192814b099a4f2c339810b042e06a4016836107b6097c5618a7f135e172c0cd8075028a1dc48bc844703a6076c8f485972a2236b20a2c19b0f3a0b1c0a2425f842e042c19284cd04d60a1c0168361076a269c150825f0fbe1de415c81d303b64be44da425f864a085c08584cd04d60a1c016811d06c20ed4431846f10b60f6c6b5884b070626d4339801b064a1a8c34782f10b220dec12f840a876b066c03a9459021e1caa016ca1b133e00b4511436186c20ed487482a109a629ea1dac4d315410d8626989aa850f042c135801b0032052c2668217159a289414384d315450a1e55e81a9023a26c40cd810f276d09ae00d8019064a)))) (q (q (ReplayFast.packedGroup 6 0x2df25bfc2230292176a5bcca9b16eb066c56b4b6d992e17b45c64b678d221a4c6574b658caa56ba3f3cc4d19161f9c60a48419b463ddc1f5884096bf14842f887de86370c6c1ab8b5d8636062419049ef877e49a42f040b5816a27bc6b74b3f806a2cfa5add22b006d2d1ea6784b125c52cae6cf8b2b1ecd2d1606b93788fab07ac3ea432b987a316c1958c18967f15cc5934b33ab9209b21c5cb330716328a57dcafb15892cee348812287170e2c1c78c9496670e341c78c8e965f143c4d74b2b87c23da2594c655270d2bd657a8d9e964f52cc2f04b258066145c20984029647069c3864b21881a179a58fc4510bc9168620885a0963751043424b19897a0baa58ac4af0ca12c4e7c583e51f0102d605a814302823a2a586c5cb14592c1e4d989b9136225a44dd4afd8ade0ffa4f7d51d1b0923be2fe88ef212916764f78dbe8b37166c2ce859f203d166e7de859b1f8d280e81390150846398a4f7cfbd07ca3f024f4c5e30bca026c12149c7938e280c50289ef13d2562c5034af7842a3ef47ad8efb09523f0257acaf51ed921de9928b388f3f00f401d800485b70b6c3cf45458a8a2bf23b3c76715ee21dc6f74afd9be6409c1f2901c95f7142c5674af79b560f746f44af587d63d9a578d4c305d52ba63a6822092e324944b8480d901a1a1253cc5110a1a2b22507ca7d0a1a2a02506ca570a16295242ec67b10b9258e4b18ac093fb1a141e3c8311066200c1e345798fae15e231ac635092d1e3608489fc877b3aec1d695c703c61caa1a3c019068e09ce04c809504e50d1e00c86790f1a0ef41a388d52b6a0362504d2251b7d2806529850d14ad27f61c1882c8a6f14dc32849fb83b64eaa4fad19d028608824bad42d1491112e9a3844b13e925ae574806d03b22d3244dd3b514a11e86322896a8efb1df43d046ef8cca1bba0f9c62703e514de32485368da30c9444d434d8da20d322b5c56b12e91d560478754900b11ec402470582ea1c1216bc2d70bc50f1e32a83c69033194cac046e580ce1b923a3c69110310c3e187874684bb17ac12e422b8b9e08aa17fc50905fd24ce04a8932925b0f9cab5474584f21d12093c099024d07ce34b81f288631464218463b82e218ea137c26f125906860b881a08ee71a543b942319ba208c2491d43d124527e654b89b503362b4a4fbc6d71b4d14de32785372a95099e33e945528a102ce13380b293e7042441649f19586143c56a49ed94aa144c52949eb8752165a4f3c1891fe915262a491f4914f056c45385010c9e0c72453c15b0a05220e44188a693bf0cd431149dd992232342868c9c877b0d241de49c98cce2e624e2c5c10b9e2c6a4dbcac70a262aea4d2ca910a262a3a4ced3bf14d51a263448a20932f2b042898ab48ab7417441d87a30ab64ee4a3e452f8a5e288a33ec67d22e113ce4cb84f31665266e06e82708a6f14dc0a692ec85b70b6c7028e0107d238322a2d4b71bde0f9c80c42cb88ee145c27e85030b6a151416546b38cc61aca3bdc76f0ef6428a4cccb0d250a2c0a4cbc50f144d264e2878ad892fb1bec0ac884292f325e4136496da0ba20ec3d1855b089a4dcca3e817120d9257e05584328f23163c4af460da76229522a1c5430a2e46e2013c45d004d0d2e1a5860d28e9181e1d685908a631bec27e452f8a262882174c03505d112ae2c7870c879f504c98e83ce85d300cc01184aa804f0ba426782e90992009c174899312de181c4cb838312da14bc73588310fae14c2303c02706e61b5c2b3897d0c46009c8d1836f25ce181c068879111a925be36b865d0c46147497c826506a914be4b7852e932f02940134993804e0ba405292f900be1b5c8d686230d0219740f290d3295e0edc844842b1323129c85a855e8f3719742b490028a7f06442a5412ba06a04aa255c0d107f723a44928590879f1e6c31686650ef20ae45fb42e98a7e1a0c01383cf01a2117c34082fb05d204dc25a84ab06f62644869865d01a242243f088e907f52646068859728c223a24c7c20328ca464a29fc027079e468c78380d108be1a0c29f4989947217b454f497d8b221ce42c946c7831247ba1e7c6c712de0f3a4bcd3a304e125c648891d08a6325e44b88499021e14c43e149658c9a25924bbc0d112ed25ee13b95110b2d25e64bc85c90ba6280a4bcc9c70b8e27324bbc037124a25d61cf859092e32a842e98a2291ef165c1cf88f692cb519c2c942e985d62594174496f8ba6171c515496d968e2c4a4b2c56d29851b1e341802723463c1c02f85670cba034426e950508ee24ba29fc5670cfe19740689087200601bc4b29480869b19ec1a6853f0d8d22c62f4952c804f009c45888c39452172456d48b18d06155a3bec77d11621df44618b24916b192c27e46b588fe1514a4d4605818203142a545b58cbe11e432845b186820d0c06c40278bfa009a2d7c01904e50f2e34f8622804f0f2c01343d78bfa0f2e1e9896e850f146494484fd01521bea0f6c26d0d6a09c2013c96d08ee197c33f82870be2181401392a10a4207b42da84c705be16ba0f6c2870be21814013868305f64b04194867f03d90a1e4b88e6b10761e8c4b684c9050e4f14256868305f60f2c0d488b51ee60d7a143c68305f619fc1438521109e12c41eb428792da132414384770cfe16c426382e1035222d4a1145b18cbe16c44354971a8e6) (ReplayFast.packedGroup 6 0x46143498c2c8a5f13241a9435597aa14f21a9c1490d960d5455d867b0f260d4c9d381490d96009c2978355091f052436585eb004e2a3c55d8a7d14a619ec15088170d164d6c194883103b6075495f8785224233621aac353274e0d521a9c1490d96009c1a989ed134a564c62286990bea26dc34d802714fa2abc975885d0c1e2adc24792748d330aac29a45f5a2fe20bc83186630d32194c53e8aaf054243342fa848d0dc50d4e0a486cb004e4be41aa8353055614d429ecc4914a514d611f95cb1d8e34bc9698933003e06240b0957f0d7e14d420888b486a7009c1a9852f89ee29f21a9c35318820d3633d834d0a790d4e1a988c686ab052436580270cc64c942f58355055614ba29bcd2f21964b4a297ca8f147634bc969832905161baa1aac6cb004e4c942f58149055345fc41d87a310621dc45478a7d14a6466c85b882b22461d4a0a4c1490d960aa41a2897085531b2c0a482ab0bd2009c154850d06aa14bcac9853723b60aac5ea8a3f148a19fc2b785b48a6f1b2c01395930a220e345ea8a4109aa28e2297c5e9004e29849f98a0122fe20c4401852f23b6161452e85610cfe16d2297c38d186d0d56612852e85531b2c0a4802705520d5436580270bd22f543138383036e04244169593264a2e1c8c243558bd2300a154c6cb004e272401385e9264a563c3138391167105262f486cb0292563c15483550a1a14bc344867b144a197c23c88730a6d0d562f481492b1e1b2c01386270722288c1aa84f78d2a46121aac0270c4e0e0c0db8109105a563c8c2869316210aa60a486cb004e17a43c1942503aa563c1aa823d0552144c27b8a1b10ee222a457c56f125d222e2f4958f14361b2c01392f90d1620c4417880320c61614ade85f5a16e0cbc2fa4877870613249fa8a7913e6433227bc9b714fe22bc45990b7065e054c1139299104a452c2268171235d0aa62f4958f004e189c0db838302120aa44168c3923090aa62f480270c4e0e4443b41498d96009c3c18355047a11742f48a4d1392300c2838a01111e222c530847922fe0cbc0a98831253220943c28521089a05c427f8149235e5394183914b0552089a1aac5e90d96009c1938a192b1e0d5433d84f70bd23094821862703b20e445a943558bd2563c4e4865f06aa298250cc6cb1432009cac98a1494330c9c3658027143219ec27b85e913da189c1c88af889ef1b3c27b4a19804e272432f8b0306ab17a4992850706aa4fca4e4c5e913da4c945f286268f0728742f4958f149d13de32f958509ed1b2e36586298c52173c53486670d0a20c43b889fb14a51b2e31485e92b1e1b2c3c193f3117a28023c1c6cb0bd218a450c958f0b9e30945008a4b14c245fc198882f10761e0c3d18a4d288a2f5451846cb8bd218a42e786270722410cac7868305e6272469686ca93934c9497c8b9d16962e4c5ea8b8f0d2a1a1ca3989c8943318a450c95db149d28662f486292b1e286433386290bd2173c82186270d0e07641c88695169a2ecc5ea8b9e943317a4314958f172118a651086290b8217344feca2b07ae287a314c6290a5e13243444629942e17a431381b707060e440848a23143220b4365869314490a4e149951e8c4f194c4fe86290c4e425a5c4cc930bda2e22624d593147501ae03580531059311e2f585e916a1311651e8513147506de0db86270c664a8a592d593109122b6ae688ac8dcf15d4373497d88f22c922b8c01f12f907462b881d0964315cc59044e78a16139a083c805020d0a1e05e8286911b1974446497d818e25f22a1c6790a8519b632c866c90f7140443d430f812e0c3a13fc16b04fd24ce06f8932907b08d441e930c9887197ca1d4c418bd22aea61ec51318792f5611a95cb17fe02ec00f8023105a30fc3268bd51d8d30fe07386bf082930f62f493ea97cb0e445f24c3b865217c445f4c3789aa2942477c56f11dd30d6ac98a609867564c5f24c2f87221632612d5db13d9308e758884c8a03025c04d8500983f17a42f68a428a632464298419d826e067260ec5f12a55306eae685970f360e82025c5690bce012ca974b878d262e1a097c4991ad604bc4d84bfb97f60bba4b8c67b102d0ece20e8ec887430ecc1d089708abf129c2af41d1855a074260cc4bd2b49304e32e8916981f08e413742a7854e0c22606cc371ad630ca603c5ed14a5048e3338687264a048a602c0e304e9300e9928a6098034c6c34342d7864a08d416b43e5a00a40241f28de697ff572c02c823e97fb1a4c5684bfba06a516a5f9cabb0bda29223b6c17b0ed92fbeae88a7c97c744cc5f14bed91aa102a5f1c6a90e4210da149c5730bfe0a4c6f24bdf877e49342f24bd58fb2058235dc6bb0d9102ce02b80b2976313bc7b84b5b83b22ca23f7c3910fdd08162b68204817302e4a878b5a8d8b0a244f446478c8a191c5d889e887170e2c3624bd38caa40aa5e2c64b0ae60ee4252408788ee132c0434bb79d0e3bfa05dd5cb00aa08fa01fc03f01752db60fc85e2918f231c5b649e9a6e2512c27f481f806e104c25c46c993d20264121881f006d0a4e3679541082a0a4c3644bb185120a042f14bad833629025d5c561164d2e662b185a89703264c5634b7fa7a62b1a361c4bf16fe415a176c51709960bb227bc6cf0bfe13dc3614849947a142c51f4505870610c2195c32b0a0a21225bec5e90bd6)) (q (ReplayFast.packedGroup 6 0x10d6ad9884a880f568c2f38611298d0ece28f8b21073a10341308434874f2cbc4d9439981ca04921aec40f0e310d3e20680368657232c431430fa5ba178c11c8036860300d499c42e58bd62d6a164d0310b463f2a091c45d05920b942fe820f27ae0f5c247856f23ca048c2e6830114ce29445568aa30f1a2a92180c85b175e30245b7940f1e350b9616481230b9e1704068848f138a0c041878b0b14ba0b945718acd0f1a2b52187c519081e1a541cc90ab086609ac1d380c32906037c47e91a7181e0c6a180c1230b82173455442c988ba0b22172c4d522ce156c28d42c98602048c18785cd0aee255c164848e85271b0c14991e48593170419582c907ae2b8c5668a871532257456a42c98b820b9426a8ae3150e0b24561432b8b82103c6108ae30ab62a62187c5c10b9a15dc4ab83d714e50c0609185cd0b8215dc180895685271e2c2f8829286030f5c52e429188121792103c325046a4b4c11f8b21012a02b447e8923168a24ca091c48f040e048c83d86cf05220c9411a883d1bca0d242048bec8523048c103814b8d9e17fc19d8549029e0d3a091c207091e15dc1d984070246197c28f83010522083ca208685105e418c187832906560d74375828b25a6074c81b8a6d14ee052c539435d840e0ecc20381230aee123c18082910656197c28f830f0652083ca20868510621dc41ae8c1113f62c721aed2990a4a2a4a195c48f0cbe147c1878329041e510434288310ee20cac375828b25a6074c81b8a6e861f08d45908325117e34bc18f8471061d0cae60589fb162d0a462bb82070766101c180829115b22a7409091fb13750a4611e82910656048494c91fb0a4a26c2195d17f105e418c0908a932a262992148d17f10761e8c41887710656525494c8825057211340ed8a9506ba0d7c0b8809d052242dc3b2895512a61ef2180d31b0d0a20bc41d906306024c6c342882f20c6296424d8a608247101c1d98207091e15dc0918325046a083c89c8b2128821a14417883b20c61e8c24984b914ee40dc54e81d309cf08fc29b80ad11f912e6a208685105e418c192823d097214bc417906309ce2af4a0f8a6a89cf20bc83188310fc61dc42bc852508de139c32686988af329b445b88b913f625b498b452fa7964c94348868510624f2c5378ac915aa2afc81b856308de160c30a44b995262a54292958318764a62249c577060329843d18235064a293c1808a4b283e295a180cb9526d251f42f8828b0d11048e1d984072796081c25c830114ee199c3208122860300649e58683264a0c04249812123f62c1c8bf883b0f464a642a8835e86032a4c54a8525060112e6530840707664c6c3428831105e418c61c8783093619545f38bdd172a15e45d2449b8242292ca898a56892745fc41d87a310621f5c3b89495057218bc0e9852f1819101e1d9848f040e062e2078519004a11fc20392411d0a062c21980ab093607e42494447a6d22d7c98b425b8dae17f484a8621009a096c11243b3891e081c17ac019044a013498c4263846a0c6a0acd1070dae1474207863f215610cc02c80ab04d2098c31085db097205640fc420788ba1b8c2478207088e0bd434288310aee0ecc3c9851f004a11e42658e850c5214842b9929910d2161645190aa87671a4428f88030bd650a49f19415004a11e42c290ab2a9a18a41d7815d0485081e22382f5091e081c1d990ab070629242f58c331326189a103c44705ea123c2bb860f040e1e4e5198a37148228fc518878d8662251a103c519081e3084219826b0dd2030c06f868305e6079c1038de114291b2e29087de8c1f1a442f594290f05111e33186670d964c6a17ac4c905e90c3684a830d15f90bd6247844705ea0ece5bf868510622924ac993e30d262faa17ac683091e111c348917f0c1e20c49f182f5023a0eca3c1c60d18011b8e3718a608dcf146401286948c831a14418865515162b1c53b857915a118fe28c840f2176190431f84fd108647940c5895f03f1161628f8479081e10c4201838300622eac2c246e3ab262922365d59316c51a66ac18c1d23211a5620780e70da2192c44f46898b7607b2223c40f088d18a68f28e850be2529a307cb25141914f67a881eb1001123e314848f0a7a173c2fac45d145d14f629e814903a656fa29ec48f0a6b1174530448f891e173c2e685e90292074c8b989fc891f05240e985e922fe20c4401858d071a1ab4a1290391392294426a93f282934be40a481c715690d4e15886e685530c941aa429390b24da20e3c293038e0aa21a5c69323090aa60a492f927f2117498e8ade852713241a941c7a5f20aa42478c1f0032009c97c814914b61a2c418883b0f0a1e8c29a8a85054214bc56f833b0696224419481c7052514d615585368a5f42dc9ae919a891f0aa40a492f9183e00642478a7120ba20c441d87850f46566c542820f118513de2e48a28891f0064538868b106220ec3c287a32b362a1496982350a6e0a2c326947d2a3e2b7a1aad2d306aa013441f435382924be44cb835286ab14d4ae5864d004630fa1a9ca5b136a4f1c56042a9a5f2052454b411b823645fa0dbc391092d05261a981b70d9605240138354836f052429783530d960aa4013848f2b1e06dc34a8689230906de5f7853d0c4e1e340db448f804e2e849f984f68553123c2f581490d96009c154453d941e) (q (ReplayFast.packedGroup 6 0xe9a12bc20d13e213cc03893a72bc622ec2e581d7051a08f419386a3082e4f2c34d875f0ee2095ca1882bf054a020441d83032bba19d44464081851a1e8c3a89445233a08840a1816f0102143c38f420d80e2083410fc01909350836279823d0d361834312878103ce563c30e95dd0a1e08342e884d315490836287860d03ae0a342fc874d0442087c03981ef023a4ca4106461d847a18741934625847a0c9c15586a72796159c8e6461d8c1a075c155823d157e183435393cb0d3647342b3878103ce563c56284d303522cbc45d819b1eb11866019955f105a1052302c89b154108367598d6f041a3af22e0c409086513ee97987b70bc90cee326833b0626547a278c5270eb913be32b8630845b08b413844a182ba207a15ec2bd27321ddc2c587dd0c69124e27c9540889b009c09143e789e211341f383e31b5111367bf83ef1b49112622691e30d5e1e5a208c4112af502e601b9067017110462088b61283a2d62208cb4116c22e2a1e8d28920fe181216bc569046a165c16b80bf17fd0f3e14f833128d50b26287810f058e0a6e3b887d7057618e49ed422b87a254ba0a9c32f045617040a99593104a4a643758171129109961948548849f009ca1442498caa19645e3415f979a1d4c61441358c92193c3b382cf098d04864c49325155903ee19282351a3502ce9b180b3082a029497c80d7018a114c025926b0c3d02ce059861f0bb2164c2fe812b0166188c36991a70c3e17642c8824f07524d8c2ee80fb026a164c02f89230be2187419d81210dc609c417992250e9213bc4214121a5c614840e9812104ca1adc42988590f464b043b8815f28f22eea0afd3fd0ee22cec1af82490ffa18940af424996ea09243a989e284cb4fd45308a8b17e61dca127c33b0166187c9b185dd0c461b4c2ec85910bfa164c8d3805f124604d41db82f3049e0fe43a48800849f3ee4804900b0cd60fe48028de7087a24b20afcae514be2a249b08a9a826b026c059861f0bb2164c2c8805f26c6304a07dc0b30c3e17642c985910cba13ec0fa8649239a187405980fb0c3e4d8c19d85d90b26164478f85dd0352128c13b91a70b26164402f89230c461b4c250861f0bfa2f7c16440fb8166187c9b1833b0c4617642c985910c3a4b7c2ee91a700be248c350815f01f603f42c991a7026a1b8c65f41358b26188c36991a7197e0bcc13885a50269057ea9086230da6164c2c882f3049e533c02f949f02be030483c813590e21d244cf40b3a6c6026c32e813509f64be405991a30ace017c49790dd0bfa5212124cb6b0bda30c2118c1e303c200da059d2f9026a13d432e80b304ca096414d40b3a5f204d405991e7197e057a059c23125f22cd4059813509ea13ec30e833b25be4d8c04d865d2726056c7db86b1082215a405294db13ca194478f805f123242d40d886a904920bc433a82fa84930f6c4388249108e21d4249424990e20f6c3cf83cf0dfa45643e983f3089218641248af7109a10fc4338f5b1ff23d92354c5690136197438542499f8640a4124901a8c333f0480c8249204d124e6cf8df11a9e37bc04687ae879f1e7c03c4231a5f2074c09a84f509f6187419d92df26c6026c32e93f1092623f49c98231124a00dc2c895210ca207043998bdf079e19cc17d854489e32c4c6d643cf908a216c4c483cf0ce62aaa249d2f9092609941934493a5f23f8c09a84f50cba0a6e238952e826b15a42c98569026a1a8c35484931c2d09f66f38fb9042a402a0c9d0e7158d04d6278861908a6561478f861d0926026c13e830511aa04d40d4819284fb13c430c93632b0a09f42c8805f11f60cec14d90b523ce038c65f805f01361974384870b922e04ea384d49f0136245c17888710026267c4d189a7134252744d444f1a6c615a405285e300be23ec7f1449389f213c497c861b10f2177413284928733145427c8399266d187636b861b0bb2114c2c892470bba18742678f1e8c3b1b5c30d8453235a188c04d861d01ca1c2409292e28c3b1b5c31185930cba20fc1328515266e13e4249c3270d620c8a19bcfe30c390b2617b874910e2271c4e889cf138627344e085c7066e0b2441241f58ca242240818936836706cc385820b03e901b6249806d1772075c5b8488b804e410a43bcb7d171121ce926861a90d33b1c32680e690bb15a41d24263864a197434a8569076a08d49998b21124623f41448ec70fb2098c37b94888987196495344bb8976130c844484386a220047b2483d906220bc3f190630d31205e21d84192409182e1ee860a90032c1458747938e423014044478d9d4a36a409f8ef48f07018c0348dea82af055c08c891112c11d961d685968e33009c412470da43a440c138413387560e6c09988e8840753e401b81e311ed06763408911033a00da099c1370b0604cc10146e3933625e22c1c6810b051b0e20794ae8d130abc9a146419fbe2db231fc4790cbe4fc4a17462f8ad25022314c56923c904ae0df812a8c4f11e428b85690b6a25f444989108c2b16442c9805f0e19183e1cf83b11221173e0fc861a8b9b2d242e28cb68b471954458449b8936290225cc4b9137a076c4e94583855e542a2bcc157100901ae32f806a8ab7195428987ee8a6f17ac29b4549855634ba29bc1dd165114be15583451a5d12e60ee89be8937143c51e44938aee25aa247c9410bc5) (ReplayFast.packedGroup 6 0xfe48df404580061934324864f0186341411e824102e500467e080111f7608cc0228dbf2a321bcc88781cb043d08ce1198045843e00447dd80db1ca2011c7e0842303961ec43808044846712c40088fbb1f8212b47de80c50182030c36e88cd1ca2108c21740119f82004421e821f895a3ef20b9c7ad1f6105ae6df82572ace01fc72880df0e9100460018fc102d612b42588fbd1df6087c0088dbf24b2423c0b94011843e3ef412b80e11eb605b4008421fa266000c6df813f1d6e03e490b4173a3be0534799416b9f7202f406280c302d63d6c46d81731ca203846df803b00c602340018257095a12c47de8efb02f2004438a91eb027e1ee46f08eb72a6a070c07c89371f7d05ae0b581b1a26636fa0b5c16b1f8105ce7e080db01ba36fc7ad816b895a08cc7de40e988763efa022c0db01423942001c00303623ef41498e5102e601147dd80e30c3e01a47e0843d084605ac7dc825701d24bcc2a683a708c905ae0708f5b011a095c7e0816f23e103a67e0842306ca095c26f80e91e6613e426b8fbe81d33f0421180e11eb6095c13f85fb01d203b424495571d6d01160b980e11eb60a4c728808d1f8206c47de843d00d2000c02983f9008a105c20d8fbf06e255c424983b709be3ccc251816b1d6e4424a99404582e6038c7da82931ca23f040d88fbd087a095c10f8f8f10ae011210fc1730006095c06280c1017a34141fc8053095e12c425394b520ce1f84328858f08ba1c6c1dc86f10992041c266854b02ba256a0b9c2931ca23f040d88fbd087a000c06280c3017a36fc18a8f5b11b63ed40b9821e867b0cf4381442f9f82182c1d3c7cf067b45140e54173817a031400180c303623ef414983151eb6236c7da8dbf1ca2095c0b98211a2b208420b9c41700060a4c7288fc108363efc2118fbb06e2124c79981b11f7a10f403484b11df605cc93843159b7e08cc7e042cd9e6655cc7df42939f82000c0d88fbd01b636fc06e8f5b046712c42548efa844f443c0e541b1895a000e7e080c50182030c7e1843f000615447ad80e1119a03946df8e511f6a06c410fc2571f823e8410841b18006005c7de80c1018603147e08fc30aa23d6c4668e511a0a106c2118fbf1f76138433540178182030c0628fc11f8615447ad88cd1ca203940d88fbf043e005c30f421f83623efc06080c3018a3f042a88f5b119a394404680e11b7e018c0728fb5087e095c10f82411f6217747e38f03243614a48e087d0843f030406180c51f8215447ad88cd1ca203846df843f04ae215c41a41b19f8215447ad80c1018603144668e51087e0da47e0841b04ae23d2001cfc300063ef41498e51059a3d6c07080e5007e09bc7df403f81c236fc0728fb5043e3f0421f8257002e11943e68701106a0904119401781ca3ed4070808d00d23f0421f8257018a030405e8d05082e108c2ee85d91f763ec41b89247002e1d5c8a591bb22b246bc91a803f02ee3bec02f8f3301fa1c2a00bc24100d2089c7be81b1002e3e3c49b92c913aa05dc0bd8f3301fa3bea166c08d00d20b32171c1711f8210fc12b80c505c61f3c3f68465082e106c2118fbf1f760cf492342e380e6065412b8fc1228a4564ab386dd02863adc07a81cb242e3eea10fcfc7043e3ed407280691eb60234166cfc104ae1eba10fc08d00d23f0421f8257018a0304682828b0db61ebc3e787cd0f963d6c8ac87010f7a020c18a80e1007e05ec7dc8f331b7e09bc77d803b1f7e03f410f8417084604ec7dd82e32b12422449b429380063ef41498fc2807f36fc6f0803f1f1d0a4e7e0843f04ae11ac06e8f5b00d23f0421f82570f9e1f2c8a287a70c750846108807a80073f047e1843f04ba394406d80dd052636fc7ad8fc104ae000c25a86dc8007018c3e787cb22b218ec00180788527095c2358fc084bb3f047e1843f04ae023425a8efb00ca05ec12e426f9b7e00ec0318fb5011a3f0421f82570186106c3978465249e08f412087cb1bc23ec418a80831fbe3ccc18b8fb884bb1ef438887cb09be119420b841b04b9095e7e082571f8a0fbc6df80db01c212b47288f5b096a3f0c2a881711df601947e0843f011a4aa438884170836137c12ed0731f7d095e7e08fbd07c63f12122c3ed1f8908ce2ee8fb0843f028c1208ff71f6108367ad8dbf0dba050c87b8eb6837b4f54983410183ae53aa040c0272b2501c6040821f0f02048caee80710be24c7a038c071037a2e04040899d26d2040424d80190102087c3c08123041a5772080c8590f4606f45c08081133a0404279421f837a2e04040899d274e4f2c0388569052622b4af0420d8a0e3cd20ded3a70c2e4f2a040c50701023cd4aee8027041a126c0de8b81286a08ca0dec50701023cd4aee802722fe198c4179063037a148486182cd0a0e020479a95dd004e083424d821f04671e04ac9860c843f4f2c45693a6837b4f2c9d3850701023cd4aee840f1d0a1f7c32584850be2179c0de8719059a10cc217823900b209ba106c21f0f02141c0408f352bba0834306421fa7964e9c28380811e6a57740138245286a2e048bf882f20c642ac2b480bf04663bac1d886fa841b576c27940818c1a087c038820d13e24e9c20b84f3051a075c12b87810ac61714983825d10161de4a1882bf054a020212bc20d13e201c427981d7051a4e9caf188bb0b96095c3a6822100ea))))) (q (q (q (ReplayFast.packedGroup 6 0x1167e184ad00c6011400a859d244a3942022cfc3095a3ef401d8fbf001e011475b4063895a3ef401d8fbf001e3adc1ed8045896254d477d9091256500ee01d8fc0807f034c7e08dbf00c600040228fb902f2182401f88df13aa3ec2022c28905cd00ee01d8fbb000601143799519002e36fa022c03b1f76443c89281cb008a3ef200bc015002d00ee00a803b1ca1028600f82b31d8e02ba041d21900f1011625680771f85010619e8edc802b3f040078eb7008600540228fbd01da10f40204045801e3adc021800307ee12b425a8fc31df601dc075871d0e0243b476e80a1022a3eec20b848900a63ea2020c42307ba011200acfc1001e3adc02180031b7e0e1c7dd804106da106c00a8fbe80833f040018dbf070e3eec2ce8041095a3efc7e18fc90e0644d403bc00f1d6e000c25a813e807700045ab401586e2026c0018001011a020c1ed83f307f23ef46df87831f823f14ab3843d029a1bcc3e7910f07920f3400a859b02e6114c77d84b11f8600ec03b8f5a8107003c75b80030106010425684b51f863bec0bd92b1211e1be4ab381b081073f0404181711b7d020e0b58fbd087a003c75b804306e2000c03c86f30dfa443c3e983c9002a05cc77d84b11f8600ec0418f5a8077154401d408386e23ef40b58003001e3adc02180790dfa1f4c21e86f3221e0f2400a81731df612c47e18069011a026c000817708a601de03b80831f7105de7de843d0006003c75b804300f21bcc88783cd0b363f120b9c00324b2423c21e91df1d9e3ccc7e191fd092505c6000855882d744cc2ce4041895a3f0c0b5907309be3f040078eb70006000421f84b51df61db42318171008105ae1ed8001082e10b472881711df615640b54171801e3adc001817b25621c743808f56827f54dc77d40ffaa32477440b407f80060f6c1fa8dbf1f8a03a43e7915900fe04fca46400f81fe003a074c417085a03a4232403b8006559c01d86f911123f0a0b5c4b50b39051e6df800300fa559c0a3415788b2036201dc0030076559c37a86f90e021cf40508fc910ca105c166414d9b7e000c8ac956700fe051e7288749027f462c3f5400f801e0472072c1231555011e14f877b222901064148e508023072c02384230869003e2658fc1001e1334008400f9f82128c7dd800f0912000c00089ff249636fc02095190de61bd489287ab10960e547de801508ba12b450384b51f8614a48ab8efa801f00041ee83eb1f7a003c6df401189463eec0848003083e108c2108e51244a36fc1f589db265e2812001cfc10002000c7ad80e5034a004439080031eb6060477d8dbf027e3adc07fc4c90239039600181a91eb5004607f80e51df600447dd8dbf027e1b8475b40ff802203b67dd8001039103960018f5b013f060400081a4808b215c0504011800200441ed83eb011236fa008ce5100063d6c0088045018e483a022c0031eb600fc21184670f9a1c0476e4011802236fc7da8e51008a108c38187c10f9e20d441382411f8e3ec42ee88131f7d01167da82111b7d0046728804500a23e3c7e285810022027c1fb8fbc813f108c0238365072e089c3d440738e4e051a01fc441087e3f1c48d8fc2800700040018dbf007e3bec09e81bb1d6d01160009078807f3f140018dbf1f8212d489984b11f7a3eec7e183df093a072a00bc7211ca1004600080888007065403986dd096a01cc0ca81431d6e1b7407a8fbd023a12242518fbb22ea0d9408c80551ca217ec2118fc0800302f406080030c92005c7ad80011ca2036c6df80110286083475b805502ad00460008e5101b636fc06f80111f86005c7ad8fc104ae01147d8803f04c2378403f81fb0df9011603180910f5d00fe0008e5101b636fc03180df1f6a00447e180171eb605c47e08551087e000c32686490c9e030c68281cd04761eb41898f331f72023c1ad81a2800300447e180171eb63f042a8843f04ae023401f84650f9a1f2c38080a1000218ea01fcfc108463eec04f8fc1018a105c20d92471f7d005e0088fc30006031406080c3119a03947288fb501fe3adc00b8731007e08f412080451f623ccc0bb81cd047603b4685403f802e1c0c06080c3018a233472880e11b7e00ec04f8fc1048e1b640518fbb1f7e105c923401781fe3adc06080c3018a233472880e11b7e00447e18257228a4564ab3813f1df612d47de80172a6a00fa07fc0e101ca027c0088fc306c63ccc0bb87490182030c06288cd1ca202340708dbf00763f040088fc3087e095c8f5409f89be3f040088fc3087e05ac728808d01fe3d6c07080e51b7e3ed4031803b02e6005c7de81a1096a3bec10f95751e6601140a6809f1f72020c37f421f80c60234884414d829a000a0d0c011002e3ef47e1817b033f12d477d417381fe3d6c07280e102d639440088fc304ba09bc7de803f807e3efa07fc16b1ca23f040088fc3087e000c12b80c1032a15440b881a11f7203fc77d821f1f7614b43f687f3226a1cfc959819f1d6e05cc36e421f8846512476e41a180223f0c0b88fc10aa206540b58e51043e067c0d0835b1f6a038c6df86dd096a0b8c7de421f80223f0c7e08257184505ae7e080111f8610fc00180c101be03747da8f5b0aa205c40b580ff1f720d6c0d087370fd214b207fc0ff05ba04ea0b5cfc100223f0c06e8f5b0aa2036c77d86dd09061cec8ac816a82e7) (ReplayFast.packedGroup 6 0x2ea210cc51303b617a41c882bc842b17c42f142118fee399a106c9a1175a28da101ca2108c6289a0fdc69d17a61de4adc41cf8ea62a0a0e6c3ad0149072e2b185368393133403841c79d720d4405941c38c5a06fe0138684837b42c410b93aa8377158c4fd81db0b8a44aa0dcc1bd288906de32c82190ee61a7414581d30f1653bc13641b58bd2144436041b19446043c50b41af84ca0d7a09fd5cd027d00461ee8010834b144c0db41a3804a073a07cc0f91f6d04ce28594fc8197032c09941a1806215c2003c611000d067e32a87ee829f0a240a741958ad22f12082c1b90209063e280853083030aac02b837c82f3085c69e4177804e45fa0bad30102c101fe03f92f882e7096431141718ad25734073893704c6573a0b5c5b10a9101e62fe931e808b425411785fd0b7630842b7820f28e6468c03c8f1f11d21a84022895082d30a7432841638d0e4fcc0129414829b15a47cf837f082a035c06280d50c81051e1928297045904fe02b82d6827315ac10141338a3e0ef2096c1db051a17e4574412585e6000208ac2fb15e103fe2258a4e81db105c0e340eb87520292074c51d1b4d034623c8372817304f46be40ab8dae515a054d4d50b250266334927680c74c6405480630ad21b5c6b090b480c74c642b486d700c6197428e86ab013209a48c580df0b2a0ec4057409980c61d0436b85691ac21474ae685c1013214ec06c40a992de018a04cc063035e4c6414c8063073e0ec42b4865d0a3a1b5c35595cd013223f4193409f8bda2082031c56900c6027c2b4931929b602a428a8bdb0b420e62054d5cd0dae02a406280d50b9d02a69b18414813f039ca5740998dae4cdc2af8b14812f5344a9e40638ad216442b48593099e15a404b8533099211fc03140978dae012c7f1862280ff0cdca974079a9b2453a03bc68129c10096855802500b20a3a012c0770dae146436780250d3e01e403f82390df655340ae8319095e02e2041c917290501fe28c80770dae1b3c01286a3081e01e43ef88a704720a1c0fc407d96962bcc57381dd161101ee2a08b43171a075c5fa40158972005203cc519081e414c2ed8283052a179c2f284a102b6192c0fc84fd01520f4203bc40f251201dc28c91ed04d501de28c832500ee103c45380790d56013403d827504da02ac2d6862080f7103c28c832500f21aac43c807700f60984944407b809a190c192913904e21cd405582290c4101e636b86cf0dcd01de28c85010d29018e28a84fd1d0a3c7a02bc56901ce07840f195cf082600da024c46f10790116059848713d100fe332880d0b5100f628e936c807709dc3c94039865e1c6200bcf5110161de415c86330bed00564eb89e103ae272a007c00f0cfa4be400184d30cba0f6c16085830002573401e8015004e0ba4570859f00760114580803f1caa353c72e9055002e444c01b86f30072016c03e84cb000a043c59b4045802a003c00084d30cfa009c570859f2b9a000c34082151bd6117c0c7403f801e000c00a802700020b042bb83db007e374c82a874b102a175a01fc015004e15dc1ed878e802f1a040e18b192111005601e800f00020b0400183db1be6005c01d8e63002a3f8201ec00f25f257342c186810cba015c492830521a62444a5582ea8077003c33e92f92b9a070409980a4802f003c2c192f900061d2400b81271fc5005e00b8139001e000c3a48df30cfa4be4ae6800100ce160c32e83db1fc2024422f83c1099625cc7db918b1ee23b248138e631fba050c3d7836d2052280c25d8132802f003cae6868108be0baa00ad27300f5003e97c800307b606fc007859907a6099c1608783002a025c04c809b01a23f84812901d1e8655a422187b5228a423c87c8f0905c2402c0ba89d4802b1974007856725f206fc133900311d2468a007c6ed25f1000e1fc80a4800300041ed80171b7e011401d8fbf00060fcc7e08fbb2a321bf43e9890e8003005c6df80011f7609140418fc3001e3adc00b8dbf007a011403b908f0df2051a000cfc1008a067c00180171b7e3f141f7800f1d6e00f403c86f3224a4564068804506de00547ad80012562477c0bd8f331f861154a60803f0249011600a8f5b013e018c022803b1f7e3ef403f953500921c743df881d09be020c7e184e31e6600547ad817f07b617540b04083802a3d6c0c280012299012601d8fbf1f7a3bec022807f2a6a0f6c1b4844300c6003c75b80eb00d200547ad809300060004958812d1d9e477cad8816905823f0c7998fb924523e3c02484010f821b7c0da8fb111ce341c18b854702c501fe01d8fbf06d2110c47987b080c73ef401d8fbf001e3adc0018dbf007a167404140459f82105c01d8fbf002a3d6c20d84191ca21dac7dd401580020054728807f1f76011420b8828808b03a477d8045096a018c00a8e511f7a03b4912859c81db00ec7df8369228a206c7e04045808a3f042a8803b1f7e1f3c83e40e9801e3adc0228fc10aa200ec7df844508d21d643e7407f80c6005472880451f82154401d8fbf000603fc5044063808a3f042a8803b1f7e000c0318fbd00fe3eec07f83f71b7d01fe0318fbd002a39440228fc10aa2000403f882880c70f6c00a8e51008a3f042a8803b1f7e00041b480e91f76206c8a2806281d300ec7df8369008a3f042a88445083211943e791451035018e3e780e91051)) (q (ReplayFast.packedGroup 6 0x247c684892080b301640468091110e0194459888f010222040eb82510ec242c406c82be8103227402c8887051a2202032c4cd119d016646784cd111e016445c88b300ca218202cc88f00b2035c46788d7112e1b341929585113a035c46b88bd1182233c366866f11660b244304059911e020402c88b301b3043c430405981ae227446b888f0102042468b878721621e1445e88c1119e1b343378861058e016406588c524fa220206bc89d01ae022c34a88ab027e231406c88cf0126083c464878909a6229206bc0d9112e035c3c2879d065e431443040d9919e134446040d7811e024444b83071139028e8038f6b06b63fc2043c08b01b20b0404780910fe23ce446680db01be0b4c16883ba81033b2c68b4065821e1f9202cc5111155014e0cd8f1080871a0c0084029846a1b4443489e70bc9007652c958f15d9004e00e80130246009c61a401d803a17ac091824f149e03c452c401d8cc61a442f58123004e093c0b14013802611342f5823d02460074014888b03a6068c0a44029847a141c03893f30cbe009419392b4803b50541a58a56802702040914011803a002417980110012132408240118022004c0a584cb0012339c2648043154e211401481230bd21f9a021c4cb1c8a08f47b680431ed21f142028f6680873db40218f6707d23dc2021c36f280900a6553812318cd004600484c905f206a40828e9b002639140148f6900223dac1b48443008608f47b6841b01461bfc3d2840080230024264810503520be400980291ed23914265848900a6557c00840538012132c0a584c900b204140d482f9002600a47b48e450912014c008cf6700223db2029ced31232491c02980d701aa03ec7bc895a80b30ff4264810505f206a428b8b47105a021c1c18ed3123224dc029814910e22aac5098a11141617a41614029899206a4265800908ee08f432f84b5096612b4014844f20e60efc30c8afd0ade20b49718ed303ea2ffc15a40299ed63bbc7b7817b1d360194722804300523db2009c5a50296132c004801302120d6402c84a30992041457a8aa70246055a02cc00905f1004e00482f90992052c26580090b4a06a4009810515ea039455340138352169404a955f1da601644148769006e0304a41837506de04ec43889ab07ca039c0094157935631346458c7f182a0f3c5e54155976e1e320a5c009010a052a09ac2f903523dc4082c241024627e2042c0190cbe021428f92b4810b217c265800910a22d1c2a1406b912221440a540618012048a02ed3ef03d1007626481a88013007c1578009003a0462028c09b069d0076004805d00aa007428f8436803b1334004805b0292017402a84c9009e0bec0d482411eaa3d9c7228d9f08c23dc2004c01f055e0ab4155864d0d02006423b84c9010a007401181f700a2018416584cd105a01ac9f884cb001212b40a4827525c6567412082fb15563dc46cf83ef1ed90186028801f0c9a11dc04281f720e6178422b80230d02132c10983d880a3007c042864d08ee07dc01184c9099a057c0aa806104b2017c02884a509961a84082953d082904160e9864d055617842f882db08ba2aac013955b0209018600f864d010a008c23b81f702be055411784cd003a13240a48061014e169402c84cb155604d42f086810ece0b3c26381570482210209ad541026905562f185390bcd0186042801904ea05cc24f84cb02aa01820b9c4c90352021423b84a500a613240fb8149099a132c555824107cd057e00f82ab010a007415782ad0c9a1a0400c851705961ad441685a127e2002446a8274810b007c15682af0032057c139803702e60dbc26684cb100a13240a481a9155609041f39225180a02120b9c01f055a0abc00c815f04e600dc265880518361324266814916662aac86d81a905f6090412283d51655057e00f864d034e007c32682ad055e132415580370766057c4be8173095a1204228819508ba14fc0594105820a2aaa0cac2ad03d105ce00f82ad055e05ca0afc01f055a0abc0af8173874207a20afc01f02be0b7415682af006e0ecc32684b5090202cc0f441618572296a0afc01f055a0abc01b864d0d0211dc263837706f2179c3508172820b1a2c99888310ee2057a00fc6810032474457e85750ad215cc12384c90996095c08294ed1d8e14bc11a854916ba2f7c00f803703da4d2200fc01f27e20582082c257099a132c12384c923a215a457e81050a3e127c0d48cd500a20bec3be8ec9202a37cc7b8814313f226ac1c689ac820b095c2658247099247442b985690aea2bf4340801908ee129402f819504ba04143449139006d095e2668afd0d02006423b865f04e6095c08a886284bb185c0c54257899a132c12384c923a22bf400c847703ee095c0d4879302922aac120857304ba2f7c420425d8ad2091212bc4cd099613242b4805900a6095a123d1d115fa091c26584c9099a15a408c805b009e015412bc5af048b06a4122424795fa133408a41ed803211dc32f81ed29da3b1c11a84fb02ba1b9c416886300be2f520f6c191243a440c0f6424585f640d43be87eb176104de10d8e9a805700cc00f802b006219743c84115826e0abc0188681022a2262120cb79137108ee32e860f0955073e0e78a588467009c345422d8ac617141724185802a47a420e81d90361055e0c28156844f449c778421fa916) (q (ReplayFast.packedGroup 6 0xcc02c80ed03010206006877100b223fc9d582b903862402021c915275624d201fc7850ee2023c048862d06120ae448a4033801a1e1402c808b011e024402188870026231497c81d3007e03640df862b0cc218b401986270612253a01fc00d008601644438013118a4be40e987710ebe223c04088c90cca4eac0df81cd007d02060068043111e01644438013118a3c1c39280872345010e10e83270086020418688c88103018c02c86650d0a171c26a8aa68087016409182ab23ae2bf4464400d911e1e143af808d0122345c006804312061e6407280df25f1010e021800d02f61e1404081d301461d9407240a382f6003402180810f0a345c0514081882e1e1468b805909121f8c3b88803011e024c15f82b92756042431b86390c5a24d4040802701ca162483583830d3610c4275894e808700343c28d1702f61dc44a58043120602bc9d58009126902be3c28d17001a074c97c80e50147076c47140438f0a1d7c04680910f3200bc10b80e4801b05ec3f187710ebe023c049808d0122010c00680a3015e074c15f82b9021218e441680b7005e09540f4897e816f023c049890702e6242a057c00d03c5028e006804300b205ec0a480878ee21d7c0e981c52756502401fc939005e2402006c04302f6003401f83ad03cd00fe0bd8771113a00340e982bf02120ae431c80430ebe0234048882d0066242ca5d88f080671f8c3af808f0126023404884eb0d360954443400d82f6010c00683af0b2e1d7c0468091118a1e64443400d81161dc40bd82130cbe003401a803308f610342b9839d070212cc195400d81161dc40bd80590426147c02187851a2e1f8c401808f0126023405186370c720a7c01f82391196003475d872b02c60e0c1d18027019a021c00282b70b12393471e89870bba0c5c2768e4f0892392a043c51f011600fc11c872b1d76232c047809301fa10b474882b71e5d00360458213007e08e401b829f001a02dc0478093021203dc07a82bf010e45bc3748565015e3ca43fc8d951e7a050409440af8cbe177c97c94990d02058a043c08b047200dc07b80590d06023c04687551c82177ca0482f8807f0a7c31b808b020e02bc04387f101ee00dc97c803f02c502be045808f0126024479d85e701ee090a043c08b081210b42cb8163007e00dc07b80af21be0c8c061808682c7074402c4107853e18dc28f805901163aec0838163085a1cac01f81d1824624fa0b1c09301223e4c15b8ebe820f02340488e49056e001201fc059004e022c01883530aea074418781ef119217c401f40a380b205ec4179063106e20443f187850ee2022c15d81091d76028c325847d11960c3c11c83530be207bc083802703a223243328b992a3e058a083c89d00b2048c49f93692a3e2652051c17b0ee2016415d81091d76147c0218683094a08bc083842d05f6028a07ec08b047200dc21680a30746197c02c831124620c5c07e92cd0dd24b3c12280c5004e22bc1ec82470c8a2fea123c89d01261944257868d1f19028e44e808f01263d049188317259e028a083c08b0ee20164109865f011e024c04681071cbe39042ee85df062e39943288e5b095e398435794090246310c4ca4107811608e401b877100b20aec08482130cbe1a0c12381070eaa177c16c82f8848f022c11c80370ee2084c32f8311062e03f412288af0d022fea122c05902462312117c17b0a3e1dc415d8109094a0e8c021822f0122023472a80590d060bea117c08b011e024c048842d1e76179c7f492310ade090c7b08bdf01fa3f9c3748f010952376a109c64f053a0aec084880503ee23f2021c89d02f620ec3d18771011608d40218b2109ce0c940458695019608d40e982b9053a3b1c5ae817480871dc40bd80590086032e16b81d3057e0ae4084829d019604fc1be417b82f622ca0f4c69b09d505ee0bd81e90fc6023c0498d09115607b445c41f59296345c48e41ed81161a5409d41e983024be40e98195110e068e049808f0fc634240e987850ebe2274046809104a20a3446e88eb11e2345c01280de832b1d7c44e808d01222424128828d11d906060c0875f113a023404888870f3245dc46e41818fc61e1444e808f012602444c189811a12261c0d18025132a0c1c4ac417b8ebe0164329808d012205ec0ca8513030207a497c890d0bda094c3fe828b0d22102c4ca41e98ebe074c01788868303105c0f181d30301078e0a480588303105c3b8818103c64eac44a41e38fc61e1444e808b0122249c489806520ae015c48a4181882e07a40b4c7e30f0a2274045808f0122249c032865d0ad2078c0f081810df624541838931061219ec0b441e9882e1e1468b88c50116060444b4195882e1e143b8875f0116260c97c81d3005e242448f93ab1a2e24ec0c0894c805f0234048802e82f71f1c0a588b282e714342754163913a023c0498091132a528c4ac8025130e3424a04898282bf199485e415780b20c0c47788c88297024c04685e9085104ee06b888e820b0164078c123127e4eac49340e5924e345c4ac40db8fc61e14047809300ca039468b80da81cb1f8c3c2894d1a2e019206fc9030fc61dc43af808f0126023404881d304aa0ae434d85ed0c72252c2758f9f081e253a06dcd09129d0196047809300c903663c2808f0122035c48982a71229035e3c293808103252c065894c80cb) (ReplayFast.packedGroup 6 0xf65548033928a00cc04a8a8c806702440028aa7024200cc42d8a51143e171406286c1003217a401e8a9e818b29440488005154e076c26689ab0352047430282091d29025650f80c5012a0b042cc92fd03e20bc400040c58032048204aca670122001450f8aa70b8a158c334812108ba00cc0488005154e074c42d8b290bd24c0412486d3143e196c5288a9f01b600f42bd90bb14f62a84551955b065e0a842378746808f076c334809503e20a7c19880d9022e011c062814481b30cc414f86690ac619547f790c110a6215442c81df03aa15fc3b888230efe203c3d185a7222a03bca5f835f06d604f40b680d8818b03bc2f9813d0189048650f8121154e04b45a7803310b608b2096ca1f01220014019885b154e17140e58a3882430014048411f8ee20a74a18403380662942079c69b1fde14f493b88550416203c5cc403381e629ec0488005154e0a8450f869b0066076c4c640f381e6141c048865b0da6369c51c40f394a2287c0488005154e4c1c405877903b20afc2e28a8d025a07f40a189aa812303cc5538aab024603cc5538aab0ca6216c1198833023e25140908821025e02444d5412f954e17a422e8a391556009c4508a51154a2a7c546812f14f600942a4955b269504be3318233105e418c4188771004e1d4c94690b70072035c0ea84f082432aac5538a512bb6287a08fc2331062009c55385f914a103ce55580f3004e047c11e845d00c629440978845024104be22e8aab046620c43b88a1f1942018c097802514f504be555823310621dc450f94310c7215a45568aa3107a2a9208fca5114722aac079823310621dc42b495cd0cba53e42c981d305720a7430a40f394ce03cc10b8aab250a2eba079c45d14ce29440de8aad10aa05e49dc936881cf53e416b81710149039676d818a81930ca403b40c785621f2205ec1d3039d02e64248a0d2b26258a05ac12314b502660a4939714e1025633686970375021e0d8899e8017429c2aa400589a6002c2b4933b000a1b4c05c867509a625ec04394e31e9e259405e845d018e21cc9a48063099a01c48f39209051619740548591239a047c1c194ab05de0ca430d85f1019202d404a809915221f5409740b5933e02d450f40c9aaba0f9c0728a1e818f19742b3886b0b7902f632e82d50e8a15b43d08614812b554428d8e96810f008c86995050ad6540a002c56900320012015c64701650016369865d099a001485d8136800b02e40318f4f035213342c9811d0b221b4c0798087015253e432e802b026e11744bb81650272025405e80c7019244dc87e870d026200147458ea91ade3b343828e92810f1b4c32e8da701ce147c28b8086826f164436980a929f219742698fa922c60bc4591800b059e4a92073c6d30cba369c2b485912b9a038c21580e682670cbc00c81b682534e4c0c7411b84662c6a083c66926c2088c10a410585720a7c1508a6281fb573413140f5973607c458040f1853256d2076c753151503963e1811d1d2d038e2b495cf046a044c1828f1e81731b4c17891628103077404040b582aa02d41f383ef07c602e46b340e1804a016206fc2331062009c32987fd264a2ff2049c33f0f2a024a06dc85b0556369c19285070d8217a454f823521761f649ff80fa801b003478140d9801a33ea06bc00d02a5033600686e48197003488240c5801a4aea05bc00d255102be0069222814700348d74093801a1c4a048ca510122076c50f4091899215dc22e802701222f345e08743177e181408d8bc302b2103c0128b3f06b90246013809102ee20c43028e8281231174639810f26a5023e12c8620811b00843a4408b841a004c4fc40898722076c2f482190c6e18e42c59365034902062f585f680ff1ab422e8ad080cb1b3c2ff807e80b3079c0a44041821e0a6a010c041011203847b880e31fe6031406192251cc634ac86d8277237e00840118f9b1d920f6482085990e0606cc89a80012566080478482df097a16da020d027244a398c80e95110082405202bc19b157d00fe1c18132806717149c8402f85f604740d48241026d007e29385f32661003602c800d106208cc00f88e1001a20c482e8058803f00344188156801b00bc0068059007e074c019813b00ae14bc0bb82ab003e261202bc03f03a600bc09d80590292010e1a38206807f003402c803f00ae00bc3b880650102010c48980cb0209010e3b8805700ca0204021802f00b24eac09189270ad204fc043d505187d020648f93ab1275010e0218065005e1dc402c808b04c603c2032c02f001a1dc402c852f02ee06fc9e689308087003402c803f807e1e143b8889d011e010c25f8d171225015e017806503da015a032c0810126023c3f18d09091200bc3b880db00ca14bc9d5893c80af015c0488057001a1dc402c8105007f00fc0df4057810200cc0178771011614bc02b8104810300cc01787c701160204043808d00ae22ac0a588c4811b021c3e38785011a03940a581f4811b021c04640918aee00cc244802f01ae05a406c408d891200bc0068059011601140af88c8810f07b401740818126023c3f18d09091200343b8805900ca262c9d58177127900ce049808f0fc63424244802f001a01640f181ed0066036c4c58177040d00ce244802f068e07b406d402f8ebe00cc0438081005e06040ca81a325f1021e0e992f903a6)))) (q (q (ReplayFast.packedGroup 6 0x1c428885090076435409e8a3a801715dc05c81230026037c029800b007617a41198831004e00940a4803d01321a04391400b811608cc41c87fb0e52009c16082fd08ba3c445b9800b13b1014e05c812c801747ec0cd8053001616e40be85230125037e09182331062009c32983c70ffa410c1c181d30d2600ec85581488173117426480e10246009c2bb80df017217ac51e89a1278e28c209ec579099611e42c2413b871a135401940df804e02e406f40e18aee038209cc9ed0ff900f60918027002604b43b18a3b024608cc41887d7004e11745248025007651b485c8d6b007a25a209bc5e9185d04c622e803b046620cc32987f501be27744b3850b2bb62cb2097cadf0d322b4a096c013148104a6365803a8243009401d4117a026403c2718f3e802b00540ce4113802a20fa086c01513ed040e00a822481df0054238406f802a01ba074c0150fc1035e00a900281a300549f040c5802a473205fc0151b4d023600a8650810329fc0878a4c80f716c4396405f8496152411a816b04522c7a01ac97514c100c628c803a804301ec341803511de0bcc0408021006100d603d85690d06023422e92f9017e017c1db87171d72044c61085f125aa434c0e995cd01c609641798034817f029403d408d91de01ec341808d25f211742b480a50c0e02a48d8804b295e02cc1799483001e277a046c07b0d060bcc2b4845d25f223bc073860703a608141a881c7016617c40898259006b00d4040808c81332f3c2fc8b7a81230134538408395be34445604081806602042e38b0c81034be40e9803315c2009c2e98b0b250a2bfa01ac801145a4b044cc40318ad20e9401980a513de1512015d2f90d86434ca5780150ad202a422e95cd0166188c0418334801f003c015847f013100ae00a800f0cf21a842b480a92b9a00c4383810325dd003e0408569001e178405995cd0056029497c8569001e178c0e088e907360a04ae6856901521bec35186a1014a27a4094815d11fa0c743cd8f44801f00d401586a30d4215a405480a525f211fc00786c513ce4c5484f8128806b0054052802b01021a842b480a925f25734059811303821bec474850309fa040c25787068057020405f94f9295e02cc00a86a10102034401584ff017e4d44a978035012202642b480a92b9a0624144891706ad00ae00a80bf25f253e4a57808101a2422404880990d461a8427c909f005502fe00a808101a2024435186a10ad202a4052891910f61b24089850308063fdc18c84af286d026635085690152026435d887a8133005497c935121121ae4a974091810215a405286a1015200c4850809102520bb404080d10ad21a8404884fd014a13fc054803102521e6c05986c7038d024697c8cbf0d9e020406880a521420244018898f0d42005403285690166191c3d9835081231a842b48503020612bc2da40818d4215a405492f92b9a15ac2078629017e070437d80372a9a3a140d0815d0b5a257c5934065ab9a1a5409f403b80760194567407f871e00ca01dc0150102026454982331062024403f845d15a21a4401d854d02ce22dc5658abd049e30f451f8ab10a3a096c4fb8acd01ae2a0204cc03b00c60262048c03b012201fc5068bb508ba2b4401d81230466037c417883b0bd617a483187a316aa2f4436b851d01b22e8ca5e93a92519027641d87a310621e148cd809d294502460318be88103018c01d407f899200ea032c4d10077295c03281c900ca00145658091144a076c5648a931362066c03f8ad10d2200ec33b84c3057e2a042f5877101d228fa01dcac9152626c40cd8065144a0014565807f15a21a440d480c509b200cc2e88075010206d46d68a3f15622f8c01d40e98f3a06ba048c07f152601945688ac914da26c41e784cd018901965498ac9159e295c032809100e22af49e389b0812302645658013001228fa032c065150215a452b809125f2074c942940914d9024622e8ad10cc61a442b48a5700e203a40a481d315622af426085ed250a28fc0488a6c81d3573455e80e9147e039c3cd813881d31174568931d01d229b40bc824d250903a600a8569074a00cc22e8ad11cd620ec3d190ef0222043445b88310fae1dc401382ab0d02109c328846d144a1244a18919d070a0a8c06dc1990195019652b80db03a62b3c3a9877910760bf4119809900ca131456840db81b61d4c3bc883b159e08cc97c809881b74be42a740d9802a03a2063d5cd0f3615a423b851f11261092062c10f157902660918aca812b0764a694091864a152411a8c3f06860d049ef407d868605d203dc04d024629c2036c575006208e415880c7017e4e22026c2c102462a5c22e82c102462b7c02682c1024623bc56d404d858201349eb85f10662199c93b828b2631013609184f702460cc43338685253220c4417877120c62b4c2928acb088e026452d403d887610641b388f4802b0f2c00a804d11b2196c179865d03ce33d4036807d08ba51fc03d83311a39005646c863d0c86196c00a827b04f2538200ac04d29a242d4a7189e50cba079c352865b05f621b447c8ce900da00540a0819b19ca1d6c2589336806700cc2688090806700cc2668090806711740198079012100ce01e89ab143e01c40198c8918fa2f246378c4b021e066c02086770f3a309c862919d05560ca46978b76807b024401e82f11285) (ReplayFast.packedGroup 6 0xbec7cd400f801e003400f81d70ad211740318027007208cc41887710572073c31c86c3007620f40764027801e57340a4814d21a632fc01380eb27e21094010402780c601c40a495cd001e05347cf845d001a007c0eb8569004e16440598383038e0ca42f881050ede418c359851b0325009e11980c5023e20c2007c00d003e075c2b480070d06194c0078233055620c441d88330ee21e8c15c86330c7211740318027029204ac0158071013e031403b803b0652511455d883d18a1009e031845d003e003c2b4802510ba00ec019940900e200340eb823310621dc415c82a3054a18b431b82bf10761e8c41c87fb106e20443a787d7004e001c0168a9d15c6234c5638ad9051a46740888d6b044206641c280cb07c2154c2d3402d801a075c11988310ee20ae431c82bf107a01a2015c62f001f1a0c1798569000e00e401081490b2232fc093804b001e00aa00fc063005a022c22e8039003e4be486980c6803f01c40038417001629245228a37110a2904992801f003a17bc19980a2805b001c006802d0b922912016c14900c60144016807080a305240e9800721a6117408d88310ee21f5c15c8639005a014439c80a480a311742b4859107060eaca5791b1016654bc19485f1104a12445c2402d83a6001c22e811b10621dc415c829d0ad203ac8e88020800f23bc03e800700b2001c01690950bfa1b5c0474007805a001c15682ab04b642542fe86d729ae1882016d47300fa08cc4188771000e0aac03d85fd005a00ec02f82af055a308402883fd053a193c41790630016020c15d8bf517722e9c292928c8107002c08481f70105023e047814880f7001c14e823310621dc403e81490016074c0b04007800e15bc062803b0cfe0234236823300fa1174417906310621f8c005812e800f025c12d80970ade01f4062867f011a11b404c805f013a001c2b781a70cfe023406180d3046e07fc049848f00f6306204ec51d0bfa1b5c4c88620813315bc01d845d046601f4005883d15bd025e2b780c507fe19fc046846d012e026403e845d007608cc2b7813110ee20f44634099812e15bc062803b08ba034433f808d08da08cc417906310621f8c3b8807d001630fc56f81490d3202f204bc56f018a034433f808d012e30fc20381491fc6308436b9395298d025e2b780c50cfe02342b78c210dae025ca6340938ade184c0ff85be806b00d453b407d8ade3c1c84a80a923623c1c84a85fd04b2187a032c4cb0041017e0058ad2801b17d402f807d0126019402f809300fa003401d8525076a17c4950409380fa024c0908099001a1494284809300be01f417e8e6b12d2213c9508831107211043f187fb1e2205bc04e83fd09ca13a423a8151223621fc057409da15a288a04cc00d0a4a017c68892a107fa17c475c4093801a024c73588330a1e1a443298a15013e2882049c09300be03ac51140938d2200342a68653006639ac4198093007602640388b2d013e2baa04cc05f25f20084340863e812700342a6820312d1022e013803880fb002c5148a1708ba286c03e802725f2074c262899880fb1a2c418877104bd0036006805f801628a201cc85d004100360318a268017048c02f81230072022c11988310126074c3b8800d00fa2f3c3a9800b185501f601381f3046620c400686530bd256fc09c40398116009c11988311006024c0e9845d001a04dc01c809d17b100e611988310126074c0138803011604dc04c86d7001a027400580391741002e0058577064a0aac03e409d804e08cc418880303a604dc0058771001a15dc3a982b914fa0a74192807d8a923b1c089807c81330034547408b804e08cc41888030126074c0068099026e2a3c006809303a6009c11988311006026409b845d1576003404981d3004e08cc4188803013204dc005883b0f461dc40458a53057257044548ab3054a0a8c1c983890a92083c1948ab706be007c06d408b94a608cc41887710115026601382331062024c0e981f3001a2afc2d18aae812700340a4408b8ea629f2030c3250556009411a938a80a7147ca87872a801b014c006405f8012002a029c06100150056125820f046a05ac02f8b2117be1024300845a801b014c22e800d0246002c00a844b0a3601a400e8329065e1524040c081134d01a69948abe802b003409182331062002c3418e8303a601a411a82ab047e3b1c1078b2105f602b4125832500da1a545ae86f7002901a611988310ee245e4541886f14fd00e6119883b0f46466c8bd8038801b002c006861701c900360918233001600ec004808b07ae048c11980530076002c004808b07b6117452c806914c208cc4179063082e0074ac183290a92024c006896881270ccc19c8b9e80d3019c03485ab1255022e41887d7006651b452a405385ea002a01ec1f905210076119882f20c6009c38c90cf267e17c40944013a5c600ea005c01d0a9a004c0058a35003a1534009845d149200742a680131462048c11988310ee200742a6801305421d4c415809d146d0076096801d00160c9c081401d824608cc41887711006009c0a481d303e600742f485870b1a18dc1c882b9027627b49f18b52803b048c013814903a607cc11988310ee2200c0058577003a161c7a8863705722d445eb93e30cfe280439189ec803b17ac5b48c46801715dc05c8013001600f434d801c807b)) (q (ReplayFast.packedGroup 6 0x260138005004e002426480bd0116013c02a81a90172016c023802905f6029403a8d9e80b7009c004808b00b627aa023c0b90352011a045c02700bf1324265887d035202e4045804785f63db2004c027008e21f426484cb0012009405c845d01160164032805f005617b440c937a81170194064805e808f009c00481190dc2011c2b38cbf0b29011e08a8118804f1334013851f00120244001801f00b201940ee80470d26141c049808a804f1334013409983d61dba013c099001211dc01380588133132c00f800908ee001c2b082ab0132042402c80030bd6500457e877c813311dc26684a500064dd41c1845d013217ac0128027000e158400f81dd0b16201c987802a804f009400f845d012e009a04cc4cd00120162049c4cb0029023618087fe811719540fd403780da01a2009c569006e001c00985690b220ea4002808980c600ba003c681000d004e07385690b2202a42c9845d295e07944b291b100765134a9780b30c060c6c98a830b002500ce1f88032810b0f0c019407d878a00ca03dc3ef006501d603a803280db1744019406b87d200ca02ec3ed006500ee207803a80a7056c01d404b882600ea024c4f50075011e28b803a806f11fc01d40298a3e53d2013d4710005009601384c90049009e04980251db60262012c025011a022c03883ad21550096045808d004a000c0458071011a1a6c0168069003e132c01985d103b6141421c4015871a00ca008c5eb00b1000601e8235013e02140008015002200240734015810a425405a8325004a132c013809d0066014400a81d301ce000c2b185c3011a2ca2000c03d046a0c94000857b0996147c5908051004e005401480e700da00dc0a3831b0c9e017201bc32500da026c056842d006e014c07b80a0804f0a647c14001807a002411a90950d2e02d417982850002019c06280e7000617a403d804b004e011c03e403d807a022416b800300d6031c061809f046a425405a808905ae0c94136828b265a00f403883290092000c03880690b8a067c0064089807a0224035c34500d503262318032811300f411a809f0112573407140898186000c063808881871a4401540898006425405a856303a601c42ab8b28809341c403d403d809208d4192885d227202240788347040e0d0c01e816a81130c94024885d227208d459080c90112193c324864d05560acc07c833b0bc61afca4180e9051211cc055c2f301850226192885d004a2d740ba832080930124001856b25f257342b480fd01ae08c2024c033004a00ec11a9095016a170c2b18049001a01440e9858910121f74a364051864a03c41a38015040d01261c7800c8073014402580390112012204fd319064a044c01d821d0dae036403180c9015603541a1818d0312064417980cb013e045c8c3949f096e030a04fc4cf013d032e19281130dae0364031841506020d52055c0ab0dae053c06740ab80c60c941a480ab22722352064c1830192032c904855d0219033e19281130dae036403180fb26020d52065c0c90306440c7d3834d03064824064c1830192188c35e861e81934c640c181ab01ba16ca063c5e900c9000e0018adc818b000c07a402f800600ba061c003019d02f600189b88173000c12040b580062b82057c003082102960018b3c8147000c2e6409f80060e2a04ec00316cd02660018afa812f000c3384093800614aa048c0030215023e001821a811b000ca0c408b80064ff2041c00311a101f60018c1680f7000c62a4069800628b2032c0031571017e0018ad680b3000c523405180062d22026c0031705012e0018c9a8093000c653403980062fe201ac003153500b60018a888057000c572402780062cc2010c00315dd007e0018a5e803b000c53a400f80062cda006c0031589002e2e18032800f0aac0464003800e000c01040078016009c00740038016003c00e814903c2074c16295cd003e003407583fb01c6000c01583028007002cae680eb003a003c071814903c215a416283fb08ba001c095800d0d061e6c17983511106000c13e401d8016217400e402b90621dc43cd8104803b002c05292f9001e53e416295cd04760082005c00b0122003c00f800b046600244188771003a05240e991e9057d0076007845d00160bd45698adf003a0ca42a491a8803f002c52d800f003e009e03195cd0d061e6c004837b09b9007e0058027005a001c00f814925fa003401a802b08ba2e745fb86ef177900d6073800e8057001c0068683005500b6003801f02924bf4007800d0d0602d401680e7005500b6003800d14ba562c525402b843e0492013c04d172d007e0078007001a002c22e801f00722fc44948b9717ea1a54ac58ba6803f007c031803b003e15a4032845d000e003452c8a5d14c229540248302803f002c52d400f8016003c52d92f9001e28c4007806314b2009c2b4800702561174341802b003e0aac53080c90039007e00f800f08ba001c031811b105e418c52c8a611f3e103c01d95830be208aa015c01f001e117403193f314c2301c99240278ad2001c00f845d023620c43b8800d007202a4a5791b1016654bc19485f1104a00d200fc00f000e00342e48a5c801f003400781e7003e009c0eb800b0d0604748f482bf1d5a1de417b883b0465009e007800b1485007e007800b1486003c0f384cb0d06001c3be800d03ae) (q (ReplayFast.packedGroup 5 0x1c00a89a300ea293c03f8a3100da006c011d3030129001e0008a5d004e293c0038329065e15245264007801200543348563006e01b45278fef10aa203c2d3807d0b52019c42c87a30f7600fc4d180750d22001c1af819b032e02dc0118a54807f00dc3348a4f002a01b401f832f01e500fe0148507017e293201ec009158d00ee004802b083900e6004802b147900de014933c806b1a6c246848b044e0aea019c0210351009e1788026805f4954013402b804200ac08e807103520074019823d065a4b6c0174033847a079c96d8e94805f06a411e81e719c23a544fc85eb098500ae07f80010f8600740158087051a08f48f481850b8a4c1c40587a30ea227d2015c08708ba007428d91e90d2217140dc81fd045a158c4d78333165e0d842ad871e804f00ac0148026800301e4000402d89b60002015c673000100a63698000804f1a3c000400f8afe003a012c00109a601d2011c07f0065001600082ab000a1b5406c8549017e3b1c1548343260255fa010c4d10001007e030930100a100760028000803701b487240198002001452d401589a60002009c07b04210046087804100e5003e2be90e6801b2a4402b89ae800f17a4003400180120002003c01516c9000e15280cc800300d4000801f00b2117401580070019000622e8001012e007c0128003005a04cc01540038006003c2f68058801f003c0324003800200b40418035001e000c97c80108007003c22e81d300ca00ac2f48003003e15a402290bf020e02d2008c0c70005003e04480030bd6016400c8103005d0036016810100d100060008dd1001a0c9411a85490da222fc697831f0c02193c32482b300260044007817f030e014c0468b2101d202aa007c8bf0c0237440fc88d5001e16ca008c601046a0c941368043047e0a6407780110091004e00085491a5e1c3c02180ba802302c401187fe801f08d439a82b3064a0c7c36880c1014e55bc02588fc801b002401e854901cd001e003801d08ba007c14f8059006a00ac19888e500d1001e00f80270022002400d82bf0eee1f7400680070b2e00fc0094007803e009c0088569003e42cc65f802700360afc3b8879d0eee1f7400882ab0d02009400480070b2211b41c1806f092e01dc007804d120a2a4200dc01f00b2075c03440118cb2009400180af057e1dd48588807003640340088002803702bc15f8775100e000c0048029098617ac2be8021003601b41eb80b48053117434886930072028c01d8c20804f023c004c4cd004e000c2658037099a132401380090269009e01384cd00bd009e26584cd0012128c03182f9035202e47b38f7100d60be40d480b91ed9) (ReplayFast.packedGroup 4 0x15003a0024000802115a601c40198005000e2b048f489b5023a27e40088ea900ba004a000c00900060004561807f004206a4004807100062b0c00387c3023a5574277800f1d5100160008a9900070014001801d152d0016004800500e2005c00e8007001a000c56089f9004a0042002c009003a009c22e80070016000c8f48adf006e0014542832f013245e200bc01d000626d2006c003003a28a2005c003003a290c004802a800700240018007001a076c2e2800b155e17a40108016801b00240018a22801700240018a230012000c548800b006e19a400381db26c20064014800914fe02fc06c8031157e003417f4019800600e2005c0030015005e0048071002d002e22e803c8007001c005845d26aa002401b86690d22009c003800b021e000c0ed85c50aee26a401d93610ab602044d68015003d002e0038003002a17142b1807f0359000e0048007133e043c001869b00e200b4005807f1de220243ee80190c721252001c007133e1174517802f002a043c01b86690ac6002c03f8d770fb6201c40885890b4e16a40ef808500064f0a00cc07f092a00d49e14007800e285a009c19b0932550c3eb8012800f006429a8009002a01b40008a4f134601d4003801b16a62f8401193068037)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36236 : (runProg 6 (evenMask 217) (s36236,get4 s36236 0) p36236).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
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
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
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
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  intro h8 h14 h23 h28 h30 h64 h76 h78 h84 h90 h96 h104 h107 h108 h116 h117 h118 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36236 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3775,Z7722,(R u1 Z3 1)⟩,⟨(R Z964 u84 84),(R Z4843 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1894 u53 53),Z5424,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u120 (R u117 Z2854 117) 120),Z6856,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4051 u14 14) u78 78) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1169 71),(R (R Z4971 u14 14) u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5692,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7044,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4195,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1464,(R (R Z5086 u84 84) u90 90),Z1464,Z1464⟩,⟨(R Z2345 u125 125),Z6390,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3373,Z7232,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z736 71),Z4531,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1706,Z5267,Z1706,Z1706⟩,⟨Z2576,(R Z6759 u104 104),Z2576,Z2576⟩,⟨Z3579,(R Z7472 u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3833,(R (R Z7754 u28 28) u104 104),(R u65 Z22 65)⟩,⟨(R Z996 u28 28),(R (R (R Z4910 u14 14) u78 78) u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1936,(R Z5516 u96 96),Z1936,Z1936⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),Z6887,(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (R Z4073 u14 14) u78 78),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u57 Z1242 57),(R (R Z4992 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2175 108),Z5773,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 Z3202 126),Z7075,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4283 u90 90),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1498 u125 125),(R Z5128 u84 84),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2401,(R Z6542 u28 28),Z2401,Z2401⟩,⟨Z3427,(R (R Z7285 u104 104) u116 116),Z3427,Z3427⟩⟩,⟨⟨(R (R Z782 u8 8) u14 14),(R (R (R Z4734 u14 14) u76 76) u78 78),(R (R Z782 u8 8) u14 14),(R (R Z782 u8 8) u14 14)⟩,⟨Z1746,(R Z5329 u90 90),Z1746,Z1746⟩,⟨Z2629,Z6784,Z2629,Z2629⟩,⟨Z3618,Z7546,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3873,(R Z7801 u116 116),(R u1 Z39 1)⟩,⟨Z1079,(R (R Z4930 u14 14) u78 78),Z1079,Z1079⟩,⟨(R u7 Z1987 7),Z5580,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2952 121),(R Z6922 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4095 u14 14) u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1341,(R (R Z5015 u14 14) u78 78),Z1341,Z1341⟩,⟨(R u107 Z2233 107),Z6006,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3257,Z7122,Z3257,Z3257⟩⟩,⟨⟨Z551,Z4352,Z551,Z551⟩,⟨Z1590,(R Z5181 u84 84),Z1590,Z1590⟩,⟨(R u107 Z2438 107),Z6713,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3498,(R Z7356 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4753 u76 76) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1766,(R Z5353 u90 90),Z1766,Z1766⟩,⟨Z2668,Z6809,Z2668,Z2668⟩,⟨Z3665,(R (R Z7592 u28 28) u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z87,(R (R (R Z3975 u14 14) u76 76) u78 78),Z87,Z87⟩,⟨Z1108,(R (R (R Z4951 u14 14) u78 78) u90 90),Z1108,Z1108⟩,⟨Z2035,Z5653,Z2035,Z2035⟩,⟨Z3018,(R Z6998 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z365 71),(R Z4131 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1384,(R (R Z5049 u14 14) u78 78),Z1384,Z1384⟩,⟨Z2308,Z6115,Z2308,Z2308⟩,⟨Z3322,(R (R Z7165 u104 104) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R Z647 u78 78),Z4420,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5216,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2507,(R Z6738 u28 28),Z2507,Z2507⟩,⟨Z3530,Z7428,Z3530,Z3530⟩⟩,⟨⟨Z897,(R (R Z4793 u76 76) u90 90),Z897,Z897⟩,⟨Z1822,(R Z5377 u90 90),Z1822,Z1822⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z6829 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,⟨Z3733,(R (R Z7650 u28 28) u116 116),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3782,(R (R Z7736 u28 28) u104 104),(R u1 Z7 1)⟩,⟨Z969,(R Z4853 u76 76),Z969,Z969⟩,⟨(R u117 Z1900 117),(R Z5431 u96 96),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 Z2858 120),Z6862,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4056 u14 14) u78 78),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1175 71),(R (R Z4977 u14 14) u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,Z5701,Z2136,Z2136⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7050,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z440,Z4215,Z440,Z440⟩,⟨(R Z1472 u30 30),(R Z5096 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2351 62),Z6426,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3380,(R (R Z7255 u28 28) u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z745 71),Z4644,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1720,Z5292,Z1720,Z1720⟩,⟨Z2584,Z6765,Z2584,Z2584⟩,⟨Z3595,Z7478,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3840,(R (R Z7766 u28 28) u116 116),(R u65 Z27 65)⟩,⟨(R (R Z1047 u23 23) u53 53),(R (R (R Z4915 u14 14) u78 78) u84 84),(R (R Z1047 u23 23) u53 53),(R (R Z1047 u23 23) u53 53)⟩,⟨Z1949,Z5531,Z1949,Z1949⟩,⟨(R u57 Z2939 57),(R Z6891 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z286,(R (R Z4077 u14 14) u78 78),Z286,Z286⟩,⟨(R u57 Z1253 57),(R (R Z4997 u14 14) u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5818,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u126 Z3209 126),(R Z7080 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z514,(R Z4292 u90 90),Z514,Z514⟩,⟨Z1553,(R Z5136 u84 84),Z1553,Z1553⟩,⟨Z2411,(R Z6558 u28 28),Z2411,Z2411⟩,⟨Z3437,Z7301,Z3437,Z3437⟩⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u96 96),(R (R (R (R Z4738 u14 14) u76 76) u78 78) u96 96),(R (R (R Z807 u76 76) u78 78) u96 96),(R (R (R Z807 u76 76) u78 78) u96 96)⟩,⟨Z1752,(R Z5335 u90 90),Z1752,Z1752⟩,⟨Z2635,(R Z6788 u104 104),Z2635,Z2635⟩,⟨Z3632,Z7554,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3877,Z7820,(R u1 Z43 1)⟩,⟨Z1086,(R (R Z4936 u14 14) u78 78),Z1086,Z1086⟩,⟨(R u7 Z1995 7),(R Z5592 u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2957 121),Z6947,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4103 u14 14) u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1364 u28 28),(R (R Z5029 u14 14) u78 78),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6030,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R Z3261 u125 125),(R (R Z7135 u28 28) u116 116),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z599,Z4378,Z599,Z599⟩,⟨Z1595,(R Z5192 u84 84),Z1595,Z1595⟩,⟨(R u107 Z2446 107),Z6718,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3505,(R Z7378 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4757 u76 76) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1787 u43 43),(R Z5358 u90 90),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2675,(R Z6813 u104 104),Z2675,Z2675⟩,⟨Z3677,Z7599,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3980 u76 76) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1116,(R (R Z4955 u14 14) u78 78),Z1116,Z1116⟩,⟨(R (R Z2054 u8 8) u56 56),Z5662,(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R u57 Z3029 57),Z7010,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z387,(R Z4142 u84 84),Z387,Z387⟩,⟨Z1390,(R (R Z5060 u84 84) u96 96),Z1390,Z1390⟩,⟨Z2319,(R Z6310 u28 28),Z2319,Z2319⟩,⟨Z3328,Z7182,Z3328,Z3328⟩⟩,⟨⟨Z705,(R Z4452 u96 96),Z705,Z705⟩,⟨(R u1 Z1672 1),Z5224,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6742,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3547,(R Z7446 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4801 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1830,(R Z5391 u90 90),Z1830,Z1830⟩,⟨(R u62 Z2789 62),(R Z6840 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3750,(R Z7673 u104 104),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3789,(R (R Z7743 u28 28) u104 104),(R u1 Z14 1)⟩,⟨Z976,(R Z4887 u76 76),Z976,Z976⟩,⟨(R u117 Z1911 117),(R Z5442 u96 96),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2863 117),(R Z6869 u104 104),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4060 u14 14) u78 78) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1205 u8 8) u23 23) u56 56),(R (R (R Z4981 u14 14) u78 78) u96 96),(R (R (R Z1205 u8 8) u23 23) u56 56),(R (R (R Z1205 u8 8) u23 23) u56 56)⟩,⟨(R Z2157 u44 44),Z5726,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7062,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z460,Z4236,Z460,Z460⟩,⟨Z1481,(R Z5107 u84 84),Z1481,Z1481⟩,⟨(R u62 Z2362 62),Z6470,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3386,Z7272,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z751 71),Z4676,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1729,(R (R Z5314 u90 90) u96 96),Z1729,Z1729⟩,⟨(R (R Z2607 u116 116) u118 118),Z6771,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3609,Z7495,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3859,(R Z7780 u116 116),(R u65 Z31 65)⟩,⟨Z1054,(R (R (R Z4921 u14 14) u78 78) u90 90),Z1054,Z1054⟩,⟨(R (R Z1973 u104 104) u118 118),Z5540,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u57 Z2943 57),Z6895,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4082 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u121 Z1279 121),(R (R Z5004 u14 14) u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z5841,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R Z3232 u64 64),Z7089,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4311 u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1560,(R Z5146 u84 84),Z1560,Z1560⟩,⟨(R Z2427 u43 43),Z6579,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3445,Z7320,Z3445,Z3445⟩⟩,⟨⟨Z811,(R (R (R Z4743 u14 14) u76 76) u78 78),Z811,Z811⟩,⟨Z1757,(R (R Z5341 u90 90) u96 96),Z1757,Z1757⟩,⟨Z2655,Z6794,Z2655,Z2655⟩,⟨Z3644,(R Z7568 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,(R (R Z7835 u104 104) u116 116),(R u65 Z64 65)⟩,⟨(R Z1097 u30 30),(R (R (R Z4940 u14 14) u78 78) u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2018 71),(R Z5601 u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6961 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4116 u14 14) u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1372,(R (R Z5035 u14 14) u78 78),Z1372,Z1372⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6062 u28 28),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R u126 Z3293 126),(R Z7150 u116 116),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z620 u14 14),Z4392,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1601 u96 96),(R Z5197 u90 90),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2463,Z6722,Z2463,Z2463⟩,⟨Z3515,(R Z7386 u116 116),Z3515,Z3515⟩⟩,⟨⟨Z859,(R (R Z4767 u76 76) u84 84),Z859,Z859⟩,⟨Z1797,(R Z5365 u90 90),Z1797,Z1797⟩,⟨Z2682,Z6818,Z2682,Z2682⟩,⟨Z3694,(R Z7613 u104 104),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4002 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1126 u118 118),(R (R Z4960 u14 14) u78 78),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u57 Z2091 57),Z5670,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3046 121),(R Z7022 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4159 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R Z5072 u84 84),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96)⟩,⟨Z2323,Z6327,Z2323,Z2323⟩,⟨Z3341,Z7195,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z714 7),Z4482,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1692 65),(R Z5241 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),Z6748,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3564,(R (R Z7451 u28 28) u116 116),Z3564,Z3564⟩⟩,⟨⟨Z926,(R Z4815 u76 76),Z926,Z926⟩,⟨(R Z1844 u44 44),(R Z5403 u90 90),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2825,(R Z6845 u28 28),Z2825,Z2825⟩,⟨Z3756,(R Z7691 u28 28),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R (R Z7749 u28 28) u104 104),(R u1 Z18 1)⟩,⟨Z983,(R (R (R Z4906 u14 14) u78 78) u84 84),Z983,Z983⟩,⟨Z1925,Z5493,Z1925,Z1925⟩,⟨(R u120 Z2913 120),(R (R Z6876 u104 104) u116 116),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4068 u14 14) u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u120 Z1224 120),(R (R (R Z4986 u14 14) u78 78) u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2162 u44 44),Z5746,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u62 Z3182 62),Z7070,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R (R Z4264 u90 90) u96 96),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1490,(R (R Z5121 u84 84) u96 96),Z1490,Z1490⟩,⟨(R u126 Z2382 126),Z6510,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3415,(R Z7278 u104 104),Z3415,Z3415⟩⟩,⟨⟨Z768,Z4704,Z768,Z768⟩,⟨Z1739,(R Z5322 u90 90),Z1739,Z1739⟩,⟨Z2613,Z6776,Z2613,Z2613⟩,⟨Z3613,(R Z7525 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,Z3863,Z7786,Z35⟩,⟨(R u117 Z1067 117),(R (R Z4925 u14 14) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1977,Z5565,Z1977,Z1977⟩,⟨(R u57 Z2947 57),Z6900,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4091 u14 14) u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5010 u14 14) u78 78),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2226 107),(R Z5990 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3242,Z7101,Z3242,Z3242⟩⟩,⟨⟨(R u107 Z538 107),Z4327,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1569,(R Z5156 u84 84),Z1569,Z1569⟩,⟨(R u107 Z2433 107),(R Z6646 u116 116),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3470,(R Z7333 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4749 u14 14) u76 76) u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1761,(R (R Z5346 u90 90) u96 96),Z1761,Z1761⟩,⟨(R Z2660 u116 116),Z6799,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3651,(R Z7588 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3886,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1103,(R (R (R Z4945 u14 14) u78 78) u90 90),Z1103,Z1103⟩,⟨(R u71 Z2023 71),(R Z5610 u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6986,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4120 u14 14) u78 78),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1377,(R (R Z5041 u14 14) u78 78),Z1377,Z1377⟩,⟨(R u108 Z2282 108),Z6079,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3317,(R Z7158 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z638,Z4399,Z638,Z638⟩,⟨Z1605,(R Z5206 u90 90),Z1605,Z1605⟩,⟨(R u108 Z2481 108),Z6732,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3522,(R Z7409 u116 116),Z3522,Z3522⟩⟩,⟨⟨Z877,(R Z4783 u76 76),Z877,Z877⟩,⟨Z1814,(R Z5372 u90 90),Z1814,Z1814⟩,⟨(R u117 Z2757 117),Z6822,(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3710,(R Z7621 u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4030 u76 76),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u71 Z1161 71),(R (R (R Z4966 u14 14) u78 78) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2115 121),Z5686,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R (R Z7029 u104 104) u116 116),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4184 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z5078 u84 84) u90 90),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2336,Z6374,Z2336,Z2336⟩,⟨Z3355,Z7209,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z722 7),Z4508,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1700 65),Z5257,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2566,Z6755,Z2566,Z2566⟩,⟨Z3570,(R Z7463 u104 104),Z3570,Z3570⟩⟩,⟨⟨(R Z942 u23 23),(R Z4838 u76 76),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u108 Z1859 108),(R Z5417 u90 90),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2850 u23 23) u56 56),Z6850,(R (R Z2850 u23 23) u56 56),(R (R Z2850 u23 23) u56 56)⟩,⟨Z3760,Z7712,Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3776,(R Z7730 u116 116),(R u1 Z4 1)⟩,⟨(R Z966 u84 84),(R Z4844 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1895 u53 53),Z5426,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u120 (R u117 Z2855 117) 120),Z6857,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R Z189 u76 76),(R (R (R Z4052 u14 14) u78 78) u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1171 71),(R (R Z4972 u14 14) u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5693,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3071,Z7046,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z430 65),Z4199,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1469 u30 30),(R (R Z5087 u84 84) u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2346 u125 125),(R Z6394 u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3375,Z7242,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z739 71),Z4567,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1712,Z5275,Z1712,Z1712⟩,⟨Z2579,Z6761,Z2579,Z2579⟩,⟨Z3589,(R Z7474 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3835,(R Z7756 u28 28),(R u65 Z23 65)⟩,⟨Z1023,(R (R (R Z4911 u14 14) u78 78) u84 84),Z1023,Z1023⟩,⟨Z1937,(R Z5519 u96 96),Z1937,Z1937⟩,⟨(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),Z6888,(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4074 u14 14) u78 78),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u57 Z1244 57),(R (R Z4994 u14 14) u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 Z2177 108),Z5777,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3203 126),Z7076,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z4284 u90 90),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R Z1499 u125 125),(R Z5131 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2403,(R Z6545 u28 28),Z2403,Z2403⟩,⟨Z3428,(R Z7290 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R Z783 u8 8),(R (R (R (R Z4735 u14 14) u76 76) u78 78) u90 90),(R Z783 u8 8),(R Z783 u8 8)⟩,⟨Z1749,(R Z5332 u90 90),Z1749,Z1749⟩,⟨Z2632,Z6785,Z2632,Z2632⟩,⟨Z3619,(R Z7547 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3874,(R Z7806 u116 116),(R u1 Z40 1)⟩,⟨Z1080,(R (R Z4931 u14 14) u78 78),Z1080,Z1080⟩,⟨(R u7 Z1990 7),Z5586,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2953 121),Z6926,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4096 u14 14) u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1358,(R (R Z5016 u14 14) u78 78),Z1358,Z1358⟩,⟨(R u107 Z2234 107),Z6007,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3258 u125 125),(R Z7126 u116 116),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z557,Z4364,Z557,Z557⟩,⟨Z1591,(R Z5182 u84 84),Z1591,Z1591⟩,⟨(R u107 Z2439 107),Z6714,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3500,(R (R Z7360 u28 28) u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4754 u76 76) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1768,(R Z5355 u90 90),Z1768,Z1768⟩,⟨Z2669,Z6810,Z2669,Z2669⟩,⟨Z3666,(R Z7594 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z3976 u14 14) u76 76) u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1110,(R (R Z4952 u14 14) u78 78),Z1110,Z1110⟩,⟨Z2041,Z5656,Z2041,Z2041⟩,⟨(R u57 Z3019 57),(R (R Z6999 u28 28) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4135 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1386,(R (R Z5050 u14 14) u78 78),Z1386,Z1386⟩,⟨Z2310,(R Z6130 u28 28),Z2310,Z2310⟩,⟨Z3323,Z7173,Z3323,Z3323⟩⟩,⟨⟨(R Z649 u78 78),(R Z4422 u96 96),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1659,Z5221,Z1659,Z1659⟩,⟨(R u57 Z2509 57),Z6739,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3534,Z7438,Z3534,Z3534⟩⟩,⟨⟨Z909,(R (R Z4797 u76 76) u90 90),Z909,Z909⟩,⟨Z1824,(R Z5380 u90 90),Z1824,Z1824⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6830,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,⟨Z3735,Z7654,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3783,(R (R Z7739 u28 28) u116 116),(R u1 Z10 1)⟩,⟨Z971,(R Z4857 u76 76),Z971,Z971⟩,⟨Z1902,(R Z5436 u96 96),Z1902,Z1902⟩,⟨(R u120 Z2859 120),Z6863,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨Z194,(R (R (R Z4057 u14 14) u78 78) u90 90),Z194,Z194⟩,⟨Z1182,(R (R Z4978 u14 14) u78 78),Z1182,Z1182⟩,⟨Z2141,Z5707,Z2141,Z2141⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z7051 u116 116),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z443,Z4223,Z443,Z443⟩,⟨Z1476,(R Z5097 u84 84),Z1476,Z1476⟩,⟨(R u62 Z2354 62),Z6427,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3382,Z7259,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z746 71),Z4647,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1723,Z5301,Z1723,Z1723⟩,⟨Z2585,Z6766,Z2585,Z2585⟩,⟨Z3596,(R (R Z7481 u104 104) u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3841,Z7770,(R u65 Z28 65)⟩,⟨(R (R Z1049 u23 23) u53 53),(R (R (R Z4916 u14 14) u78 78) u84 84),(R (R Z1049 u23 23) u53 53),(R (R Z1049 u23 23) u53 53)⟩,⟨Z1955,Z5532,Z1955,Z1955⟩,⟨(R u57 Z2940 57),Z6892,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z289,(R (R Z4079 u14 14) u78 78),Z289,Z289⟩,⟨(R u121 Z1274 121),(R (R Z5000 u14 14) u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z5822,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7084,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4293 u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1554,(R Z5137 u84 84),Z1554,Z1554⟩,⟨Z2415,(R (R Z6562 u28 28) u116 116),Z2415,Z2415⟩,⟨Z3439,Z7304,Z3439,Z3439⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R (R Z4739 u14 14) u76 76) u78 78),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1754,(R Z5338 u90 90),Z1754,Z1754⟩,⟨Z2637,Z6790,Z2637,Z2637⟩,⟨Z3633,(R Z7555 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3878,(R Z7821 u116 116),(R u1 Z45 1)⟩,⟨Z1088,(R (R (R Z4937 u14 14) u78 78) u90 90),Z1088,Z1088⟩,⟨(R u7 Z1996 7),(R Z5593 u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2961 121),Z6950,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4104 u14 14) u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1368,(R (R Z5030 u14 14) u78 78),Z1368,Z1368⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6038,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R Z3263 u125 125),Z7139,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z611,Z4379,Z611,Z611⟩,⟨Z1597,(R Z5193 u90 90),Z1597,Z1597⟩,⟨Z2451,Z6719,Z2451,Z2451⟩,⟨Z3506,(R Z7381 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4762 u76 76) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1788,(R Z5361 u90 90),Z1788,Z1788⟩,⟨Z2676,Z6815,Z2676,Z2676⟩,⟨Z3689,(R Z7603 u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3984 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1119,(R (R Z4956 u14 14) u78 78),Z1119,Z1119⟩,⟨(R (R Z2055 u8 8) u56 56),Z5664,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R u57 Z3031 57),Z7016,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4147 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1391,(R Z5063 u84 84),Z1391,Z1391⟩,⟨Z2320,Z6318,Z2320,Z2320⟩,⟨Z3333,Z7185,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z707 7),(R Z4464 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1674 1),Z5233,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2541 121),(R Z6743 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3550,(R Z7447 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R Z915 u90 90),(R Z4812 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1831,(R Z5396 u90 90),Z1831,Z1831⟩,⟨(R u62 Z2790 62),(R Z6841 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3752,Z7675,Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3799,(R Z7745 u28 28),(R u1 Z15 1)⟩,⟨Z977,(R Z4892 u76 76),Z977,Z977⟩,⟨(R u117 Z1914 117),Z5449,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2864 117),Z6871,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4062 u14 14) u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1206 u8 8) u23 23) u56 56),(R (R (R Z4983 u14 14) u78 78) u96 96),(R (R (R Z1206 u8 8) u23 23) u56 56),(R (R (R Z1206 u8 8) u23 23) u56 56)⟩,⟨(R Z2159 u44 44),Z5732,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7066 u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4255 u90 90),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1484,(R Z5114 u84 84),Z1484,Z1484⟩,⟨(R u62 Z2365 62),Z6471,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3388,(R Z7273 u104 104),Z3388,Z3388⟩⟩,⟨⟨Z754,Z4688,Z754,Z754⟩,⟨Z1732,(R Z5317 u90 90),Z1732,Z1732⟩,⟨(R (R Z2608 u116 116) u118 118),Z6772,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3610,Z7506,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3860,(R Z7782 u104 104),(R u65 Z32 65)⟩,⟨(R u117 Z1056 117),(R (R Z4922 u14 14) u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5544,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u57 Z2944 57),(R Z6896 u104 104),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z296,(R (R Z4083 u14 14) u78 78),Z296,Z296⟩,⟨(R u121 Z1280 121),(R (R Z5005 u14 14) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z5855,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R Z3233 u64 64),(R Z7093 u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z531,(R Z4312 u90 90),Z531,Z531⟩,⟨Z1563,(R Z5150 u84 84),Z1563,Z1563⟩,⟨(R u107 Z2428 107),(R Z6610 u104 104),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3446,(R Z7322 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4744 u14 14) u76 76) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1758,(R (R Z5342 u90 90) u96 96),Z1758,Z1758⟩,⟨Z2657,Z6795,Z2657,Z2657⟩,⟨Z3645,Z7572,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3882,(R Z7840 u116 116),(R u65 Z65 65)⟩,⟨(R Z1100 u30 30),(R (R (R Z4941 u14 14) u78 78) u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2019 71),(R Z5602 u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6965,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4117 u14 14) u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1373,(R (R Z5036 u14 14) u78 78),Z1373,Z1373⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6070,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7152,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R Z621 u14 14),Z4393,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1602 u96 96),(R Z5198 u90 90),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R (R Z2475 u44 44) u64 64),Z6725,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3517,(R (R Z7390 u104 104) u116 116),Z3517,Z3517⟩⟩,⟨⟨Z864,(R (R Z4768 u76 76) u90 90),Z864,Z864⟩,⟨(R u107 Z1799 107),(R Z5366 u90 90),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2686,(R Z6819 u28 28),Z2686,Z2686⟩,⟨Z3696,(R Z7616 u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z141,(R Z4006 u76 76),Z141,Z141⟩,⟨(R Z1127 u118 118),(R (R Z4961 u14 14) u78 78),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u57 Z2100 57),Z5671,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7024,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4160 u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R Z5073 u84 84) u90 90),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2325,Z6354,Z2325,Z2325⟩,⟨Z3351,Z7196,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z716 7),Z4486,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),(R Z5246 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6751,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3566,(R Z7452 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R Z938 u23 23),(R Z4825 u76 76),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u108 Z1846 108),(R Z5406 u90 90),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2842,(R (R Z6846 u28 28) u116 116),Z2842,Z2842⟩,⟨Z3757,(R (R Z7695 u28 28) u116 116),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3824,(R Z7751 u28 28),(R u65 Z19 65)⟩,⟨Z986,(R (R (R Z4907 u14 14) u78 78) u84 84),Z986,Z986⟩,⟨Z1928,Z5502,Z1928,Z1928⟩,⟨(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),Z6884,(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4070 u14 14) u78 78) u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R (R Z4989 u14 14) u78 78) u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u108 Z2164 108),Z5752,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u62 Z3191 62),(R Z7072 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z4266 u90 90),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R Z1495 u125 125),(R (R Z5122 u84 84) u96 96),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u126 Z2386 126),Z6511,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3422,Z7280,Z3422,Z3422⟩⟩,⟨⟨Z777,Z4708,Z777,Z777⟩,⟨Z1741,(R Z5325 u90 90),Z1741,Z1741⟩,⟨Z2619,(R Z6777 u116 116),Z2619,Z2619⟩,⟨Z3614,(R (R Z7529 u28 28) u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3864,(R (R Z7789 u104 104) u116 116),(R u1 Z36 1)⟩,⟨Z1070,(R (R Z4926 u14 14) u78 78),Z1070,Z1070⟩,⟨(R u7 Z1981 7),Z5566,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2948 57),Z6911,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R (R u7 Z317 7) u8 8) u23 23),(R (R Z4092 u14 14) u78 78),(R (R (R u7 Z317 7) u8 8) u23 23),(R (R (R u7 Z317 7) u8 8) u23 23)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5011 u14 14) u78 78),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 Z2228 107),Z5998,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3245,Z7104,Z3245,Z3245⟩⟩,⟨⟨(R Z540 u76 76),Z4331,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1574 u23 23),(R Z5172 u84 84),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u107 Z2434 107),(R Z6653 u104 104),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3471,Z7337,Z3471,Z3471⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4750 u14 14) u76 76) u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1762,(R (R Z5350 u90 90) u96 96),Z1762,Z1762⟩,⟨(R Z2661 u116 116),Z6800,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3654,(R Z7589 u28 28),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3895 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1104,(R (R (R Z4946 u14 14) u78 78) u90 90),Z1104,Z1104⟩,⟨(R Z2024 u104 104),(R Z5637 u96 96),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6992 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4124 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1378,(R (R Z5042 u14 14) u78 78),Z1378,Z1378⟩,⟨(R u108 Z2285 108),(R Z6082 u104 104),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3318,Z7160,Z3318,Z3318⟩⟩,⟨⟨Z641,Z4400,Z641,Z641⟩,⟨Z1614,(R Z5207 u90 90),Z1614,Z1614⟩,⟨(R u108 Z2487 108),Z6733,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3524,(R Z7413 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z879,(R (R Z4787 u76 76) u90 90),Z879,Z879⟩,⟨Z1818,(R Z5374 u90 90),Z1818,Z1818⟩,⟨(R u117 Z2758 117),Z6823,(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3712,(R (R Z7625 u104 104) u116 116),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4042 u76 76),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u71 Z1163 71),(R (R Z4967 u14 14) u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2117 121),Z5687,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3057 121),Z7037,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4187 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R Z5081 u84 84) u90 90),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96)⟩,⟨Z2339,Z6377,Z2339,Z2339⟩,⟨Z3357,(R Z7217 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z723 7),Z4510,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),Z5258,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2567,Z6756,Z2567,Z2567⟩,⟨Z3572,(R Z7466 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R Z943 u23 23),(R Z4839 u76 76),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5419,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R Z2851 u23 23) u53 53),(R Z6851 u104 104),(R (R Z2851 u23 23) u53 53),(R (R Z2851 u23 23) u53 53)⟩,⟨Z3762,(R Z7718 u104 104),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3778,(R Z7734 u28 28),(R u1 Z5 1)⟩,⟨(R Z967 u84 84),(R Z4847 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1897 u53 53),Z5429,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u120 Z2856 120),(R Z6858 u104 104),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4053 u14 14) u78 78),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1172 71),(R (R Z4973 u14 14) u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),Z5696,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3092 u44 44) u64 64),Z7047,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4208,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1470 u30 30),(R Z5088 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2347 u125 125),(R Z6410 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3376,(R Z7248 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z740 71),Z4587,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1714,Z5276,Z1714,Z1714⟩,⟨Z2581,(R Z6762 u116 116),Z2581,Z2581⟩,⟨Z3591,Z7476,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3837,(R (R Z7757 u28 28) u116 116),(R u65 Z24 65)⟩,⟨(R Z1044 u23 23),(R (R (R Z4913 u14 14) u78 78) u84 84),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1943,Z5526,Z1943,Z1943⟩,⟨(R u57 Z2933 57),Z6889,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R (R Z4075 u14 14) u78 78),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨(R u57 Z1245 57),(R (R Z4995 u14 14) u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2187,Z5778,Z2187,Z2187⟩,⟨(R u126 Z3205 126),(R Z7077 u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z493,(R Z4288 u90 90),Z493,Z493⟩,⟨(R u126 Z1535 126),(R Z5132 u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2404,(R Z6547 u28 28),Z2404,Z2404⟩,⟨Z3430,Z7295,Z3430,Z3430⟩⟩,⟨⟨(R (R (R Z805 u76 76) u78 78) u96 96),(R (R (R Z4736 u14 14) u76 76) u78 78),(R (R (R Z805 u76 76) u78 78) u96 96),(R (R (R Z805 u76 76) u78 78) u96 96)⟩,⟨Z1750,(R Z5333 u90 90),Z1750,Z1750⟩,⟨Z2633,Z6786,Z2633,Z2633⟩,⟨Z3620,(R Z7550 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,(R (R Z7810 u104 104) u116 116),(R u1 Z41 1)⟩,⟨Z1082,(R (R Z4932 u14 14) u78 78),Z1082,Z1082⟩,⟨(R u7 Z1992 7),(R Z5587 u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2955 121),(R Z6936 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4099 u14 14) u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1360,(R (R Z5019 u14 14) u78 78),Z1360,Z1360⟩,⟨(R u107 Z2235 107),(R Z6010 u104 104),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3259 u125 125),(R Z7128 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4372 u96 96),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1592,(R Z5185 u84 84),Z1592,Z1592⟩,⟨(R u107 Z2440 107),Z6715,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3501,Z7364,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4755 u76 76) u84 84) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1771,(R Z5356 u90 90),Z1771,Z1771⟩,⟨Z2670,Z6811,Z2670,Z2670⟩,⟨Z3670,(R (R Z7595 u28 28) u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3978 u76 76) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1113,(R (R (R Z4953 u14 14) u78 78) u96 96),Z1113,Z1113⟩,⟨(R Z2052 u8 8),Z5657,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u57 Z3020 57),(R Z7000 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4136 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1388,(R (R Z5056 u14 14) u78 78),Z1388,Z1388⟩,⟨Z2316,(R Z6194 u28 28),Z2316,Z2316⟩,⟨Z3325,Z7176,Z3325,Z3325⟩⟩,⟨⟨(R Z650 u78 78),(R Z4448 u96 96),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u1 Z1663 1),(R Z5222 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2521 57),Z6740,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3545,(R Z7444 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4799 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1825,(R Z5381 u90 90),Z1825,Z1825⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6833,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨Z3737,Z7661,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3784,(R Z7741 u28 28),(R u1 Z12 1)⟩,⟨Z973,(R Z4858 u76 76),Z973,Z973⟩,⟨(R u117 Z1903 117),(R Z5438 u96 96),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 Z2860 120),(R Z6864 u104 104),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4058 u14 14) u78 78) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1193,(R (R (R Z4979 u14 14) u78 78) u96 96),Z1193,Z1193⟩,⟨Z2143,Z5711,Z2143,Z2143⟩,⟨(R u108 Z3116 108),Z7053,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z450,Z4231,Z450,Z450⟩,⟨Z1478,(R Z5101 u84 84),Z1478,Z1478⟩,⟨(R u62 Z2356 62),(R Z6430 u104 104),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3384,Z7262,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z748 71),Z4654,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1724,Z5302,Z1724,Z1724⟩,⟨Z2586,Z6767,Z2586,Z2586⟩,⟨Z3606,(R Z7486 u116 116),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3854,Z7776,(R u65 Z29 65)⟩,⟨Z1051,(R (R (R Z4919 u14 14) u78 78) u84 84),Z1051,Z1051⟩,⟨Z1957,Z5534,Z1957,Z1957⟩,⟨(R u57 Z2941 57),Z6893,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z292,(R (R Z4080 u14 14) u78 78),Z292,Z292⟩,⟨(R u121 Z1276 121),(R (R Z5001 u14 14) u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5831,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3211,(R Z7085 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R Z517 u43 43),(R Z4296 u90 90),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1556,(R Z5138 u84 84),Z1556,Z1556⟩,⟨(R Z2423 u43 43),(R (R Z6563 u28 28) u116 116),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3441,(R Z7305 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R (R (R Z4740 u14 14) u76 76) u78 78),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1755,(R Z5339 u90 90),Z1755,Z1755⟩,⟨Z2651,(R Z6791 u116 116),Z2651,Z2651⟩,⟨Z3641,Z7556,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3879,(R (R Z7825 u104 104) u116 116),(R u65 Z62 65)⟩,⟨Z1089,(R (R (R Z4938 u14 14) u78 78) u90 90),Z1089,Z1089⟩,⟨(R u7 Z1997 7),(R Z5596 u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),Z6953,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4114 u14 14) u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1369,(R (R Z5031 u14 14) u78 78),Z1369,Z1369⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6046,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R u126 Z3291 126),(R Z7143 u116 116),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z615,Z4383,Z615,Z615⟩,⟨Z1598,(R (R Z5195 u90 90) u96 96),Z1598,Z1598⟩,⟨Z2454,Z6720,Z2454,Z2454⟩,⟨Z3509,(R Z7383 u104 104),Z3509,Z3509⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4763 u76 76) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1790 u43 43),(R Z5362 u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2680,(R Z6816 u116 116),Z2680,Z2680⟩,⟨Z3690,Z7606,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3996 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1124 u118 118),(R (R Z4958 u14 14) u78 78),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2083,Z5665,Z2083,Z2083⟩,⟨(R u57 Z3033 57),(R Z7017 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4151 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1392,(R Z5066 u84 84),Z1392,Z1392⟩,⟨Z2321,Z6325,Z2321,Z2321⟩,⟨Z3337,Z7189,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z710 7),Z4472,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1680,Z5234,Z1680,Z1680⟩,⟨(R u121 Z2542 121),Z6745,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3551,(R (R Z7448 u28 28) u104 104),Z3551,Z3551⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z4813 u76 76) u96 96),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1834,(R Z5397 u90 90),Z1834,Z1834⟩,⟨(R u62 Z2792 62),(R Z6842 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3753,(R Z7676 u116 116),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3800,(R (R Z7746 u28 28) u116 116),(R u1 Z16 1)⟩,⟨Z980,(R (R (R Z4904 u14 14) u78 78) u84 84),Z980,Z980⟩,⟨Z1919,Z5452,Z1919,Z1919⟩,⟨(R u117 Z2865 117),(R Z6872 u116 116),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4063 u14 14) u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1207 u8 8) u23 23) u56 56),(R (R (R Z4984 u14 14) u78 78) u96 96),(R (R (R Z1207 u8 8) u23 23) u56 56),(R (R (R Z1207 u8 8) u23 23) u56 56)⟩,⟨(R Z2160 u44 44),Z5741,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7068,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4259 u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1485,(R (R Z5115 u84 84) u96 96),Z1485,Z1485⟩,⟨(R u126 Z2377 126),(R Z6474 u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3390,Z7275,Z3390,Z3390⟩⟩,⟨⟨Z758,Z4691,Z758,Z758⟩,⟨Z1734,(R Z5320 u90 90),Z1734,Z1734⟩,⟨(R Z2611 u118 118),Z6773,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3611,(R Z7512 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3861,Z7784,(R u65 Z33 65)⟩,⟨(R u117 Z1058 117),(R (R Z4923 u14 14) u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1975 u118 118),Z5545,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2945 57),Z6898,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4084 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1282 u90 90),(R (R Z5006 u14 14) u78 78),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z5862,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R Z3234 u64 64),Z7096,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u107 Z532 107),Z4315,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1565,(R Z5151 u84 84),Z1565,Z1565⟩,⟨Z2429,(R Z6622 u116 116),Z2429,Z2429⟩,⟨Z3447,Z7326,Z3447,Z3447⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4745 u14 14) u76 76) u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1759,(R (R Z5344 u90 90) u96 96),Z1759,Z1759⟩,⟨Z2658,(R Z6796 u28 28),Z2658,Z2658⟩,⟨Z3647,(R Z7578 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3883,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1101 u30 30),(R (R (R Z4942 u14 14) u78 78) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2021 71),(R Z5606 u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6972 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4118 u14 14) u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1375,(R (R Z5037 u14 14) u78 78),Z1375,Z1375⟩,⟨(R u108 Z2279 108),Z6077,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u126 Z3302 126),(R Z7153 u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z623 u14 14),Z4395,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R Z1603 u96 96),(R Z5200 u90 90),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z6729 u116 116),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3519,(R Z7401 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z873,(R Z4772 u76 76),Z873,Z873⟩,⟨(R u107 Z1805 107),(R Z5367 u90 90),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2689 u56 56),Z6820,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3707,(R Z7618 u104 104),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z161,(R Z4021 u76 76),Z161,Z161⟩,⟨(R Z1128 u118 118),(R (R Z4964 u14 14) u78 78),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u57 Z2102 57),Z5680,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3048 121),(R Z7025 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4168 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z5075 u84 84) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2330,(R Z6362 u28 28),Z2330,Z2330⟩,⟨Z3352,(R Z7197 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z719 7),Z4492,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),Z5251,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6752,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3568,Z7455,Z3568,Z3568⟩⟩,⟨⟨(R Z940 u23 23),(R (R Z4828 u76 76) u96 96),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1848,(R Z5407 u90 90),Z1848,Z1848⟩,⟨(R (R (R Z2848 u23 23) u53 53) u56 56),Z6848,(R (R (R Z2848 u23 23) u53 53) u56 56),(R (R (R Z2848 u23 23) u53 53) u56 56)⟩,⟨Z3758,Z7699,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3825,(R (R Z7752 u28 28) u116 116),(R u65 Z20 65)⟩,⟨Z989,(R (R (R (R Z4908 u14 14) u78 78) u84 84) u96 96),Z989,Z989⟩,⟨Z1931,(R Z5509 u96 96),Z1931,Z1931⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6885,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨Z247,(R (R (R Z4071 u14 14) u78 78) u96 96),Z247,Z247⟩,⟨Z1235,(R (R (R Z4990 u14 14) u78 78) u96 96),Z1235,Z1235⟩,⟨(R u108 Z2166 108),Z5762,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7073,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R Z4271 u90 90),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R Z1496 u125 125),(R (R Z5126 u84 84) u96 96),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u126 Z2388 126),(R Z6534 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3424,(R Z7281 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R (R Z779 u8 8) u14 14),Z4732,(R (R Z779 u8 8) u14 14),(R (R Z779 u8 8) u14 14)⟩,⟨Z1743,(R Z5326 u90 90),Z1743,Z1743⟩,⟨Z2620,Z6779,Z2620,Z2620⟩,⟨Z3615,Z7533,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,(R Z7794 u116 116),(R u1 Z37 1)⟩,⟨Z1076,(R (R Z4927 u14 14) u78 78),Z1076,Z1076⟩,⟨(R u7 Z1984 7),Z5571,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2949 121),Z6918,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4093 u14 14) u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1312 u28 28),(R (R Z5013 u14 14) u78 78),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 Z2230 107),Z6002,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3246,(R Z7105 u116 116),Z3246,Z3246⟩⟩,⟨⟨Z547,Z4339,Z547,Z547⟩,⟨(R Z1578 u23 23),(R Z5176 u84 84),(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨Z2435,(R Z6655 u104 104),Z2435,Z2435⟩,⟨Z3472,Z7347,Z3472,Z3472⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4751 u76 76) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1763,(R (R Z5351 u90 90) u96 96),Z1763,Z1763⟩,⟨(R Z2663 u116 116),Z6806,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3661,(R Z7590 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z3973 u14 14) u76 76) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1105,(R (R (R Z4947 u14 14) u78 78) u90 90),Z1105,Z1105⟩,⟨Z2031,(R Z5641 u96 96),Z2031,Z2031⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6994 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4127 u84 84) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1379,(R (R Z5045 u14 14) u78 78),Z1379,Z1379⟩,⟨(R u108 (R Z2294 u76 76) 108),Z6090,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3319,(R Z7161 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z644,Z4404,Z644,Z644⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5208,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2493 108),Z6735,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3525,Z7417,Z3525,Z3525⟩⟩,⟨⟨Z882,(R (R Z4788 u76 76) u90 90),Z882,Z882⟩,⟨Z1819,(R Z5375 u90 90),Z1819,Z1819⟩,⟨(R u117 Z2761 117),(R Z6824 u104 104),(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3713,Z7637,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z165,(R Z4046 u76 76),Z165,Z165⟩,⟨(R u71 Z1165 71),(R (R Z4968 u14 14) u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2119 121),Z5688,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7041,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4188 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1447,(R (R Z5082 u84 84) u90 90),Z1447,Z1447⟩,⟨(R Z2342 u125 125),Z6379,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3359,Z7221,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z725 7),Z4512,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),Z5261,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2572,Z6757,Z2572,Z2572⟩,⟨Z3574,Z7468,Z3574,Z3574⟩⟩,⟨⟨Z958,(R Z4841 u76 76),Z958,Z958⟩,⟨Z1871,Z5420,Z1871,Z1871⟩,⟨(R u120 (R u117 Z2852 117) 120),Z6853,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩,⟨Z3763,Z7720,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3780,(R Z7735 u28 28),(R u1 Z6 1)⟩,⟨(R Z968 u84 84),(R Z4848 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1899,Z5430,Z1899,Z1899⟩,⟨(R u120 Z2857 120),(R Z6861 u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4055 u14 14) u78 78),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u71 Z1174 71),(R (R Z4974 u14 14) u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),Z5700,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7048 u104 104),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z436,Z4211,Z436,Z436⟩,⟨(R Z1471 u30 30),(R (R Z5089 u84 84) u96 96),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2348,Z6425,Z2348,Z2348⟩,⟨Z3378,(R Z7251 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z742 71),Z4627,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1717,Z5291,Z1717,Z1717⟩,⟨Z2582,Z6764,Z2582,Z2582⟩,⟨Z3593,(R Z7477 u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3839,(R (R (R Z7761 u28 28) u104 104) u116 116),(R u65 Z25 65)⟩,⟨(R (R Z1046 u23 23) u53 53),(R (R (R Z4914 u14 14) u78 78) u84 84),(R (R Z1046 u23 23) u53 53),(R (R Z1046 u23 23) u53 53)⟩,⟨Z1945,Z5527,Z1945,Z1945⟩,⟨(R u57 Z2938 57),Z6890,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z285,(R (R Z4076 u14 14) u78 78),Z285,Z285⟩,⟨(R u57 Z1248 57),(R (R Z4996 u14 14) u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5788,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u126 Z3206 126),Z7079,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z499,(R Z4291 u90 90),Z499,Z499⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R Z5133 u84 84),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨Z2409,(R (R Z6550 u28 28) u104 104),Z2409,Z2409⟩,⟨Z3433,(R Z7297 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R (R (R Z4737 u14 14) u76 76) u78 78),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1751,(R Z5334 u90 90),Z1751,Z1751⟩,⟨Z2634,Z6787,Z2634,Z2634⟩,⟨Z3627,(R Z7552 u104 104),Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3876,(R Z7818 u104 104),(R u1 Z42 1)⟩,⟨Z1083,(R (R Z4935 u14 14) u78 78),Z1083,Z1083⟩,⟨(R u7 Z1993 7),(R Z5588 u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2956 121),Z6940,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4100 u14 14) u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1363 u28 28),(R (R Z5020 u14 14) u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2241 107),(R Z6022 u116 116),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3260 u125 125),(R Z7131 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4376,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1594,(R Z5186 u84 84),Z1594,Z1594⟩,⟨Z2441,Z6717,Z2441,Z2441⟩,⟨Z3503,Z7367,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4756 u76 76) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1777,(R Z5357 u90 90),Z1777,Z1777⟩,⟨Z2674,Z6812,Z2674,Z2674⟩,⟨Z3672,(R Z7596 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3979 u76 76) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1114,(R (R Z4954 u14 14) u78 78),Z1114,Z1114⟩,⟨(R (R Z2053 u8 8) u56 56),Z5661,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u57 Z3022 57),Z7003,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4140 u84 84) u96 96),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1389,(R Z5058 u84 84),Z1389,Z1389⟩,⟨Z2318,(R Z6309 u28 28),Z2318,Z2318⟩,⟨Z3326,Z7179,Z3326,Z3326⟩⟩,⟨⟨Z651,(R Z4450 u96 96),Z651,Z651⟩,⟨(R u1 Z1666 1),Z5223,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2535 121),Z6741,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3546,(R Z7445 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z4800 u76 76) u96 96),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1828,(R Z5390 u90 90),Z1828,Z1828⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z6839 u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,⟨Z3739,Z7667,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3787,(R Z7742 u28 28),(R u1 Z13 1)⟩,⟨Z974,(R Z4867 u76 76),Z974,Z974⟩,⟨(R u117 Z1905 117),(R Z5441 u96 96),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2862 117),(R Z6867 u116 116),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4059 u14 14) u78 78) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1203 u8 8) u23 23),(R (R (R Z4980 u14 14) u78 78) u96 96),(R (R Z1203 u8 8) u23 23),(R (R Z1203 u8 8) u23 23)⟩,⟨Z2154,Z5715,Z2154,Z2154⟩,⟨(R Z3119 u116 116),Z7059,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z456,Z4232,Z456,Z456⟩,⟨Z1479,(R (R Z5102 u84 84) u96 96),Z1479,Z1479⟩,⟨(R u62 Z2360 62),Z6469,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3385,Z7265,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z749 71),Z4668,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1726,(R Z5313 u90 90),Z1726,Z1726⟩,⟨Z2596,Z6770,Z2596,Z2596⟩,⟨Z3608,(R Z7491 u28 28),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3858,(R Z7777 u104 104),(R u65 Z30 65)⟩,⟨(R u117 Z1053 117),(R (R (R Z4920 u14 14) u78 78) u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5536,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u57 Z2942 57),Z6894,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4081 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u121 Z1277 121),(R (R Z5002 u14 14) u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z5837,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3231,Z7087,Z3231,Z3231⟩⟩,⟨⟨(R Z518 u43 43),(R Z4308 u90 90),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1557,(R Z5142 u84 84),Z1557,Z1557⟩,⟨(R Z2426 u43 43),Z6577,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3443,Z7314,Z3443,Z3443⟩⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u96 96),(R (R (R Z4741 u14 14) u76 76) u78 78),(R (R (R Z810 u76 76) u78 78) u96 96),(R (R (R Z810 u76 76) u78 78) u96 96)⟩,⟨Z1756,(R (R Z5340 u90 90) u96 96),Z1756,Z1756⟩,⟨Z2652,Z6793,Z2652,Z2652⟩,⟨Z3642,(R (R Z7559 u104 104) u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,(R Z7834 u104 104),(R u65 Z63 65)⟩,⟨Z1092,(R (R (R (R Z4939 u14 14) u78 78) u90 90) u96 96),Z1092,Z1092⟩,⟨(R u71 Z2016 71),(R Z5597 u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2963 121),Z6958,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4115 u14 14) u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1370,(R (R Z5034 u14 14) u78 78),Z1370,Z1370⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6054,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7145,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z618,Z4391,Z618,Z618⟩,⟨(R Z1600 u96 96),(R Z5196 u90 90),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2458,(R Z6721 u28 28),Z2458,Z2458⟩,⟨Z3512,Z7385,Z3512,Z3512⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4766 u76 76) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1791 u43 43),(R Z5363 u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2681,Z6817,Z2681,Z2681⟩,⟨Z3691,Z7612,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3998 u76 76) u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1125 u118 118),(R (R Z4959 u14 14) u78 78),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u57 Z2089 57),Z5667,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3045 121),(R Z7020 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4152 u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1393,(R Z5071 u84 84),Z1393,Z1393⟩,⟨Z2322,Z6326,Z2322,Z2322⟩,⟨Z3339,(R Z7192 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z713 7),Z4476,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1689 65),(R Z5235 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6746 u116 116),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3563,(R Z7450 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z917,(R Z4814 u76 76),Z917,Z917⟩,⟨Z1837,(R Z5402 u90 90),Z1837,Z1837⟩,⟨(R (R Z2795 u53 53) u56 56),(R (R Z6843 u28 28) u104 104),(R (R Z2795 u53 53) u56 56),(R (R Z2795 u53 53) u56 56)⟩,⟨Z3754,Z7677,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3811,(R Z7748 u28 28),(R u1 Z17 1)⟩,⟨Z982,(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),Z982,Z982⟩,⟨Z1924,Z5462,Z1924,Z1924⟩,⟨Z2868,Z6873,Z2868,Z2868⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4067 u14 14) u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u120 Z1212 120),(R (R (R Z4985 u14 14) u78 78) u96 96),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2161,Z5742,Z2161,Z2161⟩,⟨(R u62 Z3181 62),Z7069,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z465 u14 14),(R Z4260 u90 90),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1487,(R (R Z5120 u84 84) u96 96),Z1487,Z1487⟩,⟨(R u126 Z2380 126),Z6509,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3413,(R Z7276 u116 116),Z3413,Z3413⟩⟩,⟨⟨Z764,Z4692,Z764,Z764⟩,⟨Z1735,(R Z5321 u90 90),Z1735,Z1735⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6774 u104 104),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3612,Z7516,Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3862,(R Z7785 u116 116),(R u65 Z34 65)⟩,⟨(R u117 Z1062 117),(R (R (R Z4924 u14 14) u78 78) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R Z1976 u104 104) u118 118),Z5559,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u57 Z2946 57),(R Z6899 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4089 u14 14) u78 78),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1296,(R (R Z5007 u14 14) u78 78),Z1296,Z1296⟩,⟨(R u108 (R u107 Z2225 107) 108),Z5868,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R Z3235 u64 64),(R Z7097 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u107 Z535 107),Z4316,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1566,(R Z5155 u84 84),Z1566,Z1566⟩,⟨Z2430,(R Z6634 u104 104),Z2430,Z2430⟩,⟨Z3469,Z7332,Z3469,Z3469⟩⟩,⟨⟨(R u1 Z821 1),(R (R (R Z4746 u14 14) u76 76) u78 78),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1760,(R (R Z5345 u90 90) u96 96),Z1760,Z1760⟩,⟨Z2659,Z6797,Z2659,Z2659⟩,⟨Z3649,Z7582,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3885,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1102 u30 30),(R (R (R Z4944 u14 14) u78 78) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2022 71),(R Z5609 u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6976,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4119 u14 14) u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1376,(R (R Z5040 u14 14) u78 78),Z1376,Z1376⟩,⟨(R u108 Z2280 108),Z6078,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7156 u116 116),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z625,Z4396,Z625,Z625⟩,⟨(R Z1604 u96 96),(R Z5201 u90 90),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R (R Z2480 u44 44) u64 64),Z6731,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3521,Z7405,Z3521,Z3521⟩⟩,⟨⟨Z875,(R Z4778 u76 76),Z875,Z875⟩,⟨(R u107 Z1808 107),(R Z5368 u90 90),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2692 u56 56),Z6821,(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3708,Z7620,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4026 u76 76),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u71 Z1158 71),(R (R Z4965 u14 14) u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5682,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z3055 121),Z7026,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4172 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5076 u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2332,Z6370,Z2332,Z2332⟩,⟨Z3353,(R Z7200 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z720 7),Z4496,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),Z5253,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,(R Z6754 u28 28),Z2560,Z2560⟩,⟨Z3569,Z7461,Z3569,Z3569⟩⟩,⟨⟨Z941,(R (R Z4837 u76 76) u96 96),Z941,Z941⟩,⟨(R u108 Z1853 108),(R Z5411 u90 90),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R (R Z2849 u23 23) u53 53) u56 56),Z6849,(R (R (R Z2849 u23 23) u53 53) u56 56),(R (R (R Z2849 u23 23) u53 53) u56 56)⟩,⟨Z3759,Z7706,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R Z7753 u28 28),(R u65 Z21 65)⟩,⟨(R Z992 u28 28),(R (R (R Z4909 u14 14) u78 78) u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1935,(R Z5514 u96 96),Z1935,Z1935⟩,⟨(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),Z6886,(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R (R (R Z4072 u14 14) u78 78) u96 96),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R u57 Z1239 57),(R (R Z4991 u14 14) u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2173 108),Z5767,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 Z3200 126),Z7074,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4275 u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1497 u125 125),(R Z5127 u84 84),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 Z2391 126),(R Z6538 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3425,Z7282,Z3425,Z3425⟩⟩,⟨⟨(R (R Z780 u8 8) u14 14),(R (R (R (R Z4733 u14 14) u76 76) u78 78) u84 84),(R (R Z780 u8 8) u14 14),(R (R Z780 u8 8) u14 14)⟩,⟨Z1744,(R (R Z5327 u90 90) u96 96),Z1744,Z1744⟩,⟨Z2623,(R Z6783 u28 28),Z2623,Z2623⟩,⟨Z3616,Z7540,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R Z7798 u104 104),(R u1 Z38 1)⟩,⟨Z1077,(R (R Z4929 u14 14) u78 78),Z1077,Z1077⟩,⟨(R u7 Z1986 7),Z5575,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2951 121),Z6920,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4094 u14 14) u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5014 u14 14) u78 78),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2232 107),Z6005,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3255,Z7112,Z3255,Z3255⟩⟩,⟨⟨Z548,Z4347,Z548,Z548⟩,⟨(R Z1579 u23 23),(R Z5178 u84 84),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2437,(R (R Z6682 u104 104) u116 116),Z2437,Z2437⟩,⟨Z3475,(R Z7354 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1764,(R Z5352 u90 90),Z1764,Z1764⟩,⟨Z2665,(R Z6808 u28 28),Z2665,Z2665⟩,⟨Z3663,(R Z7591 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z3974 u14 14) u76 76) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1107,(R (R (R Z4950 u14 14) u78 78) u90 90),Z1107,Z1107⟩,⟨Z2032,(R Z5646 u96 96),Z2032,Z2032⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6995 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4128 u84 84) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1381,(R (R Z5046 u14 14) u78 78),Z1381,Z1381⟩,⟨Z2295,Z6114,Z2295,Z2295⟩,⟨Z3321,Z7162,Z3321,Z3321⟩⟩,⟨⟨(R Z646 u78 78),Z4416,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5209 u96 96),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2504 u104 104),Z6737,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3528,(R Z7424 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z884,(R (R Z4792 u76 76) u90 90),Z884,Z884⟩,⟨Z1821,(R Z5376 u90 90),Z1821,Z1821⟩,⟨(R u117 Z2764 117),Z6826,(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3715,(R Z7646 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R (R Z4049 u14 14) u78 78) u84 84),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u71 Z1167 71),(R (R Z4969 u14 14) u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5691,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z3059 121),(R Z7043 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4191 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1461,(R (R Z5083 u84 84) u90 90),Z1461,Z1461⟩,⟨(R Z2344 u125 125),(R Z6382 u104 104),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3372,Z7224,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z733 71),Z4523,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1704 65),Z5266,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2573,Z6758,Z2573,Z2573⟩,⟨Z3575,(R Z7469 u104 104),Z3575,Z3575⟩⟩,⟨⟨Z961,(R Z4842 u76 76),Z961,Z961⟩,⟨Z1893,Z5421,Z1893,Z1893⟩,⟨(R u120 (R u117 Z2853 117) 120),(R Z6854 u116 116),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩,⟨Z3764,(R Z7721 u116 116),Z3764,Z3764⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36236 ok36236)
